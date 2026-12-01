import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95763__k13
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
  bif Nat.blt i 440 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 502 then (match t.seps[i-440]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 514 then (match t.kws[i-502]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-514]? with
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
      cases h1 : Nat.blt i 440
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 502
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 514
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-514]? with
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
            cases hg : t.kws[i-502]? with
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
          cases hg : t.seps[i-440]? with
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
def w4 : Nat := 0x88888888888888888888888888888888
def w5 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w6 : Nat := 0x22222222222222222222222222222222
def w7 : Nat := 0x44444444444444444444444444444444
def w8 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w9 : Nat := 0xfafafafafafafafafafafafafafafafa
def w10 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w11 : Nat := 0x50505050505050505050505050505050
def w12 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w13 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w14 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w15 : Nat := 0x55005500550055005500550055005500
def w16 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w17 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w18 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w19 : Nat := 0x30303030303030303030303030303030
def w20 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w21 : Nat := 0xffccffccffccffccffccffccffccffcc
def w22 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w23 : Nat := 0x33003300330033003300330033003300
def w24 : Nat := 0xf000f000f000f000f000f000f000f000
def w25 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w26 : Nat := 0xf000f000f000f000f000f000f000f0
def w27 : Nat := 0xf000f000f000f000f000f000f000f00
def w28 : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w29 : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w30 : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w31 : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w32 : Nat := 0xcececececececececececececececece
def w33 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w34 : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w35 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w36 : Nat := 0xeecceecceecceecceecceecceecceecc
def w37 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w38 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w39 : Nat := 0x50f050f050f050f050f050f050f050f0
def w40 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w41 : Nat := 0x33223322332233223322332233223322
def w42 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w43 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w44 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w45 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w46 : Nat := 0xbabababababababababababababababa
def w47 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w48 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w49 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w50 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w51 : Nat := 0x30f030f030f030f030f030f030f030f0
def w52 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w53 : Nat := 0x55445544554455445544554455445544
def w54 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w55 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w56 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w57 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w58 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w59 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w60 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w61 : Nat := 0x55505550555055505550555055505550
def w62 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w63 : Nat := 0x33303330333033303330333033303330
def w64 : Nat := 0x66666666666666666666666666666666
def w65 : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w66 : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w67 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w68 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w69 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w70 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w71 : Nat := 0xcccc0000cccc0000cccc0000cccc
def w72 : Nat := 0xff000000ff000000ff000000ff000000
def w73 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w74 : Nat := 0xff000000ff000000ff000000ff00
def w75 : Nat := 0xff000000ff000000ff000000ff0000
def w76 : Nat := 0xaa000000aa000000aa000000aa000000
def w77 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def w78 : Nat := 0xaa000000aa000000aa000000aa00
def w79 : Nat := 0x55ff000055ff000055ff000055ff0000
def w80 : Nat := 0xcc44cc44cc44cc44cc44cc44cc44cc44
def w81 : Nat := 0xaa000000aa000000aa000000aa0000
def w82 : Nat := 0xffff00aaffff00aaffff00aaffff00aa
def w83 : Nat := 0xaa000000aa000000aa000000aa
def w84 : Nat := 0xff550000ff550000ff550000ff550000
def w85 : Nat := 0x4444cccc4444cccc4444cccc4444cccc
def w86 : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def w87 : Nat := 0x5500ff005500ff005500ff005500ff00
def w88 : Nat := 0xff00ffaaff00ffaaff00ffaaff00ffaa
def w89 : Nat := 0xff005500ff005500ff005500ff005500
def w90 : Nat := 0xcc000000cc000000cc000000cc000000
def w91 : Nat := 0xffffcc00ffffcc00ffffcc00ffffcc00
def w92 : Nat := 0xcc000000cc000000cc000000cc00
def w93 : Nat := 0x33ff000033ff000033ff000033ff0000
def w94 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w95 : Nat := 0xcc000000cc000000cc000000cc0000
def w96 : Nat := 0xffff00ccffff00ccffff00ccffff00cc
def w97 : Nat := 0xcc000000cc000000cc000000cc
def w98 : Nat := 0xff330000ff330000ff330000ff330000
def w99 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w100 : Nat := 0xffccff00ffccff00ffccff00ffccff00
def w101 : Nat := 0x3300ff003300ff003300ff003300ff00
def w102 : Nat := 0xff00ffccff00ffccff00ffccff00ffcc
def w103 : Nat := 0xff003300ff003300ff003300ff003300
def w104 : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w105 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w106 : Nat := 0xffccccccffccccccffccccccffcccccc
def w107 : Nat := 0xcccccc00cccccc00cccccc00cccccc
def w108 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def w109 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w110 : Nat := 0x55555500555555005555550055555500
def w111 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w112 : Nat := 0x33333300333333003333330033333300
def w113 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w114 : Nat := 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w115 : Nat := 0xcccc00cccccc00cccccc00cccccc00cc
def w116 : Nat := 0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w117 : Nat := 0xcc00cccccc00cccccc00cccccc00cccc
def w118 : Nat := 0x44cccccc44cccccc44cccccc44cccccc
def w119 : Nat := 0x50f0f0f050f0f0f050f0f0f050f0f0f0
def w120 : Nat := 0xcccc8800cccc8800cccc8800cccc8800
def w121 : Nat := 0xf0f0a000f0f0a000f0f0a000f0f0a000
def w122 : Nat := 0xcc44cccccc44cccccc44cccccc44cccc
def w123 : Nat := 0xcccccc44cccccc44cccccc44cccccc44
def w124 : Nat := 0xf0f0f050f0f0f050f0f0f050f0f0f050
def w125 : Nat := 0xcc88cc00cc88cc00cc88cc00cc88cc
def w126 : Nat := 0xf0a0f000f0a0f000f0a0f000f0a0f0
def w127 : Nat := 0x22aaaaaa22aaaaaa22aaaaaa22aaaaaa
def w128 : Nat := 0x30f0f0f030f0f0f030f0f0f030f0f0f0
def w129 : Nat := 0xaaaa8800aaaa8800aaaa8800aaaa8800
def w130 : Nat := 0xf0f0c000f0f0c000f0f0c000f0f0c000
def w131 : Nat := 0xaa22aaaaaa22aaaaaa22aaaaaa22aaaa
def w132 : Nat := 0xaaaaaa22aaaaaa22aaaaaa22aaaaaa22
def w133 : Nat := 0xf0f0f030f0f0f030f0f0f030f0f0f030
def w134 : Nat := 0xaa88aa00aa88aa00aa88aa00aa88aa
def w135 : Nat := 0xf0c0f000f0c0f000f0c0f000f0c0f0
def w136 : Nat := 0xa0a0a000a0a0a000a0a0a000a0a0a0
def w137 : Nat := 0x505050005050500050505000505050
def w138 : Nat := 0xc0c0c000c0c0c000c0c0c000c0c0c0
def w139 : Nat := 0x303030003030300030303000303030
def w140 : Nat := 0xffff0000ffff0000ffff0000ffff00
def w141 : Nat := 0xa0a0a000a0a0a000a0a0a000a0a0a000
def w142 : Nat := 0x50505000505050005050500050505000
def w143 : Nat := 0xc0c0c000c0c0c000c0c0c000c0c0c000
def w144 : Nat := 0x30303000303030003030300030303000
def w145 : Nat := 0x4444cc444444cc444444cc444444cc44
def w146 : Nat := 0x2222aa222222aa222222aa222222aa22
def w147 : Nat := 0xffffffff00000000ffffffff00000000
def w148 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w149 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def w150 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w151 : Nat := 0xf0f0f0f000000000f0f0f0f00000000
def w152 : Nat := 0xffff000000000000ffff000000000000
def w153 : Nat := 0xffffffffffff0000ffffffffffff0000
def w154 : Nat := 0xffff000000000000ffff0000
def w155 : Nat := 0xffff000000000000ffff00000000
def w156 : Nat := 0xfffff0f000000000fffff0f000000000
def w157 : Nat := 0xffff0f0fffff0000ffff0f0fffff0000
def w158 : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w159 : Nat := 0xff00ff00ff000000ff00ff00ff00
def w160 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f0000
def w161 : Nat := 0xff00ff00ff000000ff00ff00ff000000
def w162 : Nat := 0xf00ff00ff0000000f00ff00ff00
def w163 : Nat := 0xff000f00ff000000ff000f00ff000000
def w164 : Nat := 0xffffffffffffffff0000000000000000
def w165 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w166 : Nat := 0x55555555000000005555555500000000
def w167 : Nat := 0xffffccccffffccccffffccccffffcccc
def w168 : Nat := 0xcccccccc00000000cccccccc00000000
def w169 : Nat := 0x33333333000000003333333300000000
def w170 : Nat := 0x70707070707070707070707070707070
def w171 : Nat := 0x77007700770077007700770077007700
def w172 : Nat := 0xffff8888ffff8888ffff8888ffff8888
def w173 : Nat := 0xffffffff88888888ffffffff88888888
def w174 : Nat := 0x77777777000000007777777700000000
def w175 : Nat := 0xffffffffffffffff8888888888888888
def w176 : Nat := 0x77777777777777770000000000000000
def w177 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w178 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def w179 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w180 : Nat := 0xeeeeeeee00000000eeeeeeee00000000
def w181 : Nat := 0xeeeeeeee00000000eeeeeeee
def w182 : Nat := 0xeeeeeeeeeeeeeeee0000000000000000
def w183 : Nat := 0xeeeeeeeeeeeeeeee
def w184 : Nat := 0x2222000022220000222200002222
def w185 : Nat := 0x22222222000000002222222200000000
def w186 : Nat := 0xffff4444ffff4444ffff4444ffff4444
def w187 : Nat := 0xcccceeeecccceeeecccceeeecccceeee
def w188 : Nat := 0xeeeeeeeecccccccceeeeeeeecccccccc
def w189 : Nat := 0x44444444cccccccc44444444cccccccc
def w190 : Nat := 0xddddddddccccccccddddddddcccccccc
def w191 : Nat := 0x88888888cccccccc88888888cccccccc
def w192 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w193 : Nat := 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w194 : Nat := 0x22222222aaaaaaaa22222222aaaaaaaa
def w195 : Nat := 0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
def w196 : Nat := 0x88888888aaaaaaaa88888888aaaaaaaa
def w197 : Nat := 0x20202020202020202020202020202020
def w198 : Nat := 0x70707070000000007070707000000000
def w199 : Nat := 0x8f8f8f8f000000008f8f8f8f00000000
def w200 : Nat := 0x22002200220022002200220022002200
def w201 : Nat := 0x77007700000000007700770000000000
def w202 : Nat := 0x770077000000000077007700
def w203 : Nat := 0x77007700770077000000000000000000
def w204 : Nat := 0x7700770077007700
def w205 : Nat := 0x77774444777744447777444477774444
def w206 : Nat := 0xeeee4444eeee4444eeee4444eeee4444
def w207 : Nat := 0xe0e0e0e000000000e0e0e0e000000000
def w208 : Nat := 0x1f1f1f1f000000001f1f1f1f00000000
def w209 : Nat := 0xee00ee0000000000ee00ee0000000000
def w210 : Nat := 0xee00ee0000000000ee00ee00
def w211 : Nat := 0xee00ee00ee00ee000000000000000000
def w212 : Nat := 0xee00ee00ee00ee00
def w213 : Nat := 0x4444eeee4444eeee4444eeee4444eeee
def w214 : Nat := 0xbbbb8888bbbb8888bbbb8888bbbb8888
def w215 : Nat := 0xee00ee00cc00cc00ee00ee00cc00cc00
def w216 : Nat := 0x77007700550055007700770055005500
def w217 : Nat := 0xecececececececececececececececec
def w218 : Nat := 0x44446666444466664444666644446666
def w219 : Nat := 0x70704040707040407070404070704040
def w220 : Nat := 0xe0e04040e0e04040e0e04040e0e04040
def w221 : Nat := 0x66666666444444446666666644444444
def w222 : Nat := 0xee00ee00cc00cc000000000000000000
def w223 : Nat := 0x77007700550055000000000000000000
def w224 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w225 : Nat := 0xffffffffccccccccffffffffcccccccc
def w226 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w227 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w228 : Nat := 0xff00ff0000000000ff00ff0000000000
def w229 : Nat := 0xffffaaaa00000000ffffaaaa00000000
def w230 : Nat := 0xffffaaaaffff0000ffffaaaaffff0000
def w231 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w232 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w233 : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000
def w234 : Nat := 0xff00cc00ff00cc00ff00cc00ff00cc00
def w235 : Nat := 0xffffcccc00000000ffffcccc00000000
def w236 : Nat := 0xff00ff00cc00cc00ff00ff00cc00cc00
def w237 : Nat := 0xffff0000cccc0000ffff0000cccc0000
def w238 : Nat := 0xfffff000fffff000fffff000fffff000
def w239 : Nat := 0xfffffffff000f000fffffffff000f000
def w240 : Nat := 0xfcfcccccfcfcccccfcfcccccfcfccccc
def w241 : Nat := 0xfffffffff0f00000fffffffff0f00000
def w242 : Nat := 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w243 : Nat := 0xff00f000ff00f000ff00f000ff00f000
def w244 : Nat := 0xfffffffffffff0f0fffffffffffff0f0
def w245 : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def w246 : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w247 : Nat := 0xff00ff00f000f000ff00ff00f000f000
def w248 : Nat := 0xffff0000f0f00000ffff0000f0f00000
def w249 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w250 : Nat := 0xff00000000000000ff00000000000000
def w251 : Nat := 0xffffffffff000000ffffffffff000000
def w252 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w253 : Nat := 0xffffff00ffff0000ffffff00ffff0000
def w254 : Nat := 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w255 : Nat := 0xffffccccccccccccffffcccccccccccc
def w256 : Nat := 0xffffff00ff00ff00ffffff00ff00ff00
def w257 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w258 : Nat := 0xcccccccccccc0000cccccccccccc0000
def w259 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w260 : Nat := 0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
def w261 : Nat := 0xffffeeeeccccccccffffeeeecccccccc
def w262 : Nat := 0xff00aa00ff000000ff00aa00ff000000
def w263 : Nat := 0xfafaaaaaf0f00000fafaaaaaf0f00000
def w264 : Nat := 0xfffff0f0fcfcf0f0fffff0f0fcfcf0f0
def w265 : Nat := 0xff00ff00ff00f000ff00ff00ff00f000
def w266 : Nat := 0xfff0f0f0ff000000fff0f0f0ff000000
def w267 : Nat := 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
def w268 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w269 : Nat := 0xffffff0000000000ffffff0000000000
def w270 : Nat := 0xf0f0f0f0f000f000f0f0f0f0f000f000
def w271 : Nat := 0xffff0000ff000000ffff0000ff000000
def w272 : Nat := 0xf0f0f0f0f0000000f0f0f0f0f0000000
def w273 : Nat := 0xffffccccffff0000ffffccccffff0000
def w274 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w275 : Nat := 0xffffffffffffffffaaaaaaaaaaaaaaaa
def w276 : Nat := 0xcccccccccccccccc0000000000000000
def w277 : Nat := 0xffffffffffffffffcccccccccccccccc
def w278 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def w279 : Nat := 0xffffffff000000000000000000000000
def w280 : Nat := 0x80808080808080808080808080808080
def w281 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w282 : Nat := 0x88888888000000008888888800000000
def w283 : Nat := 0x88888888888888880000000000000000
def w284 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w285 : Nat := 0xffffffffffffffffeeeeeeeeeeeeeeee
def w286 : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def w287 : Nat := 0xa0a0a0a0a0a0a0a00000000000000000
def w288 : Nat := 0xffffffffffffffffa0a0a0a0a0a0a0a0
def w289 : Nat := 0xeeeecccceeeecccceeeecccceeeecccc
def w290 : Nat := 0xeeeeeeeeeeeeeeeecccccccccccccccc
def w291 : Nat := 0xcccccccccccccccc8888888888888888
def w292 : Nat := 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
def w293 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w294 : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w295 : Nat := 0xc0c0c0c000000000c0c0c0c000000000
def w296 : Nat := 0xc0c0c0c0c0c0c0c00000000000000000
def w297 : Nat := 0xffffffffffffffffc0c0c0c0c0c0c0c0
def w298 : Nat := 0xffffffffffffffffcccccccc00000000
def w299 : Nat := 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
def w300 : Nat := 0xaaaaaaaaaaaaaaaa8888888888888888
def w301 : Nat := 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
def w302 : Nat := 0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w303 : Nat := 0xfcfcfcfcccccccccfcfcfcfccccccccc
def w304 : Nat := 0xfafafafafafafafaaaaaaaaaaaaaaaaa
def w305 : Nat := 0xfcfcfcfcfcfcfcfccccccccccccccccc
def w306 : Nat := 0xffffffffffffffff8080808080808080
def w307 : Nat := 0xffff8080ffff8080ffff8080ffff8080
def w308 : Nat := 0xffffffff80808080ffffffff80808080
def w309 : Nat := 0xffffffffffffffff8888888800000000
def w310 : Nat := 0xe0e0e0e0e0e0e0e00000000000000000
def w311 : Nat := 0xffffffffffffffffe0e0e0e0e0e0e0e0
def w312 : Nat := 0xe000e000e000e000e000e000e000e000
def w313 : Nat := 0xffffffffffffffffee00ee00ee00ee00
def w314 : Nat := 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
def w315 : Nat := 0xff00ff00ff00ff00ee00ee00ee00ee00
def w316 : Nat := 0xffffffff00000000eeeeeeee00000000
def w317 : Nat := 0xececececccccccccececececcccccccc
def w318 : Nat := 0xececececa0a0a0a0ececececa0a0a0a0
def w319 : Nat := 0xececececececececa0a0a0a0a0a0a0a0
def w320 : Nat := 0xa0a0a0a0a0a0a0a08080808080808080
def w321 : Nat := 0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0
def w322 : Nat := 0xeeeecccc00000000eeeecccc00000000
def w323 : Nat := 0xeeeecccceeeecccc0000000000000000
def w324 : Nat := 0xffffffffffffffffeeeecccceeeecccc
def w325 : Nat := 0xeeeeccccaaaa0000eeeeccccaaaa0000
def w326 : Nat := 0xeeeecccceeeeccccaaaa0000aaaa0000
def w327 : Nat := 0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0
def w328 : Nat := 0xeeeeeeeecccccccc0000000000000000
def w329 : Nat := 0xeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0
def w330 : Nat := 0xe0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0
def w331 : Nat := 0xeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0
def w332 : Nat := 0xc0c0c0c0c0c0c0c08080808080808080
def w333 : Nat := 0xea00ea00ea00ea00ea00ea00ea00ea00
def w334 : Nat := 0xeaeaeaea00000000eaeaeaea00000000
def w335 : Nat := 0xeaeaeaeaeaeaeaea0000000000000000
def w336 : Nat := 0xaaaa8080aaaa8080aaaa8080aaaa8080
def w337 : Nat := 0xffffffffffffffffc0c0c0c000000000
def w338 : Nat := 0xeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa
def w339 : Nat := 0xa0a08080a0a08080a0a08080a0a08080
def w340 : Nat := 0xaaaa888800000000aaaa888800000000
def w341 : Nat := 0xffffffffffffffffaaaa8888aaaa8888
def w342 : Nat := 0xe0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0
def w343 : Nat := 0xeeee0000aaaa0000eeee0000aaaa0000
def w344 : Nat := 0xaaaa8888aaaa0000aaaa8888aaaa0000
def w345 : Nat := 0xe0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0
def w346 : Nat := 0xeeee0000eeee0000aaaa0000aaaa0000
def w347 : Nat := 0xc8c8c8c888888888c8c8c8c888888888
def w348 : Nat := 0xa8a8a8a888888888a8a8a8a888888888
def w349 : Nat := 0xc8c8c8c8c8c8c8c88888888888888888
def w350 : Nat := 0xa8a8a8a8a8a8a8a88888888888888888
def w351 : Nat := 0xeeeeeeeeeeeeeeee8888888888888888
def w352 : Nat := 0xffffffff00000000ee00ee0000000000
def w353 : Nat := 0xffffffffffffffffeeeecccc00000000
def w354 : Nat := 0xf0f0f0f0f0f0f0f0e0e0c0c0e0e0c0c0
def w355 : Nat := 0xff00ff00ff00ff00ee00cc00ee00cc00
def w356 : Nat := 0xffffffff00000000eeeecccc00000000
def w357 : Nat := 0xffffffffffffffffeeeeccccaaaa0000
def w358 : Nat := 0xea00ea00c000c000ea00ea00c000c000
def w359 : Nat := 0xea00ea0000000000ea00ea0000000000
def w360 : Nat := 0xea00ea00ea00ea000000000000000000
def w361 : Nat := 0xeeeeccccaaaa8888eeeeccccaaaa8888
def w362 : Nat := 0xfafac8c8aaaa8888fafac8c8aaaa8888
def w363 : Nat := 0xff00ff00ff00ff00ee00cc0000000000
def w364 : Nat := 0xff00ff00ff00ff00ee00cc00aa000000
def b0_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[(7,6),(9,8),(7,5),(10,8),(7,3),(12,8),(9,1),(10,2),(12,4),(11,3),(13,5),(10,3),(14,6),(9,3),(9,5)],[],[[]])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b0_D5 : List StD := [
([w0,w1,w2,w3],[[440,441,442,443,514],[440,441,444,445,514],[440,441,446,447,514],[442,443,444,445,514],[442,443,446,447,514],[444,445,446,448,514]])]
noncomputable def b0_D4 : List StD := [
([w4,w0,w1,w2,w3],[[440],[442],[444,445],[446,449],[441,443,514],[444,445],[441,446,447],[444,445],[446,447],[444,445]]),
([w0,w1,w5,w2,w3],[[440,442,514],[441],[440,444,445],[440,446,447],[443],[442,444,445],[442,446,447],[444,445],[446,448],[444,445]]),
([w6,w0,w1,w2,w3],[[441],[442],[444,514],[446,447],[440,443,514],[440,444,445],[440,446,447],[444,445],[446,447],[444,445]]),
([w7,w0,w1,w2,w3],[[440],[443],[444,514],[446,447],[442,441,514],[444,445],[441,446,447],[442,444,445],[442,446,447],[444,445]]),
([w8,w0,w1,w2,w3],[[440],[442,443],[444],[446,450],[442,443],[441,445,514],[441,446,447],[442,443],[442,443],[446,448]]),
([w0,w1,w2,w9,w3],[[440,442,443],[440,444,514],[441],[440,446,447],[442,443],[442,443],[442,443],[445],[444,446,448],[446,447]]),
([w10,w0,w1,w2,w3],[[441],[442,514],[444],[446,447],[440,442,443],[440,445,514],[440,446,447],[442,443],[442,443],[446,448]]),
([w11,w0,w1,w2,w3],[[440],[442,514],[445],[446,448],[442,443],[444,441,514],[441,446,447],[442,443],[442,443],[444,446,448]]),
([w12,w0,w1,w2,w3],[[441],[442,514],[444,514],[446],[440,442,443],[440,444,445],[440,447,451],[442,443],[442,443],[444,445]]),
([w0,w1,w2,w3,w13],[[442,443],[444,445],[441,446,451],[440],[442,443],[442,443],[442,514],[444,445],[444,514],[447]]),
([w14,w0,w1,w2,w3],[[440],[442,443],[444,445],[446],[442,443],[444,445],[441,447,514],[442,443],[442,443],[444,445]]),
([w15,w0,w1,w2,w3],[[441],[442,443],[444,445],[447],[440,442,443],[440,444,445],[440,446,514],[442,443],[442,443],[444,445]]),
([w0,w16,w1,w2,w3],[[440,441],[440,441],[440,441],[440,441],[442],[444],[446,452],[443,445,514],[446,447],[446,448]]),
([w0,w1,w2,w17,w3],[[440,441],[440,441],[440,441],[440,441],[442,444,514],[443],[442,446,447],[445],[444,446,448],[446,447]]),
([w18,w0,w1,w2,w3],[[440,514],[443],[444],[446,447],[440,441],[440,441],[440,441],[442,445,514],[442,446,447],[446,448]]),
([w19,w0,w1,w2,w3],[[440,514],[442],[445],[446,448],[440,441],[440,441],[440,441],[444,443,514],[446,447],[444,446,448]]),
([w0,w20,w1,w2,w3],[[440,514],[440,441],[440,441],[440,441],[443],[444,514],[447],[442,444,445],[442,446,453],[444,445]]),
([w0,w1,w2,w3,w21],[[440,441],[440,441],[440,441],[440,514],[444,445],[443,447,453],[442],[444,445],[444,514],[446]]),
([w22,w0,w1,w2,w3],[[440,441],[442],[444,445],[447],[440,441],[440,441],[440,441],[444,445],[446,443,514],[444,445]]),
([w23,w0,w1,w2,w3],[[440,441],[443],[444,445],[446],[440,441],[440,441],[440,441],[442,444,445],[442,447,514],[444,445]]),
([w0,w1,w24,w2,w3],[[440,441],[440,514],[440,441],[440,441],[442,514],[442,443],[442,443],[445],[448],[444,446,454]]),
([w0,w1,w2,w3,w25],[[440,441],[440,441],[440,441],[440,514],[442,443],[442,443],[442,514],[445,448,454],[444],[446]]),
([w26,w0,w1,w2,w3],[[440,441],[442,443],[444],[448],[440,441],[440,441],[440,441],[442,443],[442,443],[446,445,514]]),
([w27,w0,w1,w2,w3],[[440,441],[442,443],[445],[446],[440,441],[440,441],[440,441],[442,443],[442,443],[444,448,514]])]
noncomputable def b0_D3 : List StD := [
([w4,w5,w2,w3],[[514],[440,444,445],[440,446,449],[444,445],[441,446,448],[444,445]]),
([w0,w1,w28,w3],[[440,442,443],[440,444,445],[440,446,447],[442,443],[442,443],[444,445]]),
([w0,w1,w29,w3],[[440,441],[440,441],[440,441],[442,444,443],[446,447],[444,445]]),
([w6,w7,w2,w3],[[514],[442,441],[442,441],[440,443],[440,443],[444,445]]),
([w0,w1,w30,w3],[[440,441],[440,441],[440,441],[442,444,445],[442,446,447],[444,445]]),
([w0,w31,w1,w3],[[440,444,441],[442,443],[441,446,447],[442,443],[444,445],[442,443]]),
([w8,w1,w9,w3],[[440,442,443],[514],[440,446,450],[442,443],[442,443],[441,446,447]]),
([w0,w32,w2,w3],[[440,442,443],[440,444,445],[440,446,447],[442,443],[442,443],[444,445]]),
([w0,w33,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[446,448]]),
([w10,w11,w1,w3],[[514],[442,444,441],[444,441],[440,445],[440,445],[442,443]]),
([w0,w34,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[444,446,448]]),
([w35,w0,w2,w3],[[440,442,441],[442,443],[442,443],[444,445],[441,446,447],[444,445]]),
([w0,w36,w2,w3],[[440,442,443],[440,444,445],[440,447,449],[442,443],[442,443],[444,445]]),
([w37,w0,w2,w3],[[440,441],[442,443],[442,443],[440,441],[440,441],[444,445]]),
([w0,w1,w38,w3],[[440,442,443],[440,444,445],[440,447,450],[442,443],[442,443],[444,445]]),
([w39,w0,w1,w3],[[440,441],[442,443],[444,445],[440,441],[440,441],[442,443]]),
([w0,w40,w2,w3],[[440,442,441],[444,445],[441,446,448],[442,443],[442,443],[444,445]]),
([w41,w0,w2,w3],[[440,441],[442,443],[442,443],[440,441],[440,441],[444,445]]),
([w0,w1,w42,w3],[[442,443],[440,444,441],[441,446,447],[442,443],[442,443],[444,445]]),
([w43,w0,w1,w3],[[440,441],[442,443],[444,445],[440,441],[440,441],[442,443]]),
([w14,w15,w1,w2],[[451],[440,446],[440,446],[442,443],[444,445],[442,443]]),
([w0,w16,w17,w3],[[440,441],[440,441],[440,441],[514],[442,446,452],[446,447]]),
([w44,w1,w2,w3],[[440,441],[440,441],[440,441],[442,444,445],[442,446,447],[444,445]]),
([w45,w1,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[446,448]]),
([w18,w19,w0,w3],[[514],[440,444,443],[444,443],[440,442,445],[442,445],[440,441]]),
([w46,w1,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[444,446,448]]),
([w47,w1,w2,w3],[[440,441],[440,441],[440,441],[444,445],[446,447],[444,445]]),
([w1,w48,w2,w3],[[440,441],[442,444,445],[442,446,449],[440,441],[440,441],[444,445]]),
([w49,w1,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[444,445]]),
([w0,w1,w50,w3],[[440,441],[440,441],[440,441],[442,444,445],[442,446,452],[444,445]]),
([w51,w0,w1,w3],[[440,441],[442,443],[444,445],[440,441],[440,441],[442,443]]),
([w52,w1,w2,w3],[[440,441],[440,441],[440,441],[444,445],[443,447,448],[444,445]]),
([w53,w1,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[444,445]]),
([w0,w1,w54,w3],[[440,441],[440,441],[440,441],[442,444,443],[446,447],[444,445]]),
([w55,w0,w1,w3],[[440,441],[442,443],[444,445],[440,441],[440,441],[442,443]]),
([w22,w23,w0,w2],[[453],[440,441],[442,447],[440,441],[444,445],[440,441]]),
([w1,w2,w56,w3],[[442,443],[440,441],[442,443],[440,441],[444,446,450],[440,441]]),
([w57,w1,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[444,445]]),
([w0,w2,w58,w3],[[440,441],[440,441],[440,441],[442,443],[444,446,452],[442,443]]),
([w59,w0,w2,w3],[[440,441],[442,443],[442,443],[440,441],[440,441],[444,445]]),
([w60,w1,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[447,448]]),
([w61,w1,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[444,445]]),
([w0,w62,w2,w3],[[440,441],[440,441],[440,441],[442,443],[442,443],[446,448]]),
([w63,w0,w2,w3],[[440,441],[442,443],[442,443],[440,441],[440,441],[444,445]]),
([w26,w27,w0,w1],[[454],[440,441],[442,443],[440,441],[442,443],[440,441]])]
noncomputable def b0_D2 : List StD := [
([w64,w2,w3],[[440,441],[440,441],[444,445]]),
([w65,w1,w3],[[440,441],[440,441],[442,443]]),
([w66,w0,w3],[[440,442,443],[442,443],[440,441]])]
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
set_option maxHeartbeats 0 in
theorem b0_C3x1 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C3x2 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 16 b0_D3 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  · exact b0_C3x1
  · exact b0_C3x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C4x0 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C4x1 : levelOK true b0_T b0_t 3 (b0_D3.map Prod.fst) ((b0_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 16 b0_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  · exact b0_C4x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C5x0 : levelOK true b0_T b0_t 4 (b0_D4.map Prod.fst) ((b0_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 16 b0_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  ))
theorem b0_L : LowN true b0_R b0_T 6 := lowSearch b0_B b0_I5 (by decide +kernel)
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
([w0,w1,w2],[[440,441,442,443],[440,441,444,445],[442,443,444,445]])]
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
def b2_T : Nat := 0xffe08000ffe08000ffe08000ffe08000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,5,21)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xf0f0f0f0,6,[0, 1, 3, 4]) := mkSlice (w:=4) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xf0f0f0f0,6,[0, 1, 3, 4]),(0x88888888,4,[2, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(2,0,2),(2,1,4)]),(0,[(0,0,3),(2,1,4)]),(0,[(2,1,2),(2,0,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(2,2,3),(3,2,3)])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[(15,14),(21,20),(15,13),(22,20),(15,11),(22,18),(24,16),(22,6),(21,17),(21,5),(15,7),(24,8),(25,9),(25,17),(26,10),(26,18),(21,13),(22,14),(28,20),(28,12),(27,11),(24,11),(22,19),(24,19),(21,19)],[],[[]])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b2_D7 : List StD := [
([w0,w1,w2,w3,w67],[[440,441,0,442,443],[1,444,445],[440,441,0,446,514],[440,441,0,447,514],[1,444,448],[442,443,0,446,514],[442,443,0,449,514],[1,444,448],[1,444,448],[449,446,450,451,514]])]
noncomputable def b2_D6 : List StD := [
([w12,w0,w1,w2,w3,w67],[[440,0,514],[0,442,443],[444,448,1,2],[0],[449,452,514],[0,442,443],[2,0,445],[0,446,514],[0,441,447,514],[2,0,448],[0,442,443],[0,442,443],[2,444,448],[2,444,448],[449,451,446,514]]),
([w14,w0,w1,w2,w3,w67],[[441,0,514],[0,442,514],[444,448,1,3],[0],[449,447,514],[0,440,442,443],[3,0,445],[0,446,514],[0,440,447,514],[3,0,448],[0,442,443],[0,442,443],[3,444,448],[3,444,448],[449,451,446,514]]),
([w68,w0,w1,w2,w3,w67],[[441,0,514],[0,442,514],[444,448,1,4],[450,453,514],[0],[0,440,442,443],[4,0,445],[0,440,446,514],[0,447,514],[4,0,448],[0,442,443],[0,442,443],[4,444,448],[4,444,448],[450,446,447,451]]),
([w69,w0,w1,w2,w3,w67],[[440,0,514],[0,442,443],[444,448,1,5],[450,446,514],[0],[0,442,443],[5,0,445],[0,441,446,514],[0,447,514],[5,0,448],[0,442,443],[0,442,443],[5,444,448],[5,444,448],[450,446,447,451]]),
([w0,w20,w1,w2,w3,w67],[[0,440,441],[0,440,441],[0,440,445,6],[0,440,441],[0,440,441],[442,0,514],[6,444,448],[0],[449,454,514],[6,0,448],[0,446,514],[0,449,443,514],[6,444,448],[6,444,448],[449,451,446,514]]),
([w22,w0,w1,w2,w3,w67],[[0,440,514],[443,0,514],[444,445,1,7],[0],[449,447,514],[0,440,441],[7,0,445],[0,440,441],[0,440,441],[7,0,448],[0,446,514],[0,442,449,514],[7,444,448],[7,444,448],[449,451,446,514]]),
([w0,w70,w1,w2,w3,w67],[[0,440,514],[0,440,441],[0,440,445,8],[0,440,441],[0,440,441],[443,0,514],[8,444,445],[450,455,514],[0],[8,0,448],[0,442,446,514],[0,449,514],[8,444,448],[8,444,448],[450,446,449,451]]),
([w71,w0,w1,w2,w3,w67],[[0,440,441],[442,0,514],[444,448,1,9],[450,446,514],[0],[0,440,441],[9,0,445],[0,440,441],[0,440,441],[9,0,448],[0,443,446,514],[0,449,514],[9,444,448],[9,444,448],[450,446,449,451]]),
([w0,w1,w2,w72,w3,w67],[[440,441,442,443],[440,444,445,10],[440,0,514],[440,441,450,514],[440,441,449,447],[10,444,448],[442,0,514],[442,443,450,514],[442,443,449,447],[10,444,514],[10,444,448],[10,444,448],[446,514],[451,514],[450,449,456,514]]),
([w0,w1,w2,w3,w67,w73],[[440,441,442,443],[440,444,445,11],[440,441,446,453],[440,441,451,452],[440,0,514],[11,444,448],[442,443,446,455],[442,443,451,454],[442,0,514],[11,444,448],[11,444,448],[11,444,514],[446,451,456,514],[450,514],[449,514]]),
([w74,w0,w1,w2,w3,w67],[[440,441,0,514],[442,443,0,514],[444,448,1,12],[450,514],[451,514],[440,441,442,443],[12,444,445],[440,441,446,453],[440,441,449,447],[12,444,448],[442,443,446,455],[442,443,449,447],[12,444,448],[12,444,448],[449,446,514]]),
([w75,w0,w1,w2,w3,w67],[[440,441,0,514],[442,443,0,514],[444,448,1,13],[446,514],[449,514],[440,441,442,443],[13,444,445],[440,441,450,514],[440,441,451,452],[13,444,448],[442,443,450,514],[442,443,451,454],[13,444,448],[13,444,448],[450,451,514]])]
noncomputable def b2_D5 : List StD := [
([w14,w12,w1,w2,w3,w67],[[1],[442,441,0],[444,448],[0],[441,449,447],[440,442,443],[440,444,448],[0],[440,449,452],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w76,w0,w1,w2,w3,w67],[[514],[442,0,514],[444,1,514],[453],[452],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w0,w1,w2,w3,w67,w77],[[442,443],[444,445],[441,446,453],[441,452,514],[440,441,514],[442,444,448],[442,443],[442,443],[442,0,514],[444,448],[444,448],[444,1,514],[446,452,456],[450,446,0],[449]]),
([w78,w0,w1,w2,w3,w67],[[440],[442,443],[444,448],[450],[452],[442,443],[444,445],[441,446,453],[441,449,447],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w79,w0,w1,w2,w3,w67],[[440,441],[442,443],[444,448],[450,446],[449],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w12,w68,w1,w2,w3,w67],[[440,441,514],[440,442,443],[440,444,448],[450],[440,447,514],[442,441,0],[444,448],[441,446,514],[449],[442,444,448],[442,443],[442,443],[444,448],[444,448],[447,451]]),
([w12,w0,w1,w2,w72,w67],[[440],[442,443],[444,448],[450,446,0],[450,449,456],[442,443],[444,445],[441,446,0],[441,449,447],[442,444,448],[442,446,455],[442,443],[444,446,2],[444,448],[451]]),
([w75,w12,w0,w1,w2,w67],[[453],[441,446,0],[442,443],[444,448],[449],[440],[442,443],[444,448],[450,451,452],[442,443],[444,445],[441,451,452],[442,444,448],[442,443],[444,448]]),
([w14,w0,w80,w2,w3,w67],[[441],[0],[444,448],[453],[449,447],[440,442,443],[440,444,445],[0,446],[440,449,447],[442,444,448],[0],[442,443],[444,448],[444,448],[449,451]]),
([w0,w80,w2,w3,w67],[[0,440,441],[0,440,445,14],[0,440,441],[0,440,441],[14,444,448],[0],[442,443,449,447],[14,444,448],[14,444,448],[449,451,446,514]]),
([w81,w0,w1,w2,w3,w67],[[441],[442,0,514],[444,448],[453],[449],[440,442,443],[440,444,445],[440,450,446],[440,447,452],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w0,w1,w2,w3,w67,w82],[[440,441],[440,444,445],[440,441],[440,441],[440,441],[442,444,448],[442,443],[442,443],[442,443],[444,448],[444,448],[444,448],[449,446,514],[450,446,0],[447]]),
([w83,w0,w1,w2,w3,w67],[[514],[442,0,514],[444,1,514],[450],[449],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[447,451]]),
([w0,w1,w2,w3,w84,w67],[[440,442,443],[440,444,445],[440,450,446],[440,441,514],[440,449,514],[442,444,448],[442,443],[442,443],[442,443],[444,448],[444,445],[444,448],[450,446],[450,446],[447]]),
([w69,w14,w1,w2,w3,w67],[[440,441,514],[440,442,443],[440,444,448],[440,446,514],[449],[442,441,0],[444,448],[450],[441,447,514],[442,444,448],[442,443],[442,443],[444,448],[444,448],[447,451]]),
([w14,w0,w1,w2,w72,w67],[[441],[442,450,514],[444,448],[453],[450,449,447],[440,442,443],[440,444,445],[440,446,0],[440,449,447],[442,444,448],[442,446,455],[442,443],[444,446,3],[444,448],[451]]),
([w14,w75,w0,w1,w2,w67],[[450,446,0],[441],[442,450,514],[444,448],[450,451,514],[440,446,0],[442,443],[444,448],[449],[440,442,443],[440,444,445],[440,451,452],[442,444,448],[442,443],[444,448]]),
([w69,w68,w1,w2,w3,w67],[[1],[440,442,443],[440,444,448],[440,450,446],[0],[442,441,0],[444,448],[450,453],[0],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w85,w68,w0,w2,w3,w67],[[0],[440,442,443],[442,444,448],[442,443],[0],[441],[444,448],[450,453],[449],[440,444,445],[440,450,446],[0,447],[444,448],[444,448],[450,446]]),
([w85,w0,w2,w3,w67],[[0,440,441],[442,444,448,15],[442,443,450,446],[0],[15,0,445],[0,440,441],[0,440,441],[15,444,448],[15,444,448],[450,446,449,451]]),
([w0,w1,w2,w3,w86,w67],[[440,442,443],[440,444,445],[440,453,514],[440,441,514],[440,447,452],[442,444,448],[442,443],[442,443],[442,443],[444,448],[444,445],[444,448],[450],[447,451],[449,447,451]]),
([w87,w0,w1,w2,w3,w67],[[440,441],[442,443],[444,448],[450],[449,451],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w0,w1,w2,w3,w88,w67],[[440,441],[440,444,445],[440,441],[440,441],[440,441],[442,444,448],[442,443],[442,443],[442,443],[444,448],[444,448],[444,448],[446],[450,447,451],[449,447,451]]),
([w0,w1,w2,w89,w3,w67],[[442,443],[444,445],[440,441,514],[450,441,514],[441,449,447],[442,444,448],[442,0,514],[442,443],[442,443],[444,1,514],[444,448],[444,448],[446],[449,451],[450,449,451]]),
([w22,w0,w20,w2,w3,w67],[[440,443,0],[1],[444,445],[0],[449,447],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[0],[442,449,454],[444,448],[444,448],[449,451]]),
([w0,w90,w1,w2,w3,w67],[[440,0,514],[440,441],[440,444,445],[440,441],[440,441],[514],[444,1,514],[455],[454],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w0,w1,w2,w3,w67,w91],[[440,441],[440,444,445],[440,441],[440,441],[440,0,514],[444,448],[443,446,455],[443,454,514],[442,443,514],[444,448],[444,448],[444,1,514],[446,454,457],[450,446,0],[449]]),
([w92,w0,w1,w2,w3,w67],[[440,441],[442],[444,448],[450],[454],[440,441],[440,444,445],[440,441],[440,441],[444,448],[443,446,455],[449,447],[444,448],[444,448],[449,451]]),
([w93,w0,w1,w2,w3,w67],[[440,441],[442,443],[444,448],[450,446],[449],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w0,w20,w70,w2,w3,w67],[[440,441],[440,443,0],[440,444,445],[440,441],[440,441],[442,443,514],[442,444,448],[450],[442,449,514],[444,445],[443,446,514],[447],[444,448],[444,448],[449,451]]),
([w0,w20,w1,w2,w72,w67],[[440,441],[440,441],[440,444,445],[440,446,453],[440,441],[442],[444,448],[450,446,0],[450,449,457],[444,448],[443,446,0],[449,447],[444,446,6],[444,448],[451]]),
([w75,w0,w20,w1,w2,w67],[[440,441],[455],[443,446,0],[444,448],[449],[440,441],[440,441],[440,444,445],[440,441],[442],[444,448],[450,451,454],[444,448],[443,451,454],[444,448]]),
([w22,w94,w1,w2,w3,w67],[[0],[443],[444,445],[455],[449,447],[440,441],[440,444,445],[0],[440,441],[442,444,448],[0,446],[442,449,447],[444,448],[444,448],[449,451]]),
([w94,w1,w2,w3,w67],[[0,442,443],[440,444,445,16],[0],[440,441,449,447],[16,0,448],[0,442,443],[0,442,443],[16,444,448],[16,444,448],[449,451,446,514]]),
([w95,w0,w1,w2,w3,w67],[[440,0,514],[443],[444,445],[455],[447],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,450,446],[442,449,454],[444,448],[444,448],[450,446]]),
([w0,w1,w2,w3,w67,w96],[[440,441],[440,444,445],[440,441],[440,441],[440,441],[442,444,448],[442,443],[442,443],[442,443],[444,448],[444,448],[444,448],[447,446,514],[450,446,0],[449]]),
([w97,w0,w1,w2,w3,w67],[[440,0,514],[514],[444,1,514],[450],[447],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w0,w1,w2,w3,w98,w67],[[440,441],[440,444,445],[440,441],[440,441],[440,441],[442,444,448],[442,450,446],[442,443,514],[442,447,514],[444,448],[444,448],[444,448],[450,446],[450,446],[449]]),
([w71,w22,w0,w2,w3,w67],[[442,443,514],[440,441],[442,444,448],[442,446,514],[447],[440,443,0],[444,445],[450],[449,443,514],[440,444,445],[440,441],[440,441],[444,448],[444,448],[449,451]]),
([w22,w0,w1,w2,w72,w67],[[440,450,514],[443],[444,445],[455],[450,449,447],[440,441],[440,444,445],[440,446,453],[440,441],[442,444,448],[442,446,0],[442,449,447],[444,446,7],[444,448],[451]]),
([w22,w75,w0,w1,w2,w67],[[450,446,0],[440,450,514],[443],[444,445],[450,451,514],[440,441],[442,446,0],[444,448],[449],[440,441],[440,444,445],[440,441],[442,444,448],[442,451,454],[444,448]]),
([w99,w70,w1,w2,w3,w67],[[0],[440,441],[440,444,445],[440,441],[0],[443],[444,445],[450,455],[447],[442,444,448],[442,450,446],[0,449],[444,448],[444,448],[450,446]]),
([w99,w1,w2,w3,w67],[[0,442,443],[440,444,445,17],[440,441,450,446],[0],[17,0,448],[0,442,443],[0,442,443],[17,444,448],[17,444,448],[450,446,449,451]]),
([w71,w0,w70,w2,w3,w67],[[440,441],[1],[442,444,448],[442,450,446],[0],[440,443,0],[440,444,445],[440,441],[440,441],[444,445],[450,455],[0],[444,448],[444,448],[450,446]]),
([w0,w1,w2,w3,w100,w67],[[440,441],[440,444,445],[440,441],[440,441],[440,441],[442,444,448],[442,455,514],[442,443,514],[442,449,454],[444,448],[444,448],[444,448],[450],[449,451],[449,451]]),
([w101,w0,w1,w2,w3,w67],[[440,441],[442,443],[444,448],[450],[449,451],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w0,w1,w2,w3,w102,w67],[[440,441],[440,444,445],[440,441],[440,441],[440,441],[442,444,448],[442,443],[442,443],[442,443],[444,448],[444,448],[444,448],[446],[450,449,451],[449,451]]),
([w0,w1,w2,w103,w3,w67],[[440,441],[440,444,445],[440,0,514],[440,441],[440,441],[444,448],[442,443,514],[450,443,514],[449,447],[444,1,514],[444,448],[444,448],[446],[449,451],[450,449,451]]),
([w1,w2,w72,w3,w104,w67],[[442,444,448],[442,0,514],[442,443],[440,441],[442,443],[444,18,514],[444,448],[440,444,445],[444,448],[453],[514],[452],[440,441],[450,449,456],[440,441]]),
([w105,w0,w1,w2,w3,w67],[[440],[442,443],[444,445],[450,446],[449,447],[442,443],[444,445],[450,446],[449,447],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w105,w1,w2,w72,w3,w67],[[440,441],[440,444,445],[0],[440,441],[440,441],[442,444,448],[442,514],[442,443],[442,443],[444,19,514],[444,448],[444,448],[446],[451],[450,449,456]]),
([w105,w1,w2,w3,w67],[[440,441,442,443],[19,444,445],[440,441,450,446],[440,441,449,447],[19,444,448],[442,443,450,446],[442,443,449,447],[19,444,448],[19,444,448],[450,446,449,451]]),
([w0,w2,w72,w3,w106,w67],[[440,444,445],[440,0,514],[440,441],[440,441],[440,441],[444,20,514],[444,448],[442,444,448],[444,448],[455],[514],[454],[442,443],[450,449,456],[442,443]]),
([w107,w0,w1,w2,w3,w67],[[440,441],[442],[444,448],[450,446],[449,447],[440,441],[440,444,445],[440,441],[440,441],[444,448],[450,446],[449,447],[444,448],[444,448],[450,446]]),
([w107,w0,w2,w72,w3,w67],[[440,441],[442,444,448],[0],[442,443],[442,443],[440,444,445],[440,514],[440,441],[440,441],[444,21,514],[444,448],[444,448],[446],[451],[450,449,456]]),
([w107,w0,w2,w3,w67],[[440,441,442,443],[21,444,448],[442,443,450,446],[442,443,449,447],[21,444,445],[440,441,450,446],[440,441,449,447],[21,444,448],[21,444,448],[450,446,449,451]]),
([w108,w0,w1,w72,w3,w67],[[440,444,445],[442,444,448],[1],[10,448],[10,444],[440,441],[440,514],[440,441],[440,441],[442,514],[442,443],[442,443],[446],[451],[450,449,456]]),
([w108,w0,w1,w3,w67],[[440,444,445,514],[442,444,448,514],[10,448,446],[10,444,451],[440,441,442,443],[440,441,450,446],[440,441,449,447],[442,443,450,446],[442,443,449,447],[450,446,449,451]]),
([w74,w0,w1,w2,w72,w67],[[440,441],[442,443],[444,448],[1],[456],[440,441],[440,444,445],[440,446,453],[440,441],[442,444,448],[442,446,455],[442,443],[444,446,458],[444,448],[514]]),
([w74,w0,w1,w2,w3,w67],[[440,441],[442,443],[444,448],[450],[451],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,446,514]]),
([w75,w0,w1,w2,w72,w3],[[440,441],[442,443],[444,448],[1],[456],[440,441],[440,444,445],[440,451,452],[440,441],[442,444,448],[442,451,454],[442,443],[444,451,459],[444,448],[514]]),
([w75,w0,w1,w2,w3,w67],[[440,441],[442,443],[444,448],[446],[449],[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,451,514]]),
([w0,w1,w2,w72,w3,w73],[[440,441],[440,444,445],[440,451,452],[440,441],[440,449,447],[442,444,448],[442,451,454],[442,443],[442,449,447],[444,451,459],[444,448],[444,449,514],[446],[514],[450]]),
([w0,w1,w2,w72,w67,w73],[[440,441],[440,444,445],[440,446,453],[440,441],[440,450,514],[442,444,448],[442,446,455],[442,443],[442,450,514],[444,446,458],[444,448],[444,450,514],[451],[514],[449]]),
([w109,w0,w1,w2,w3,w67],[[440],[442,443],[444,445],[450,446,453],[449,447,452],[442,443],[444,445],[446,453],[447,452],[442,444,448],[442,443],[442,443],[444,448],[444,448],[447,451]]),
([w109,w1,w2,w3,w67,w73],[[440,441],[440,444,445],[440,441],[440,441],[0],[442,444,448],[442,443],[442,443],[442,514],[444,448],[444,448],[444,22,514],[446,451,456],[514],[447]]),
([w109,w1,w2,w3,w67],[[440,441,442,443],[22,444,445],[440,441,446,453],[440,441,447,452],[22,444,448],[442,443,446,455],[442,443,447,451],[22,444,448],[22,444,448],[447,451,446,514]]),
([w110,w1,w2,w3,w67,w73],[[440,441],[440,444,445],[440,441],[440,441],[514],[442,444,448],[442,443],[442,443],[442,0,514],[444,448],[444,448],[444,23,514],[446,451,456],[450],[449]]),
([w0,w111,w1,w2,w3,w67],[[440,441],[440,441],[440,444,445],[440,441],[440,441],[442],[444,448],[450,446,455],[449,454],[444,448],[446,455],[449,454],[444,448],[444,448],[449,451]]),
([w0,w111,w2,w3,w67,w73],[[440,441],[440,444,445],[440,441],[440,441],[440,514],[442,444,448],[442,443],[442,443],[0],[444,448],[444,448],[444,24,514],[446,451,456],[514],[449]]),
([w0,w111,w2,w3,w67],[[440,441,442,443],[24,444,445],[440,441,446,453],[440,441,449,451],[24,444,448],[442,443,446,455],[442,443,449,454],[24,444,448],[24,444,448],[449,451,446,514]]),
([w112,w0,w2,w3,w67,w73],[[440,441],[442,444,448],[442,443],[442,443],[514],[440,444,445],[440,441],[440,441],[440,0,514],[444,448],[444,448],[444,25,514],[446,451,456],[450],[447]]),
([w0,w1,w113,w3,w67,w73],[[440,441],[440,444,445],[440,441],[440,441],[440,514],[442,444,448],[442,443],[442,443],[442,514],[11,444],[11,448],[1],[446,451,456],[514],[514]]),
([w0,w1,w113,w3,w67],[[440,441,442,443],[440,444,445,514],[440,441,446,453],[440,441,451,452],[442,444,448,514],[442,443,446,455],[442,443,451,454],[11,444,446],[11,448,451],[446,451,456,514]]),
([w74,w0,w1,w2,w3,w73],[[440,441],[442,443],[444,448],[456],[1],[440,441],[440,444,445],[440,441],[440,449,447],[442,444,448],[442,443],[442,449,447],[444,448],[444,449,514],[514]]),
([w75,w0,w1,w2,w67,w73],[[440,441],[442,443],[444,448],[456],[1],[440,441],[440,444,445],[440,441],[440,450,514],[442,444,448],[442,443],[442,450,514],[444,448],[444,450,514],[514]]),
([w114,w0,w1,w2,w3,w67],[[441],[442,0,514],[444,448],[450,446,453],[449,447],[440,442,443],[440,444,445],[440,446,453],[440,449,447],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w0,w115,w1,w2,w3,w67],[[440,0,514],[440,441],[440,444,445],[440,441],[440,441],[443],[444,445],[450,446,455],[449,447],[442,444,448],[442,446,455],[442,449,447],[444,448],[444,448],[449,451]]),
([w0,w1,w2,w72,w3,w67],[[440,441],[440,444,445],[440,0,514],[440,441],[440,441],[442,444,448],[442,0,514],[442,443],[442,443],[444,1,514],[444,448],[444,448],[446],[451],[450,449,456]]),
([w0,w1,w2,w3,w67,w73],[[440,441],[440,444,445],[440,441],[440,441],[440,0,514],[442,444,448],[442,443],[442,443],[442,0,514],[444,448],[444,448],[444,1,514],[446,451,456],[450],[449]]),
([w74,w75,w0,w1,w2,w3],[[514],[440,441],[442,443],[444,448],[450],[440,441],[442,443],[444,448],[446],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w74,w75,w0,w1,w2,w67],[[514],[440,441],[442,443],[444,448],[451],[440,441],[442,443],[444,448],[449],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w74,w75,w0,w1,w2],[[456,514],[440,441,450,451],[442,443,450,451],[444,448,450,451],[440,441,449,447],[442,443,449,447],[444,448,449,446],[440,441,442,443],[440,444,445,26],[26,444,448]]),
([w116,w0,w1,w2,w3,w67],[[440],[442,443],[444,448],[450,446],[449,447,452],[442,443],[444,445],[450,446],[441,447,452],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w0,w117,w1,w2,w3,w67],[[440,441],[440,441],[440,444,445],[440,441],[440,441],[442],[444,448],[450,446],[449,454],[444,448],[450,446],[449,454],[444,448],[444,448],[450,446]])]
noncomputable def b2_D4 : List StD := [
([w105,w1,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w118,w0,w2,w3,w67],[[440,441],[442,444,448],[442,443],[442,443],[440,444,445],[440,441],[440,441],[444,448],[444,448],[450,446]]),
([w119,w0,w1,w3,w67],[[440,444,445],[442,444,448],[444,448],[444,448],[440,441],[440,441],[440,441],[442,443],[442,443],[450,446]]),
([w68,w1,w2,w3,w77],[[442,441,460],[444,448],[441,452],[449],[442,461],[442,443],[440,451],[444,448],[440,451],[440,447]]),
([w109,w1,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[447,451]]),
([w0,w120,w2,w3,w67],[[440,442,441],[444,445],[441,446,453],[441,449,451],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w0,w1,w121,w3,w67],[[442,443],[440,462],[441,446,453],[441,451,452],[442,444,448],[442,443],[442,443],[444,448],[444,448],[446,451,456]]),
([w12,w1,w2,w86,w67],[[440,453],[440,453],[450],[440,453],[442,463],[442,443],[442,443],[444,445],[444,448],[441,0]]),
([w0,w80,w2,w72,w67],[[440,441],[440,444,445],[440,446,453],[440,441],[442,444,448],[442,446,455],[442,443],[444,446,458],[444,448],[451]]),
([w75,w0,w80,w2,w67],[[440,441],[442,443],[444,448],[449],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w0,w122,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w75,w0,w1,w2,w82],[[440,441],[442,443],[444,448],[447],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w0,w123,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w0,w1,w124,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[447,451]]),
([w69,w1,w2,w3,w84],[[440,449],[440,444,448],[440,449],[452],[442,444,448],[442,443],[442,443],[444,448],[444,445],[450,446]]),
([w14,w1,w2,w89,w67],[[442,450,441],[444,448],[453],[450,441],[442,444,448],[440,446],[442,443],[440,446],[444,448],[440,446]]),
([w125,w0,w2,w3,w67],[[440,442,441],[442,444,448],[442,443],[442,443],[444,445],[450,446],[441,449,447],[444,448],[444,448],[450,446]]),
([w126,w0,w1,w3,w67],[[440,462],[442,444,448],[444,448],[444,448],[442,443],[450,446],[441,449,447],[442,443],[442,443],[450,446]]),
([w127,w1,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w107,w0,w2,w3,w67],[[440,441],[442,444,448],[442,443],[442,443],[440,444,445],[440,441],[440,441],[444,448],[444,448],[450,446]]),
([w128,w0,w1,w3,w67],[[440,444,445],[442,444,448],[444,448],[444,448],[440,441],[440,441],[440,441],[442,443],[442,443],[450,446]]),
([w129,w1,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[444,448],[443,446,455],[443,447,451],[444,448],[444,448],[447,451]]),
([w0,w70,w2,w3,w91],[[440,443,460],[440,461],[440,441],[440,442,451],[444,445],[443,454],[447],[444,448],[442,451],[442,449]]),
([w0,w111,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w0,w1,w130,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,464],[443,446,455],[443,451,454],[444,448],[444,448],[446,451,457]]),
([w0,w20,w2,w100,w67],[[440,441],[440,463],[440,441],[440,441],[442,455],[450],[442,455],[444,448],[444,448],[449,451]]),
([w94,w1,w2,w72,w67],[[440,441],[440,444,445],[440,446,453],[440,441],[442,444,448],[442,446,455],[442,443],[444,446,458],[444,448],[451]]),
([w75,w94,w1,w2,w67],[[440,441],[442,443],[444,448],[449],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w131,w1,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w75,w0,w1,w2,w96],[[440,441],[442,443],[444,448],[449],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w132,w1,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w0,w1,w133,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w71,w0,w2,w3,w98],[[440,441],[442,444,448],[442,447],[454],[440,444,445],[440,441],[440,441],[444,448],[444,448],[450,446]]),
([w22,w0,w2,w103,w67],[[440,450,443],[444,445],[455],[450,443],[440,444,445],[440,442,446],[440,441],[442,446],[444,448],[442,446]]),
([w134,w1,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[444,448],[450,446],[449,447],[444,448],[444,448],[450,446]]),
([w135,w0,w1,w3,w67],[[440,444,445],[442,464],[444,448],[444,448],[440,441],[440,441],[440,441],[450,446],[449,447],[450,446]]),
([w107,w2,w3,w104,w67],[[442,444,448],[442,443],[440,441],[442,443],[444,448],[440,444,445],[444,448],[440,441],[450,453],[440,441]]),
([w108,w1,w3,w104,w67],[[442,444,448],[18,448],[18,445],[18,444],[442,443],[440,441],[442,443],[440,441],[450,453],[440,441]]),
([w105,w2,w3,w106,w67],[[440,444,445],[440,441],[440,441],[440,441],[444,448],[442,444,448],[444,448],[442,443],[450,455],[442,443]]),
([w105,w107,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[450,446]]),
([w105,w108,w1,w3,w67],[[19,444],[440,441],[440,441],[440,441],[442,444,448],[19,448],[19,444],[442,443],[442,443],[450,446]]),
([w108,w0,w3,w106,w67],[[440,444,445],[20,448],[20,448],[20,444],[440,441],[440,441],[440,441],[442,443],[450,455],[442,443]]),
([w107,w108,w0,w3,w67],[[21,444],[440,441],[442,443],[442,443],[440,444,445],[21,448],[21,444],[440,441],[440,441],[450,446]]),
([w136,w108,w1,w3,w67],[[444],[440,441],[440,441],[440,441],[442,445,514],[19,445],[19,451],[442,443],[442,443],[450,446]]),
([w137,w108,w1,w3,w67],[[445],[440,441],[440,441],[440,441],[442,444,448],[18,448],[18,444],[442,443],[442,443],[450,446]]),
([w138,w108,w0,w3,w67],[[444],[440,441],[442,443],[442,443],[440,448,514],[21,448],[21,451],[440,441],[440,441],[450,446]]),
([w139,w108,w0,w3,w67],[[448],[440,441],[442,443],[442,443],[440,444,445],[20,445],[20,444],[440,441],[440,441],[450,446]]),
([w74,w75,w0,w1,w2],[[456],[440,441],[442,443],[444,448],[440,441],[442,443],[444,448],[440,441],[440,444,445],[442,444,448]]),
([w0,w1,w113,w72,w3],[[440,441],[440,444,445],[440,451,452],[440,441],[442,444,448],[442,451,454],[442,443],[444,451,459],[444,448],[446]]),
([w140,w0,w1,w2,w3],[[440,449,447],[442,449,447],[444,449,451],[450,446],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w109,w1,w2,w72,w67],[[440,441],[440,444,445],[440,446,453],[440,441],[442,444,448],[442,446,455],[442,443],[444,446,458],[444,448],[451]]),
([w0,w111,w2,w72,w67],[[440,441],[440,444,445],[440,446,453],[440,441],[442,444,448],[442,446,455],[442,443],[444,446,458],[444,448],[451]]),
([w0,w1,w113,w72,w67],[[440,441],[440,444,445],[440,446,453],[440,441],[442,444,448],[442,446,455],[442,443],[444,446,458],[444,448],[451]]),
([w140,w0,w1,w2,w67],[[440,450,446],[442,450,446],[444,450,446],[450,446],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w109,w111,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[446,451,456]]),
([w112,w109,w2,w3,w67],[[440,441],[442,444,448],[442,443],[442,443],[440,444,445],[440,441],[440,441],[444,448],[444,448],[447,451]]),
([w109,w1,w113,w3,w67],[[440,441],[22,444],[440,441],[440,441],[442,444,448],[442,443],[442,443],[22,444],[22,448],[446,451,456]]),
([w75,w109,w1,w2,w67],[[440,441],[442,443],[444,448],[447],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w110,w111,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w110,w1,w113,w3,w67],[[440,441],[23,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[23,444],[23,448],[446,451,456]]),
([w0,w111,w113,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[24,444],[442,443],[442,443],[24,444],[24,448],[446,451,456]]),
([w75,w0,w111,w2,w67],[[440,441],[442,443],[444,448],[449],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w112,w0,w113,w3,w67],[[440,441],[25,448],[442,443],[442,443],[440,444,445],[440,441],[440,441],[25,444],[25,448],[446,451,456]]),
([w75,w0,w1,w113,w67],[[440,441],[442,443],[11,444],[456],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w74,w0,w1,w113,w3],[[440,441],[442,443],[11,448],[456],[440,441],[440,444,445],[440,441],[442,444,448],[442,443],[444,448]]),
([w141,w1,w113,w3,w67],[[440,441],[444],[440,441],[440,441],[442,445,514],[442,443],[442,443],[22,446],[22,445],[446,451,456]]),
([w142,w1,w113,w3,w67],[[440,441],[445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[23,444],[23,448],[446,451,456]]),
([w0,w143,w113,w3,w67],[[440,441],[440,448,514],[440,441],[440,441],[444],[442,443],[442,443],[24,446],[24,448],[446,451,456]]),
([w144,w0,w113,w3,w67],[[440,441],[448],[442,443],[442,443],[440,444,445],[440,441],[440,441],[25,444],[25,445],[446,451,456]]),
([w145,w0,w2,w3,w67],[[440,441],[442,444,448],[442,443],[442,443],[440,444,445],[440,441],[440,441],[444,448],[444,448],[449,451]]),
([w146,w1,w2,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[449,451]]),
([w108,w0,w1,w3,w67],[[440,444,445],[442,444,448],[444,448],[444,448],[440,441],[440,441],[440,441],[442,443],[442,443],[450,446]]),
([w0,w1,w113,w3,w67],[[440,441],[440,444,445],[440,441],[440,441],[442,444,448],[442,443],[442,443],[444,448],[444,448],[446,451,456]]),
([w74,w140,w0,w1,w2],[[450],[440,441],[442,443],[444,448],[440,449,447],[442,449,447],[444,449,446],[440,441],[440,444,445],[442,444,448]]),
([w75,w140,w0,w1,w2],[[449],[440,441],[442,443],[444,448],[440,450,451],[442,450,451],[444,450,451],[440,441],[440,444,445],[442,444,448]])]
noncomputable def b2_D3 : List StD := [
([w136,w138,w3,w67],[[440,441],[440,441],[440,441],[442,443],[442,443],[450,446]]),
([w141,w143,w3,w67],[[440,441],[440,441],[440,441],[442,443],[442,443],[446,451,456]])]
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
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 16 b2_D5 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  · exact b2_C5x1
  · exact b2_C5x2
  · exact b2_C5x3
  · exact b2_C5x4
  · exact b2_C5x5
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
def b3_T : Nat := 0xfffff8f0ee000000fffff8f0ee000000
def b3_R : List Nat := [0, 1, 2, 3, 4, 5]
def b3_E : List (Nat × Nat × Nat) := [(0,24,25),(1,24,26),(2,32,36),(3,17,25),(4,9,25),(5,4,36)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0xf0f0f0f0f0f0f0f,8,[0, 1, 3, 5, 4]) := mkSlice (w:=0) b3_B b2_B b2_L (by decide +kernel)
def b3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,8,[0, 1, 3, 5, 4])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],[[]])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b3_D8 : List StD := [
([w0,w1,w2,w3,w67,w147],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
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
def b4_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b4_R : List Nat := [0, 1, 2, 3]
def b4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
def b4_Z : List SliceD := []
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  intro s h; cases h
def b4_C : List (Nat × List (Nat × Nat × Nat)) := []
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[(6,4),(7,5),(6,2),(7,3),(9,8),(9,1),(12,4),(12,8),(11,3)],[],[[]])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b4_D3 : List StD := [
([w0,w1,w2,w3],[[440,441],[442,443],[444,445,446],[440,442,447],[440,445,448],[442,447]])]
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
theorem b4_L : LowN true b4_R b4_T 4 := lowSearch b4_B b4_I3 (by decide +kernel)
def b5_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b5_R : List Nat := [0, 1, 2, 3]
def b5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b5_B b1_B b1_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],[[]])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b5_D4 : List StD := [
([w0,w1,w2,w3],[[0],[0],[0],[0],[0],[0]])]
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
def b6_T : Nat := 0xffffeae0fc000000ffffeae0fc000000
def b6_R : List Nat := [0, 1, 2, 3, 4, 5]
def b6_E : List (Nat × Nat × Nat) := [(0,36,37),(1,24,26),(2,24,28),(3,18,26),(4,10,26),(5,5,37)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0x2222222222222222,6,[2, 3, 4, 5]) := mkSlice (w:=1) b6_B b0_B b0_L (by decide +kernel)
theorem b6_S1 : SliceN true b6_R b6_T (0x5050505050505050,4,[1, 3, 4, 5]) := mkSlice (w:=4) b6_B b4_B b4_L (by decide +kernel)
theorem b6_S2 : SliceN true b6_R b6_T (0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]) := mkSlice (w:=1) b6_B b5_B b5_L (by decide +kernel)
theorem b6_S3 : SliceN true b6_R b6_T (0x5500550055005500,6,[1, 2, 5, 4]) := mkSlice (w:=8) b6_B b0_B b0_L (by decide +kernel)
theorem b6_S4 : SliceN true b6_R b6_T (0x3030303030303030,4,[0, 3, 4, 5]) := mkSlice (w:=4) b6_B b4_B b4_L (by decide +kernel)
theorem b6_S5 : SliceN true b6_R b6_T (0xc0c0c0c0c0c0c0c,5,[0, 3, 5, 4]) := mkSlice (w:=2) b6_B b5_B b5_L (by decide +kernel)
theorem b6_S6 : SliceN true b6_R b6_T (0xffff00000000,4,[1, 3, 0, 2]) := mkSlice (w:=32) b6_B b4_B b4_L (by decide +kernel)
def b6_Z : List SliceD := [(0x2222222222222222,6,[2, 3, 4, 5]),(0x5050505050505050,4,[1, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]),(0x5500550055005500,6,[1, 2, 5, 4]),(0x3030303030303030,4,[0, 3, 4, 5]),(0xc0c0c0c0c0c0c0c,5,[0, 3, 5, 4]),(0xffff00000000,4,[1, 3, 0, 2])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,b6_S1,b6_S2,b6_S3,b6_S4,b6_S5,b6_S6,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(2,[]),(1,[]),(5,[]),(3,[(1,1,3)]),(6,[]),(3,[(3,1,3)]),(3,[(1,1,2)]),(3,[(3,1,2)]),(0,[(0,2,3)]),(3,[(0,2,3)]),(0,[(1,2,3)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(0,[(2,2,3)]),(3,[(2,2,3)]),(0,[(3,2,3)]),(4,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[(26,24),(27,25),(26,18),(38,36),(28,20),(26,10),(28,12),(28,24),(37,33),(37,5),(41,33),(48,32),(48,16),(29,25),(30,14),(52,36),(41,9),(38,34),(45,13),(52,20),(26,42),(27,11),(49,33),(37,36),(41,40),(43,42),(38,6),(50,34)],[],[[]])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b6_D8 : List StD := [
([w0,w1,w2,w3,w67,w147],[[0,440,441],[0,1],[0,1,442],[0,1],[0,1],[0,440,443],[0,1,442],[0,440,443],[0,440,443],[1,442,444],[445,446,447,448,2,514],[447,448,2,449,514],[1,442,450],[1,442,450],[445,449,451,452,514]])]
noncomputable def b6_D7 : List StD := [
([w0,w1,w2,w3,w67,w148,w147],[[2,440,3],[3,447,453],[3,2],[3,2],[3,0,1],[3,2],[3,2],[440,443,442,444],[440,443,446,454],[3,0,4],[4,440,443],[3,2],[2,3],[3,448],[3,2],[442,450,446,455],[3,450,1,5],[5,442,450],[2],[446,455,449,452],[3,456,6,514]]),
([w149,w0,w1,w2,w3,w67,w147],[[3,0,1],[3,4,440],[3,447],[3,442,1,7],[2],[3,452,6],[3,2],[3,448,7],[3,2],[3,2],[3,2],[3,2],[7,4,444],[4,6,440],[4,6,440],[3,2],[2,3],[3,2],[7,6,442],[7,6,442],[6,446,455]]),
([w0,w1,w2,w3,w67,w147,w150],[[3,2],[3,448,457],[3,2],[3,2],[3,2],[3,0,1],[3,2],[4,440,443],[4,6,440],[4,6,440],[3,4,440],[3,2],[3,2],[2,3],[3,447],[6,442,445,451],[6,442,449,458],[3,442,1,8],[6,445,451],[3,445,6],[2]]),
([w151,w0,w1,w2,w3,w67,w147],[[3,0,1],[3,4,0],[6],[3,450,1,9],[3,451,6,514],[2],[3,2],[3,447,453],[3,2],[3,2],[3,2],[3,2],[9,4,444],[4,440,443],[4,440,443],[3,2],[3,2],[2,3],[9,442,450],[9,442,450],[445,451,449,459]]),
([w0,w1,w2,w3,w152,w67,w147],[[440,441,10],[10,447,11],[10,442,11],[10,11],[10,11],[10,11],[10,440,443],[10,11,442],[10,6,4],[10,6,440],[10,6,440],[11,442,444],[6,2,3,514],[6,445,446],[6,447,449,456],[11,6,514],[11,6,442],[11,6,442],[6,451],[6,452],[6,445,449,460]]),
([w0,w1,w2,w3,w67,w147,w153],[[440,441,12],[12,447,13],[12,442,13],[12,13],[12,13],[12,13],[12,440,443],[12,13,442],[12,6,440],[12,6,440],[12,6,4],[13,442,444],[6,447,451,455],[6,447,452,459],[6,2,3,514],[13,6,442],[13,6,442],[13,6,514],[6,451,452,460],[6,445],[6,449]]),
([w154,w0,w1,w2,w3,w67,w147],[[6,0,1],[6,440,0,4],[6,447,3,2],[6,442,1,14],[6,445],[6,452],[14,441,15],[15,14],[15,442,14],[15,14],[15,14],[15,440,443],[15,14,442],[15,6,440],[15,6,440],[14,442,444],[6,447,451,455],[6,447,449,456],[14,6,442],[14,6,442],[6,449,451,514]]),
([w155,w0,w1,w2,w3,w67,w147],[[6,0,1],[6,440,0,4],[6,447,3,2],[6,442,1,16],[6,451],[6,449],[16,441,17],[17,16],[17,442,16],[17,16],[17,16],[17,440,443],[17,16,442],[17,6,440],[17,6,440],[16,442,444],[6,445,446],[6,447,452,459],[16,6,442],[16,6,442],[6,445,452,514]])]
noncomputable def b6_D6 : List StD := [
([w0,w1,w2,w3,w67,w156,w147],[[440,441],[447,453],[442,450],[445,461],[0,3],[456,3],[440,443],[440,443],[440,443],[440,443],[440,443],[442,444],[445,446],[6],[447,6],[442,450],[442,1,514],[442,450],[445,455],[445,455],[449]]),
([w0,w1,w2,w3,w67,w157,w147],[[440,441],[447,453],[442,450],[451,462],[0,3],[449,452],[440,443],[440,443],[440,443],[440,443],[440,443],[442,444],[447,6],[6],[447,6],[442,450],[442,1,514],[442,450],[445],[449,452],[449,452]]),
([w0,w1,w3,w67,w158,w147],[[3,441,18],[3,450,463,464],[3,6,461],[3,447,453],[3,6,449],[18,440,443],[18,6,440],[3,440,18],[18,6,440],[6,442,445,455],[3,442,447,448],[6,442,449,456],[3,6,445],[6,445,455],[3,6,447]]),
([w159,w0,w1,w2,w67,w147],[[11,463,464],[440,443,442,444],[442,444,447,448],[11,6],[11,442,449],[11,441,463,465],[11,453,463,464],[11,6,461],[11,6,449],[440,443,447,457],[6,440,445,446],[6,440,449,466],[6,445,446],[6,447,449,456],[6,445,451]]),
([w160,w0,w1,w3,w67,w147],[[3,447,453],[3,440,18],[3,442,447,448],[3,6,447],[3,6,447],[3,18,441],[3,463,464],[3,6,462],[3,6,449],[18,440,443],[18,6,440],[18,6,440],[6,442,446,451],[6,442,449,458],[6,446,451]]),
([w0,w1,w2,w161,w67,w147],[[13,441,463,465],[13,453,463,464],[13,463,464],[13,6,462],[13,6,449],[440,443,447,457],[440,443,442,444],[6,440,451,467],[6,440,449,466],[442,444,447,448],[6,447,451,455],[6,447,449,452],[13,442,451],[13,6],[6,449,452]]),
([w154,w155,w0,w1,w2,w3],[[6,460],[6,445,461],[6,440,445,446],[6,445,446],[6,442,445,452],[6,449,466],[6,440,449,466],[6,447,449,456],[6,442,449,456],[440,441,463,465],[447,453,463,464],[442,450,463,464],[440,443,447,457],[440,443,442,444],[442,444,447,448]])]
noncomputable def b6_D5 : List StD := [
([w162,w0,w1,w2,w67,w147],[[442,450],[440,443],[442,444],[442,450],[442,450],[440,441],[447,453],[445,461],[463,449,466],[440,443],[440,443],[440,443],[445,446],[447,448],[445,451]]),
([w0,w1,w2,w163,w67,w147],[[440,441],[447,453],[442,450],[463,451,462],[463,449,466],[440,443],[440,443],[440,443],[440,443],[442,444],[447,448],[447,448],[442,450],[442,450],[449,452]])]
def b6_D4 : List StD := []
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C5x0 : levelOK true b6_T b6_t 4 (b6_D4.map Prod.fst) ((b6_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I5 : LevelN true b6_T 5 b6_D5 := levelStep b6_B b6_W b6_I4 (chunks 16 b6_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C5x0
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C8x0 : levelOK true b6_T b6_t 7 (b6_D7.map Prod.fst) ((b6_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I8 : LevelN true b6_T 8 b6_D8 := levelStep b6_B b6_W b6_I7 (chunks 16 b6_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C8x0
  ))
theorem b6_L : LowN true b6_R b6_T 9 := lowSearch b6_B b6_I8 (by decide +kernel)
def b7_T : Nat := 0xffffa800c0000000ffffa800c0000000
def b7_R : List Nat := [0, 1, 2, 3, 4, 5]
def b7_E : List (Nat × Nat × Nat) := [(0,42,43),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,11,43)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b7_B b2_B b2_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],[[]])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b7_D8 : List StD := [
([w0,w1,w2,w3,w67,w147],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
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
def b8_T : Nat := 0xffc08080ffc08080ffc08080ffc08080
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,6,22)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xcccccccc,4,[0, 3, 4, 2]) := mkSlice (w:=2) b8_B b4_B b4_L (by decide +kernel)
def b8_Z : List SliceD := [(0xcccccccc,4,[0, 3, 4, 2])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],[[]])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b8_D4 : List StD := [
([w0,w1,w2,w3,w67],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b8_D3 : List StD := []
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C4x0 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 16 b8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C4x0
  ))
theorem b8_L : LowN true b8_R b8_T 5 := lowSearch b8_B b8_I4 (by decide +kernel)
def b9_T : Nat := 0xfffffac0fffffac0fffffac0fffffac0
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xffff,4,[0, 1, 2, 3]) := mkSlice (w:=0) b9_B b4_B b4_L (by decide +kernel)
def b9_Z : List SliceD := [(0xffff,4,[0, 1, 2, 3])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[[]])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b9_D4 : List StD := [
([w0,w1,w2,w3,w67],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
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
def b10_T : Nat := 0xfac00000fac00000fac00000fac00000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) b10_B b4_B b4_L (by decide +kernel)
def b10_Z : List SliceD := [(0xffff0000,4,[0, 1, 2, 3])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],[[]])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b10_D4 : List StD := [
([w0,w1,w2,w3,w67],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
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
theorem b10_L : LowN true b10_R b10_T 5 := lowSearch b10_B b10_I4 (by decide +kernel)
def b11_T : Nat := 0xfff08000fff08000fff08000fff08000
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,4,20)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b11_B b5_B b5_L (by decide +kernel)
def b11_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],[[]])
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b11_D5 : List StD := [
([w0,w1,w2,w3,w67],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b11_D4 : List StD := []
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C5x0 : levelOK true b11_T b11_t 4 (b11_D4.map Prod.fst) ((b11_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I5 : LevelN true b11_T 5 b11_D5 := levelStep b11_B b11_W b11_I4 (chunks 16 b11_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C5x0
  ))
theorem b11_L : LowN true b11_R b11_T 6 := lowSearch b11_B b11_I5 (by decide +kernel)
def b12_T : Nat := 0xfff88000fff88000fff88000fff88000
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,3,19)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b12_B b0_B b0_L (by decide +kernel)
def b12_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],[[]])
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b12_D6 : List StD := [
([w0,w1,w2,w3,w67],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b12_D5 : List StD := []
theorem b12_I5 : LevelN true b12_T 5 b12_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C6x0 : levelOK true b12_T b12_t 5 (b12_D5.map Prod.fst) ((b12_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN true b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 16 b12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  ))
theorem b12_L : LowN true b12_R b12_T 7 := lowSearch b12_B b12_I6 (by decide +kernel)
def b13_T : Nat := 0xfff8c000fff8c000fff8c000fff8c000
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b13_B b0_B b0_L (by decide +kernel)
def b13_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],[[]])
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b13_D6 : List StD := [
([w0,w1,w2,w3,w67],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
def b13_D5 : List StD := []
theorem b13_I5 : LevelN true b13_T 5 b13_D5 := by intro s h; cases h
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
def b14_T : Nat := 0xeaa8ea88e8a8c888eaa8c888a8a88888
def b14_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,38,46),(4,5,21),(5,14,46),(6,14,78)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[5, 6, 4, 3, 1, 0]) := mkSlice (w:=4) b14_B b3_B b3_L (by decide +kernel)
theorem b14_S1 : SliceN true b14_R b14_T (0xff00ff00ff00ff00ff00ff00ff00ff00,9,[4, 6, 5, 2, 1, 0]) := mkSlice (w:=8) b14_B b6_B b6_L (by decide +kernel)
theorem b14_S2 : SliceN true b14_R b14_T (0xffff0000ffff0000ffff0000ffff,9,[2, 5, 6, 3, 0, 1]) := mkSlice (w:=0) b14_B b7_B b7_L (by decide +kernel)
theorem b14_S3 : SliceN true b14_R b14_T (0x22222222222222222222222222222222,5,[6, 3, 5, 2, 4]) := mkSlice (w:=1) b14_B b8_B b8_L (by decide +kernel)
theorem b14_S4 : SliceN true b14_R b14_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[2, 6, 5, 4, 1]) := mkSlice (w:=9) b14_B b9_B b9_L (by decide +kernel)
theorem b14_S5 : SliceN true b14_R b14_T (0xaaaaaaaa00000000aaaaaaaa00000000,5,[2, 6, 3, 4, 1]) := mkSlice (w:=33) b14_B b9_B b9_L (by decide +kernel)
theorem b14_S6 : SliceN true b14_R b14_T (0x33003300330033003300330033003300,5,[2, 6, 5, 4, 0]) := mkSlice (w:=8) b14_B b10_B b10_L (by decide +kernel)
theorem b14_S7 : SliceN true b14_R b14_T (0x33333333000000003333333300000000,5,[2, 6, 3, 4, 0]) := mkSlice (w:=32) b14_B b10_B b10_L (by decide +kernel)
theorem b14_S8 : SliceN true b14_R b14_T (0xffff000000000000ffff0000,6,[3, 6, 1, 2, 0]) := mkSlice (w:=16) b14_B b11_B b11_L (by decide +kernel)
theorem b14_S9 : SliceN true b14_R b14_T (0xffff0000ffff0000,7,[3, 5, 1, 2, 0]) := mkSlice (w:=16) b14_B b12_B b12_L (by decide +kernel)
theorem b14_S10 : SliceN true b14_R b14_T (0xffff0000ffff00000000000000000000,7,[5, 3, 1, 2, 0]) := mkSlice (w:=80) b14_B b13_B b13_L (by decide +kernel)
theorem b14_S11 : SliceN true b14_R b14_T (0xffffffff000000000000000000000000,7,[4, 2, 1, 3, 0]) := mkSlice (w:=96) b14_B b13_B b13_L (by decide +kernel)
def b14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[5, 6, 4, 3, 1, 0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[4, 6, 5, 2, 1, 0]),(0xffff0000ffff0000ffff0000ffff,9,[2, 5, 6, 3, 0, 1]),(0x22222222222222222222222222222222,5,[6, 3, 5, 2, 4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[2, 6, 5, 4, 1]),(0xaaaaaaaa00000000aaaaaaaa00000000,5,[2, 6, 3, 4, 1]),(0x33003300330033003300330033003300,5,[2, 6, 5, 4, 0]),(0x33333333000000003333333300000000,5,[2, 6, 3, 4, 0]),(0xffff000000000000ffff0000,6,[3, 6, 1, 2, 0]),(0xffff0000ffff0000,7,[3, 5, 1, 2, 0]),(0xffff0000ffff00000000000000000000,7,[5, 3, 1, 2, 0]),(0xffffffff000000000000000000000000,7,[4, 2, 1, 3, 0])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,b14_S1,b14_S2,b14_S3,b14_S4,b14_S5,b14_S6,b14_S7,b14_S8,b14_S9,b14_S10,b14_S11,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(11,[]),(9,[]),(3,[]),(0,[(0,4,5)]),(1,[(0,4,5)]),(2,[(0,4,5)]),(7,[]),(8,[]),(9,[(0,2,4)]),(10,[(0,2,4)]),(0,[(1,4,5)]),(1,[(1,4,5)]),(2,[(1,4,5)]),(5,[]),(9,[(1,2,4)]),(10,[(1,2,4)]),(0,[(3,4,5)]),(1,[(3,4,5)]),(2,[(2,4,5)]),(11,[(3,2,4)]),(9,[(3,2,4)]),(0,[(2,4,5)]),(1,[(2,4,5)]),(2,[(3,4,5)]),(9,[(2,2,4)]),(10,[(2,2,4)]),(0,[(3,2,5)]),(1,[(3,0,5)]),(11,[(3,0,4)]),(0,[(0,0,5)]),(1,[(0,2,5)]),(2,[(0,1,4)]),(0,[(2,0,5)]),(1,[(2,2,5)]),(2,[(2,1,4)]),(0,[(1,2,4)]),(1,[(1,0,4)]),(11,[(1,0,2)]),(0,[(0,0,4)]),(1,[(0,2,4)]),(2,[(0,1,5)]),(0,[(2,0,4)]),(1,[(2,2,4)]),(2,[(2,1,5)]),(0,[(0,4,5),(2,5,6)]),(6,[]),(1,[(0,4,5),(2,5,6)]),(0,[(0,4,5),(2,4,6)]),(1,[(0,4,5),(2,3,6)]),(2,[(0,4,5),(2,0,6)]),(9,[(0,2,4),(2,3,5)]),(10,[(0,2,4),(2,3,5)]),(0,[(0,4,5),(2,3,6)]),(2,[(0,4,5),(2,3,6)]),(9,[(0,2,4),(2,0,5)]),(10,[(0,2,4),(2,1,5)]),(0,[(0,4,5),(1,2,6)]),(1,[(0,4,5),(1,0,6)]),(0,[(0,4,5),(1,0,6)]),(1,[(0,4,5),(1,2,6)]),(2,[(0,4,5),(1,1,6)]),(11,[(0,2,4)]),(0,[(0,4,5),(2,0,6)]),(1,[(0,4,5),(2,2,6)]),(2,[(0,4,5),(2,1,6)]),(9,[(0,2,4),(2,1,5)]),(0,[(0,4,5),(1,1,6)]),(1,[(0,4,5),(1,1,6)]),(2,[(0,4,5),(1,2,6)]),(0,[(0,4,5),(2,1,6)]),(1,[(0,4,5),(2,1,6)]),(2,[(0,4,5),(2,2,6)]),(0,[(0,4,5),(1,4,5)]),(4,[]),(2,[(0,4,5),(1,4,5)]),(0,[(0,4,5),(3,2,5)]),(1,[(0,4,5),(3,0,5)]),(9,[(0,1,4)]),(2,[(0,4,5),(0,1,4)]),(0,[(0,4,5),(1,2,4)]),(0,[(1,4,5),(3,4,5)]),(0,[(1,4,5),(3,2,5)]),(0,[(1,4,5),(1,2,4)]),(1,[(1,4,5),(1,0,4)]),(9,[(2,1,2)]),(1,[(1,4,5),(0,3,6)]),(2,[(1,4,5),(0,0,6)]),(9,[(1,2,4),(0,3,5)]),(10,[(1,2,4),(0,3,5)]),(0,[(1,4,5),(0,3,6)]),(2,[(1,4,5),(0,3,6)]),(9,[(1,2,4),(0,0,5)]),(10,[(1,2,4),(0,1,5)]),(0,[(1,4,5),(3,2,6)]),(1,[(1,4,5),(3,0,6)]),(0,[(1,4,5),(0,0,6)]),(1,[(1,4,5),(0,2,6)]),(2,[(1,4,5),(0,1,6)]),(11,[(1,2,4)]),(9,[(1,2,4),(0,1,5)]),(0,[(1,4,5),(3,0,6)]),(1,[(1,4,5),(3,2,6)]),(2,[(1,4,5),(3,1,6)]),(0,[(1,4,5),(0,1,6)]),(1,[(1,4,5),(0,1,6)]),(2,[(1,4,5),(0,2,6)]),(0,[(1,4,5),(3,1,6)]),(1,[(1,4,5),(3,1,6)]),(2,[(1,4,5),(3,2,6)]),(0,[(3,4,5),(2,5,6)]),(0,[(3,4,5),(1,4,6)]),(0,[(3,4,5),(3,2,6)]),(1,[(3,4,5),(3,0,6)]),(11,[(3,2,4),(3,0,5)]),(2,[(2,4,5),(0,1,6)]),(0,[(3,4,5),(2,4,5)]),(2,[(2,4,5),(3,4,5)]),(9,[(3,2,4),(2,2,4)]),(10,[(3,2,4),(2,2,4)]),(1,[(3,4,5),(2,4,5)]),(0,[(3,4,5),(3,2,5)]),(1,[(3,4,5),(3,0,5)]),(0,[(3,4,5),(1,2,4)]),(1,[(3,4,5),(1,0,4)]),(0,[(2,4,5),(1,2,6)]),(0,[(2,4,5),(3,2,5)]),(0,[(2,4,5),(1,2,4)]),(0,[(3,2,5),(1,4,6)]),(1,[(3,0,5),(1,4,6)]),(11,[(3,0,4),(1,2,5)]),(10,[]),(2,[(0,1,4),(1,5,6)]),(0,[(0,0,5),(1,4,6)]),(1,[(0,2,5),(1,4,6)]),(0,[(0,0,5),(2,4,6)]),(0,[(2,0,5),(1,4,6)]),(1,[(2,2,5),(1,4,6)]),(0,[(2,0,5),(2,4,6)]),(0,[(1,2,4),(0,5,6)]),(1,[(1,0,4),(0,5,6)]),(11,[(1,0,2),(0,4,5)]),(0,[(0,0,4),(1,5,6)]),(0,[(0,0,4),(2,5,6)]),(1,[(0,2,4),(2,5,6)]),(0,[(2,0,4),(1,5,6)]),(0,[(2,0,4),(2,5,6)]),(1,[(2,2,4),(2,5,6)]),(2,[(2,1,5),(2,4,6)]),(1,[(0,4,5),(2,3,6),(3,0,5)]),(0,[(0,4,5),(2,3,6),(0,0,7)]),(9,[(0,2,4),(2,0,5),(0,1,6)]),(2,[(0,4,5),(2,3,6),(0,1,7)]),(2,[(0,4,5),(2,3,6),(3,1,7)]),(2,[(0,4,5),(2,3,6),(0,2,7)]),(2,[(0,4,5),(2,3,6),(3,2,7)]),(0,[(0,4,5),(1,4,5),(3,6,7)]),(2,[(0,4,5),(1,4,5),(3,6,7)]),(9,[(0,2,4),(1,2,4)]),(0,[(0,4,5),(1,4,5),(0,3,7)]),(1,[(0,4,5),(3,0,5),(1,4,7)]),(0,[(0,4,5),(1,2,4),(3,6,7)]),(0,[(1,4,5),(3,2,5),(2,6,7)]),(1,[(1,4,5),(1,0,4),(0,5,7)]),(1,[(1,4,5),(1,0,4),(0,3,6)]),(0,[(1,4,5),(1,2,4),(0,3,6)]),(2,[(1,4,5),(0,3,6),(0,1,7)]),(0,[(1,4,5),(0,3,6),(0,0,7)]),(9,[(1,2,4),(0,0,5),(0,1,6)]),(2,[(1,4,5),(0,3,6),(3,1,7)]),(2,[(1,4,5),(0,3,6),(0,2,7)]),(2,[(1,4,5),(0,3,6),(3,2,7)]),(1,[(3,4,5),(3,0,6),(2,5,7)]),(2,[(2,4,5),(2,4,6)]),(10,[(3,2,4)]),(0,[(3,4,5),(3,2,6),(2,5,7)]),(2,[(2,4,5),(1,5,6)]),(1,[(3,4,5),(3,0,6),(1,4,7)]),(1,[(3,4,5),(3,0,6),(2,4,5)]),(0,[(3,4,5),(2,4,5),(1,6,7)]),(1,[(3,4,5),(2,4,5),(1,6,7)]),(2,[(2,4,5),(3,4,5),(1,6,7)]),(8,[(0,0,2)]),(2,[(0,1,4),(1,5,6),(0,3,7)]),(11,[(1,2,4),(0,3,5)]),(8,[(2,0,4)]),(11,[(0,2,4),(2,3,5)]),(2,[(2,1,5),(2,4,6),(2,3,7)]),(2,[(0,4,5),(2,3,6),(0,1,7),(0,2,7)]),(9,[(0,2,4),(1,2,4),(3,5,6)]),(2,[(1,4,5),(0,3,6),(0,1,7),(0,2,7)]),(1,[(3,4,5),(3,0,6),(2,4,5),(1,7,8)]),(9,[(3,2,4),(2,2,4),(1,5,6)]),(1,[(3,4,5),(3,0,6),(2,4,5),(1,6,8)]),(8,[(0,0,2),(0,1,5)]),(8,[(2,0,4),(0,1,5)])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[(3,2),(21,20),(3,1),(46,44),(21,17),(46,42),(46,38),(57,49),(21,5),(35,34),(46,14),(57,25),(78,14),(105,41),(19,17),(78,74),(78,70),(53,37),(85,69),(105,73),(46,45),(62,60),(78,76),(19,18),(67,66),(57,41),(35,33),(53,49),(105,104),(7,6),(11,10),(94,30),(11,9),(67,65),(78,77),(53,52),(29,28),(7,5),(23,22),(27,26),(51,50),(27,25),(51,49),(94,92),(39,37),(43,41),(99,97),(39,38),(43,42),(109,101),(109,77),(109,45),(29,25),(93,77),(105,97),(57,56),(85,84),(109,108),(62,58),(83,81),(75,74),(75,73)],[],[[]])
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b14_D10 : List StD := [
([w0,w1,w2,w3,w67,w147,w164],[[440,441,442,443,514],[0,440,444,445],[1,440,446,447],[2,441,448,514],[440,449,450,451,3,514],[440,3,452,453,4],[0,442,444,445],[1,442,446,447],[2,448,454,514],[442,443,450,451,3,514],[442,3,452,453,4],[0,1,444],[0,2,444],[0,444,445],[0,444,455],[1,2,448],[1,446,456],[1,446,456],[2,448,457],[2,448,458],[450,3,452,453,459]])]
noncomputable def b14_D9 : List StD := [
([w4,w0,w1,w2,w3,w67,w147,w164],[[440,5,514],[442,5,514],[6,444,514],[7,446,514],[8,448,4,514],[450,3,5,9,10,514],[452,4,3,5,11,12,514],[5,441,443,460,514],[6,444,445],[7,441,446,447],[8,441,448,514],[441,5,450,9,451,514],[441,5,452,12,453,11],[6,444,445],[7,446,447],[8,448,461,514],[443,5,450,9,462],[443,462,5,452,11,12],[6,7,444],[6,8,444],[6,444,445],[6,444,455],[7,8,448],[7,446,456],[7,446,456],[8,448,457],[8,448,458],[450,459,9,452,11,12]]),
([w0,w1,w5,w2,w3,w67,w147,w164],[[5,440,442,460,514],[441,5,514],[13,440,444,445],[14,440,446,447],[15,448,463,514],[440,449,5,450,16],[440,5,452,464,17,18],[443,5,514],[13,442,444,445],[14,442,446,447],[15,454,448,514],[442,5,450,16,451,514],[442,5,452,18,453,17],[13,444,514],[14,446,514],[15,448,4,514],[450,16,3,10,514],[452,17,18,4,3,514],[13,14,444],[13,15,444],[13,444,445],[13,444,455],[14,15,448],[14,446,456],[14,446,456],[15,448,457],[15,448,458],[450,459,16,452,17,18]]),
([w6,w0,w1,w2,w3,w67,w147,w164],[[441,5,514],[442,5,514],[19,444,445],[20,446,447],[21,448,4,514],[450,451,5,10,3,22,514],[452,453,22,4,5,23],[5,440,443,514],[19,440,444,445],[20,440,446,447],[21,463,448,514],[440,449,5,450,22,514],[440,464,5,452,23,22],[19,444,445],[20,446,447],[21,448,461,514],[443,462,5,450,22,514],[443,462,5,452,23,22],[19,20,444],[19,21,444],[19,444,445],[19,444,455],[20,21,448],[20,446,456],[20,446,456],[21,448,457],[21,448,458],[450,459,22,452,453]]),
([w7,w0,w1,w2,w3,w67,w147,w164],[[440,5,514],[443,5,514],[24,444,445],[25,446,447],[26,448,4,514],[450,451,16,10,3],[452,453,5,4,3,27,28],[5,442,441,514],[24,444,445],[25,441,446,447],[26,441,448,514],[441,5,450,9,451,16],[441,5,452,28,453,27],[24,442,444,445],[25,442,446,447],[26,454,448,514],[442,5,450,16,451,9],[442,5,452,28,453,27],[24,25,444],[24,26,444],[24,444,445],[24,444,455],[25,26,448],[25,446,456],[25,446,456],[26,448,457],[26,448,458],[450,459,16,452,27,28]]),
([w69,w0,w1,w2,w3,w147,w164],[[2],[4,442,448,514],[4,448,465],[4,448,465],[4,448,457],[4,448,458],[442,443,463,441,514],[29,463,444,445],[30,463,446,447],[463,450,451,10,31],[4,452,453],[29,442,444,445],[30,442,446,447],[442,443,450,451,10,31],[4,462,452,453],[29,30,444],[29,444,445],[29,4,455],[30,446,456],[30,4,456],[4,452,453]]),
([w165,w0,w1,w2,w3,w67,w147,w164],[[3],[10,466,514],[10,0,467,32],[10,447,1,33],[10,448,457],[10,451],[10,3,453],[440,441,16,443,514],[32,440,444,445],[33,440,446,447],[10,440,448,34],[3,10],[3,440,452,453],[32,442,444,445],[33,442,446,447],[34,10],[10,3],[3,442,452,453],[32,33,444],[32,34,444],[32,10,445],[32,3,444],[33,34,448],[33,10,446],[33,3,446],[34,3,448],[34,10],[10,450,453,3]]),
([w166,w0,w1,w2,w3,w67,w147,w164],[[3],[10,443,514],[10,445,0,35],[10,446,1,36],[10,448,2,4],[10,450],[10,3,4],[440,441,5,442,443],[35,440,444,445],[36,440,446,447],[10,440,448,37],[3,10],[3,440,452,453],[35,442,444,445],[36,442,446,447],[37,10],[10,3],[3,442,452,453],[35,36,444],[35,37,444],[35,10,445],[35,3,444],[36,37,448],[36,10,446],[36,3,446],[37,3,448],[37,10],[10,451,459]]),
([w0,w1,w2,w3,w167,w147,w164],[[440,441,454,461,514],[38,440,444,445],[39,440,446,447],[4,448,468,514],[440,449,450,451,10,40],[4,464,452,453],[38,454,444,445],[39,454,446,447],[2],[454,461,450,451,10,40],[4,452,453],[38,39,444],[38,4,465],[38,444,445],[38,4,455],[39,4,448],[39,446,456],[39,4,456],[4,448,457],[4,448,458],[4,452,453]]),
([w0,w168,w1,w2,w3,w67,w147,w164],[[10,449,514],[440,441,5,442,462],[41,440,444,445],[42,440,446,447],[10,440,448,43],[10,3],[3,440,452,453],[3],[41,10,445],[42,10,446],[43,448,10,4],[10,450],[10,3,4],[41,442,444,445],[42,442,446,447],[43,10],[3,10],[3,442,452,453],[41,42,444],[41,43,444],[41,10,445],[41,3,444],[42,43,448],[42,10,446],[42,3,446],[43,3,448],[43,10],[10,451,459]]),
([w169,w0,w1,w2,w3,w67,w147,w164],[[10,468,514],[3],[10,467,0,44],[10,447,1,45],[10,448,457],[10,451],[10,3,453],[440,441,442,462,9,514],[44,440,444,445],[45,440,446,447],[10,440,448,46],[10,3],[3,440,452,453],[44,442,444,445],[45,442,446,447],[46,10],[3,10],[3,442,452,453],[44,45,444],[44,46,444],[44,10,445],[44,3,444],[45,46,448],[45,10,446],[45,3,446],[46,3,448],[46,10],[10,450,453,3]])]
noncomputable def b14_D8 : List StD := [
([w6,w4,w1,w2,w3,w67,w147,w164],[[6,5],[5,460],[5,441,468],[5,441,468],[5,441,468],[5,9,441],[5,441,468],[5,514],[5,440,469],[5,440,470],[5,440,463],[5,440,449],[5,440,464],[5,443,445,47],[5,443,446,48],[5,443,461],[5,443,462],[5,443,462],[47,48,444],[47,444,445],[47,9,444],[47,444,455],[48,448,446,447],[48,9,456],[48,446,456],[9,448,450,451],[448,458,452,471],[9,450,459]]),
([w6,w0,w1,w2,w3,w67,w147,w164],[[47],[16],[47,5,445],[5,446,1,49],[5,2,10],[5,450,16,10],[5,452,4,3],[5,440,443,514],[47,5,440],[49,5,440],[5,440,463],[5,440,449],[5,440,464],[47,5,445],[49,5,446],[5,443,461],[5,443,462],[5,443,462],[47,49,444],[47,444,445],[47,444,445],[47,444,455],[49,448,446,447],[49,446,456],[49,446,456],[448,457,450,451],[448,458,452,471],[450,459,452,453]]),
([w7,w4,w0,w2,w3,w67,w147,w164],[[6,5],[5,460],[5,443,445,50],[5,443,446,48],[5,443,461],[5,443,462],[5,443,462],[5,514],[50,5,442],[5,442,472],[5,442,454],[5,16,442],[5,442,473],[50,5,445],[5,48,441],[5,441,468],[5,9,441],[5,441,468],[50,48,444],[50,444,445],[50,16,444],[50,444,455],[48,448,446,447],[16,48,456],[48,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w7,w0,w1,w2,w3,w67,w147,w164],[[5,440],[50],[50,5,445],[5,446,48],[5,2,10],[5,450,16],[5,452,4,3],[5,442,441,514],[50,5,445],[5,48,441],[5,441,468],[5,9,441],[5,441,468],[50,5,442],[5,442,472],[5,442,454],[5,16,442],[5,442,473],[50,48,444],[50,444,445],[50,16,444],[50,444,455],[48,448,446,447],[16,48,456],[48,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w170,w4,w0,w1,w3,w67,w147,w164],[[6],[6,445,468],[6,5],[48,444,446,447],[444,445,448,465],[9,444,450,451],[444,455,452,453],[5,440],[5,442],[5,48,51,514],[5,52,514],[5,9,514],[5,53,54,514],[5,441,443,460],[51,5,441],[52,5,441],[5,9,441],[5,441,468],[51,5,446],[52,5,461],[5,443,462],[5,443,462],[51,52,448],[51,9,456],[51,446,456],[52,9,448],[52,448,458],[9,450,459]]),
([w170,w0,w1,w3,w67,w147,w164],[[6,440,445,514],[6,442,5],[51,444,446,447],[52,444,448,465],[444,445,450,451,9,514],[444,455,452,453,53,54],[440,441,5,442,443],[51,440,446,447],[52,463,448,514],[440,449,5,450,9,514],[440,464,5,452,53,54],[51,442,446,447],[52,454,448,514],[442,466,5,450,9],[442,473,5,452,53,54],[51,52,448],[51,446,456],[51,446,456],[52,448,457],[52,448,458],[450,459,9,452,53,54]]),
([w171,w4,w0,w1,w2,w67,w147,w164],[[7],[7,441,446],[7,5],[48,444,446,447],[48,448,446,447],[48,9,456],[48,446,456],[5,440],[5,442],[5,55,514],[5,56,514],[5,9,514],[5,57,58,514],[5,441,443,460],[55,5,445],[56,5,441],[5,9,441],[5,441,468],[55,5,445],[56,5,461],[5,443,462],[5,443,462],[55,56,444],[55,9,444],[55,444,455],[56,9,448],[56,448,458],[9,450,459]]),
([w171,w0,w1,w2,w67,w147,w164],[[7,440,446,514],[7,442,5],[55,444,445],[56,448,465],[446,456,48,9,514],[446,456,48,57,58,514],[440,441,5,442,443],[55,440,444,445],[56,463,448,514],[440,449,5,450,9,514],[440,464,5,452,57,58],[55,442,444,445],[56,454,448,514],[442,466,5,450,9],[442,473,5,452,57,58],[55,56,444],[55,444,445],[55,444,455],[56,448,457],[56,448,458],[450,459,9,452,57,58]]),
([w4,w0,w1,w2,w3,w172,w147,w164],[[5,463],[5,454],[5,59,514],[5,48,60,514],[8],[5,9,10,514],[5,11,12],[5,441,443,460],[59,5,445],[60,5,441],[8,11],[5,9,441],[5,11,452],[59,5,445],[60,5,446],[8,5],[5,443,462],[5,11,462],[59,60,444],[59,11,445],[59,9,444],[59,11,455],[60,11,448],[60,9,456],[60,11,456],[9,11,448],[11,448,458],[9,11,452]]),
([w4,w0,w1,w2,w3,w67,w173,w164],[[5,449],[16],[5,61,514],[5,48,62,514],[5,63,514],[9,10],[5,3,64,514],[5,441,443,460],[61,5,445],[62,5,441],[63,5,441],[5,9,441],[5,64,441],[61,5,445],[62,5,446],[63,5,461],[5,64,450],[5,64,443],[61,62,444],[61,63,444],[61,9,444],[61,64,444],[62,63,448],[62,9,456],[62,64,446],[63,9,448],[63,64,448],[9,450,459]]),
([w174,w4,w0,w1,w2,w3,w67,w164],[[64],[5,9,441],[5,443,462],[9,444,450,451],[48,9,456],[9,448,450,451],[9,450,459],[5,440],[5,442],[5,65,514],[5,48,66,514],[5,10,67],[5,64,68,514],[5,441,443,460],[65,5,445],[66,5,441],[67,5,441],[5,441,468],[65,5,445],[66,5,446],[67,5,461],[5,443,462],[65,66,444],[65,67,444],[65,444,455],[66,67,448],[66,446,456],[67,448,458]]),
([w174,w0,w1,w2,w3,w67,w164],[[10,450,451],[10,443,450,451],[65,10,445],[66,10,446],[67,448,457],[10,450,459],[440,441,5,442,443],[65,440,444,445],[66,440,446,447],[67,10],[440,464,5,452,68,64],[65,442,444,445],[66,442,446,447],[67,10],[442,473,5,452,68,64],[65,66,444],[65,67,444],[65,444,455],[66,67,448],[66,446,456],[67,10]]),
([w4,w0,w1,w2,w3,w67,w147,w175],[[5,464],[5,473],[5,69,514],[5,48,70,514],[5,12,71],[5,64,514],[11],[5,441,443,460],[69,5,445],[70,5,441],[71,12],[5,9,441],[5,12,441],[69,5,445],[70,5,446],[71,12],[5,64,450],[5,12,443],[69,70,444],[69,71,444],[69,9,444],[69,12,444],[70,71,448],[70,9,456],[70,12,446],[71,12],[71,64,448],[9,12,450]]),
([w176,w4,w0,w1,w2,w3,w67,w147],[[12],[5,11,452],[5,11,462],[11,455,452,453],[48,11,456],[11,448,458],[9,11,452],[5,440],[5,442],[5,72,514],[5,48,73,514],[5,11,74],[5,9,514],[5,441,443,460],[72,5,445],[73,5,441],[74,11],[5,9,441],[72,5,445],[73,5,446],[74,11],[5,443,462],[72,73,444],[72,74,444],[72,9,444],[73,74,448],[73,9,456],[74,11]]),
([w4,w0,w5,w2,w3,w67,w147,w164],[[5,440],[5,514],[5,442,13],[5,442,472],[5,442,454],[5,16,442],[5,442,473],[48],[5,445,460,75],[5,446,460,76],[5,460,77,514],[5,450,16],[5,452,460,474],[75,5,514],[5,443,76,514],[77,5,461],[5,443,462],[5,443,462],[75,76,444],[75,77,444],[75,16,444],[75,444,455],[77,76,448],[76,16,456],[76,446,456],[77,16,448],[77,448,458],[16,450,459]]),
([w4,w1,w5,w2,w3,w67,w147,w164],[[76],[5,514],[75,5,440],[5,440,470],[77,5,463],[5,440,449],[5,440,464],[5,443],[75,5,445],[5,446,48],[77,5,514],[5,450,9],[5,452,460,474],[75,5,468],[5,48,441],[77,5,441],[5,9,441],[5,441,468],[75,48,444],[75,77,444],[75,9,444],[75,444,455],[77,48,448],[48,9,456],[48,446,456],[77,9,448],[77,448,458],[9,450,459]]),
([w69,w4,w0,w1,w2,w3,w147,w164],[[8,11],[8],[5,11,514],[11,448,465],[11,448,465],[11,448,457],[11,448,458],[5,463],[76],[5,29,78,514],[5,30,79,514],[5,10,31],[5,11,12],[5,441,443,514],[78,5,445],[79,5,441],[5,441,475],[5,11,452],[78,5,445],[79,5,446],[5,443,462],[5,11,462],[78,79,444],[78,444,445],[78,11,455],[79,446,456],[79,11,456],[11,12]]),
([w4,w165,w0,w1,w2,w3,w67,w147,w164],[[64,10],[440],[442],[444,32,514],[446,33,514],[448,34,10],[450,16,10],[452,3,80],[475],[443,16],[444,467],[446,447],[448,457],[451],[452,453],[16,443],[441,444,445],[441,476],[441,448,81],[5,450],[441,64],[444,445],[443,446,447],[448,443,461],[443,462],[443,462],[444,445],[444,445],[444,445],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,452,453]]),
([w4,w0,w1,w2,w3,w167,w147,w164],[[5,440],[5,454],[5,38,82,514],[5,39,48,514],[5,11,514],[5,9,10,40],[5,11,12],[5,441,461,514],[82,5,445],[5,48,441],[5,11,468],[5,9,441],[5,11,452],[82,5,445],[5,446,48],[8],[5,450,9],[5,11,452],[82,48,444],[82,11,465],[82,9,444],[82,11,455],[48,11,448],[48,9,456],[48,11,456],[9,11,448],[11,448,458],[9,11,452]]),
([w6,w0,w5,w2,w3,w67,w147,w164],[[5,460],[19,13],[5,442,13],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[5,514],[5,440,469],[5,440,470],[5,440,463],[5,440,449],[5,440,464],[5,443,83,514],[5,443,76,514],[5,443,461],[5,443,462],[5,443,462],[83,76,444],[83,444,445],[83,16,444],[83,444,455],[76,448,446,447],[76,16,456],[76,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w7,w1,w5,w2,w3,w67,w147,w164],[[5,460],[24,13],[5,440,469],[5,440,470],[5,440,463],[5,440,449],[5,440,464],[5,514],[5,442,477],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[5,441,468],[5,48,441],[5,441,468],[5,9,441],[5,441,468],[76,444,446,447],[444,445,448,465],[16,444,450,451],[444,455,452,453],[76,448,446,447],[76,16,456],[76,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w69,w0,w1,w5,w2,w3,w147,w164],[[15],[5,17,442],[5,17,514],[17,448,465],[76,17,448],[16,17,448],[17,448,458],[5,442,463,514],[5,441],[5,463,478],[5,463,479],[5,463,480],[5,17,452],[5,443],[5,442,477],[5,76,442],[5,16,442],[5,17,473],[5,29,84,514],[5,30,76,514],[5,16,10,31],[5,17,18],[84,76,444],[84,16,444],[84,17,455],[76,16,456],[76,17,456],[16,17,452]]),
([w0,w1,w5,w2,w3,w167,w147,w164],[[5,440,454,514],[48],[5,440,469],[5,440,470],[5,17,514],[5,440,449],[5,17,464],[5,461],[5,454,445,85],[5,454,481],[15],[5,454,482],[5,17,452],[85,5,514],[5,39,86,514],[15,17],[5,10,40],[5,17,18],[85,86,444],[85,17,465],[85,444,445],[85,17,455],[86,17,448],[86,446,456],[86,17,456],[17,448,457],[17,448,458],[17,18]]),
([w169,w0,w1,w5,w2,w3,w67,w147,w164],[[440,9],[466],[5,9,10],[444,467],[446,447],[448,457],[451],[452,453],[9,440],[441],[440,469],[440,470],[440,463],[440,449],[440,464],[462],[442,477],[442,472],[442,454],[5,450],[442,473],[444,44,514],[446,45,514],[448,46,10],[450,9,10],[452,3,87],[444,445],[444,445],[444,445],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,452,453]]),
([w0,w1,w177,w5,w3,w67,w147,w164],[[5,440,442,460],[13,5],[5,468],[5,440,470],[5,440,463],[5,440,449],[5,440,464],[13,442,445],[5,514],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[13],[76,444,446,447],[444,445,448,465],[16,444,450,451],[444,455,452,453],[5,76,88,514],[5,89,514],[5,16,514],[5,90,91,514],[88,89,448],[88,16,456],[88,446,456],[89,16,448],[89,448,458],[16,450,459]]),
([w0,w1,w177,w3,w67,w147,w164],[[440,468,5,442,514],[13,440,5],[88,440,446,447],[89,463,448,514],[440,449,5,450,16],[440,464,5,452,90,91],[13,442,445,514],[88,442,446,447],[89,454,448,514],[442,466,5,450,16,514],[442,473,5,452,90,91],[88,444,446,447],[89,444,448,465],[444,445,450,451,16,514],[444,455,452,453,90,91],[88,89,448],[88,446,456],[88,446,456],[89,448,457],[89,448,458],[450,459,16,452,90,91]]),
([w0,w1,w178,w5,w2,w67,w147,w164],[[5,440,442,460],[14,5],[5,441],[5,440,469],[5,440,463],[5,440,449],[5,440,464],[14,442,446],[5,514],[5,442,477],[5,442,454],[5,16,442],[5,442,473],[14],[76,444,446,447],[76,448,446,447],[76,16,456],[76,446,456],[5,92,514],[5,93,514],[5,16,514],[5,94,95,514],[92,93,444],[92,16,444],[92,444,455],[93,16,448],[93,448,458],[16,450,459]]),
([w0,w1,w178,w2,w67,w147,w164],[[440,441,5,442,514],[14,440,5],[92,440,444,445],[93,463,448,514],[440,449,5,450,16],[440,464,5,452,94,95],[14,442,446,514],[92,442,444,445],[93,454,448,514],[442,466,5,450,16,514],[442,473,5,452,94,95],[92,444,445],[93,448,465],[446,456,76,16,514],[446,456,76,94,95,514],[92,93,444],[92,444,445],[92,444,455],[93,448,457],[93,448,458],[450,459,16,452,94,95]]),
([w179,w0,w1,w5,w2,w3,w147,w164],[[15,5],[15,17],[15],[17,448,465],[76,17,448],[16,17,448],[17,448,458],[5,440,442,460],[5,441],[5,440,469],[5,440,470],[5,440,449],[5,17,464],[5,461],[5,442,477],[5,76,442],[5,16,442],[5,17,473],[5,96,514],[5,76,97,514],[5,16,10,514],[5,17,18],[96,97,444],[96,16,444],[96,17,455],[97,16,456],[97,17,456],[16,17,452]]),
([w0,w1,w180,w5,w2,w3,w67,w164],[[5,440,442,460],[5,440,449],[5,441],[5,440,469],[5,440,470],[5,440,463],[5,440,464],[5,16,442],[5,462],[5,442,477],[5,76,442],[5,442,454],[5,442,473],[16,3],[16,444,450,451],[76,16,456],[16,448,450,451],[16,450,459],[5,98,514],[5,76,99,514],[5,10,100],[5,101,102,514],[98,99,444],[98,100,444],[98,444,455],[99,100,448],[99,446,456],[100,448,458]]),
([w0,w1,w180,w2,w3,w67,w164],[[440,441,5,442,462],[10,449,450,451],[98,440,444,445],[99,440,446,447],[100,10],[440,464,5,452,102,101],[10,466,450,451],[98,442,444,445],[99,442,446,447],[100,10],[442,473,5,452,102,101],[98,10,445],[99,10,446],[100,448,457],[10,450,459],[98,99,444],[98,100,444],[98,444,455],[99,100,448],[99,446,456],[100,10]]),
([w181,w0,w1,w5,w2,w3,w67,w164],[[5,101,440],[5,16,442],[16,10],[16,444,450,451],[76,16,456],[16,448,450,451],[16,450,459],[5,440,442,460],[9],[5,440,469],[5,440,470],[5,440,463],[5,101,440],[5,443],[5,442,477],[5,76,442],[5,442,454],[5,101,442],[5,103,514],[5,76,104,514],[5,105,514],[5,101,514],[103,104,444],[103,105,444],[103,101,444],[104,105,448],[104,101,446],[105,101,448]]),
([w0,w1,w182,w5,w2,w3,w67,w147],[[5,440,442,460],[5,17,464],[5,441],[5,440,469],[5,440,470],[5,17,440],[5,440,449],[5,17,473],[5,443],[5,442,477],[5,76,442],[5,17,442],[5,16,442],[18],[17,455,452,453],[76,17,456],[17,448,458],[16,17,452],[5,106,514],[5,76,107,514],[5,17,108],[5,16,514],[106,107,444],[106,108,444],[106,16,444],[107,108,448],[107,16,456],[108,17]]),
([w183,w0,w1,w5,w2,w3,w67,w147],[[5,18,440],[5,18,442],[17],[18,444,452,453],[76,18,446],[18,448,458],[16,18,450],[5,440,442,460],[5,468],[5,440,469],[5,440,470],[5,18,440],[5,101,440],[5,462],[5,442,477],[5,76,442],[5,18,442],[5,16,442],[5,109,514],[5,76,110,514],[5,18,111],[5,101,514],[109,110,444],[109,111,444],[109,16,444],[110,111,448],[110,16,456],[111,18]]),
([w4,w0,w1,w2,w3,w67,w147,w164],[[5,440],[76],[5,0,112,514],[5,1,48,514],[5,2,10],[5,9,10,3],[5,4,3],[5,441,443,460],[112,5,445],[5,48,441],[5,441,468],[5,9,441],[5,441,468],[112,5,445],[5,443,446,48],[5,443,461],[5,443,462],[5,443,462],[112,48,444],[112,444,445],[112,9,444],[112,444,455],[48,448,446,447],[48,9,456],[48,446,456],[9,448,450,451],[448,458,452,471],[9,450,459]]),
([w0,w1,w5,w2,w3,w67,w147,w164],[[5,440,442,460],[48],[5,440,469],[5,440,470],[5,440,463],[5,440,449],[5,440,464],[5,443],[5,442,477],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[5,0,113,514],[5,1,76,514],[5,2,10],[5,16,10,3],[5,4,3],[113,76,444],[113,444,445],[113,16,444],[113,444,455],[76,448,446,447],[76,16,456],[76,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w184,w6,w0,w1,w2,w3,w147,w164],[[21],[5,23,514],[5,23,514],[23,448,465],[23,448,465],[23,448,457],[23,448,458],[5,441],[5,454],[5,445,114],[5,446,115],[5,450,10,116],[5,23,452],[5,440,443,514],[114,5,440],[115,5,440],[5,440,449],[5,23,464],[114,5,445],[115,5,446],[5,443,462],[5,23,462],[114,115,444],[114,444,445],[114,23,455],[115,446,456],[115,23,456],[23,452,453]]),
([w185,w6,w0,w1,w2,w3,w67,w147,w164],[[16],[9],[16],[444,467],[446,447],[448,457],[451],[452,453],[441],[442],[444,445],[446,447],[448,10,117],[5,450],[452,453],[440,443,514],[440,469],[440,470],[440,463],[440,449],[440,464],[444,445],[443,446,447],[448,443,461],[443,462],[443,462],[444,445],[444,445],[444,445],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,452,453]]),
([w6,w7,w0,w2,w3,w67,w147,w164],[[5,514],[48],[5,442,477],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[5,440],[5,443,445,118],[5,443,446,76],[5,443,461],[5,443,462],[5,443,462],[118,5,445],[5,446,76],[5,119,514],[5,450,16],[5,452,120,121],[118,76,444],[118,119,444],[118,16,444],[118,444,455],[119,76,448],[76,16,456],[76,446,456],[119,16,448],[119,448,458],[16,450,459]]),
([w6,w7,w1,w2,w3,w67,w147,w164],[[5,514],[76],[118,5,445],[5,48,441],[119,5,441],[5,9,441],[5,441,468],[5,443],[118,5,440],[5,440,470],[119,5,463],[5,440,449],[5,440,464],[118,5,445],[5,446,48],[119,5,514],[5,450,9],[5,452,120,121],[118,48,444],[118,119,444],[118,9,444],[118,444,455],[119,48,448],[48,9,456],[48,446,456],[119,9,448],[119,448,458],[9,450,459]]),
([w6,w7,w2,w3,w67,w147,w164],[[460,5,514],[118,442,444,445],[442,472,5,446,76,122],[119,454,448,514],[442,466,5,450,16,514],[442,473,5,452,120,121],[118,440,444,445],[122,440,446,447],[119,463,448,514],[440,449,5,450,16],[440,464,5,452,120,121],[118,122,444],[118,119,444],[118,444,445],[118,444,455],[122,119,448],[122,446,456],[122,446,456],[119,448,457],[119,448,458],[450,459,16,452,120,121]]),
([w69,w6,w0,w1,w2,w3,w147,w164],[[21,5],[21],[5,23,514],[23,448,465],[23,448,465],[23,448,457],[23,448,458],[5,441],[76],[5,445,29,123],[5,446,30,124],[5,450,16,10],[5,23,452],[5,463,443,514],[123,5,463],[124,5,463],[5,463,480],[5,23,452],[123,5,445],[124,5,446],[5,443,462],[5,23,462],[123,124,444],[123,444,445],[123,23,455],[124,446,456],[124,23,456],[23,452,453]]),
([w6,w165,w0,w1,w2,w3,w67,w147,w164],[[22,5],[441],[442],[444,445],[446,447],[448,34,10],[450,5],[452,453],[449],[443,16],[444,467],[446,447],[448,457],[451],[452,453],[16,443],[440,469],[440,470],[440,463],[5,450],[440,464],[444,445],[443,446,447],[448,443,461],[443,462],[443,462],[444,445],[444,445],[444,445],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,452,453]]),
([w6,w0,w1,w2,w3,w167,w147,w164],[[48],[5,454],[5,445,38,125],[5,446,39,126],[21,5],[5,450,9,10],[5,23,452],[5,440,461,514],[125,5,440],[126,5,440],[5,23,514],[5,440,449],[5,23,464],[125,5,445],[126,5,446],[21],[5,450,461,483],[5,23,452],[125,126,444],[125,23,465],[125,444,445],[125,23,455],[126,23,448],[126,446,456],[126,23,456],[23,448,457],[23,448,458],[23,452,453]]),
([w6,w169,w0,w1,w2,w3,w67,w147,w164],[[22,5],[441],[442],[444,445],[446,447],[448,46,10],[450,5],[452,453],[440,9],[443],[444,467],[446,447],[448,457],[451],[452,453],[9,440],[440,469],[440,470],[440,463],[440,449],[440,464],[444,445],[446,447],[448,462,483],[5,450],[462,452,453],[444,445],[444,445],[444,445],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,452,453]]),
([w7,w0,w1,w2,w3,w186,w147,w164],[[5,463],[5,461],[5,445,127],[5,446,76],[26],[5,450,16],[5,27,452],[5,442,441,514],[127,5,445],[5,48,441],[26,5],[5,9,441],[5,27,452],[127,5,442],[5,76,442],[26,5],[5,16,442],[5,27,473],[127,76,444],[127,27,465],[127,16,444],[127,27,455],[76,27,448],[76,16,456],[76,27,456],[16,27,448],[27,448,458],[16,27,452]]),
([w69,w7,w0,w1,w2,w3,w147,w164],[[5,27,514],[26],[5,27,442],[27,448,465],[76,27,448],[16,27,448],[27,448,458],[5,463],[5,443],[5,445,29,128],[5,446,76],[5,450,16],[5,27,452],[5,442,441,514],[128,5,445],[5,441,476],[5,441,475],[5,27,452],[128,5,442],[5,76,442],[5,16,442],[5,27,473],[128,76,444],[128,16,444],[128,27,455],[76,16,456],[76,27,456],[16,27,452]]),
([w7,w0,w1,w2,w3,w167,w147,w164],[[5,440],[5,461],[5,445,38,129],[5,446,48],[5,27,514],[5,450,9],[5,27,452],[5,454,441,514],[129,5,445],[5,48,441],[5,27,468],[5,9,441],[5,27,452],[129,5,454],[5,454,481],[26],[5,454,482],[5,27,452],[129,48,444],[129,27,465],[129,9,444],[129,27,455],[48,27,448],[48,9,456],[48,27,456],[9,27,448],[27,448,458],[9,27,452]]),
([w0,w1,w187,w2,w3,w147,w164],[[440,441,5,442,514],[15,441,5],[440,469,5,445,130],[440,470,5,446,131],[440,449,5,450,10,132],[4,464,452,453],[10],[130,442,444,445],[131,442,446,447],[442,466,5,450,10,132],[4,473,452,453],[130,444,445],[131,448,446,447],[448,457,450,451,10,132],[4,452,458,133],[130,131,444],[130,444,445],[130,4,455],[131,446,456],[131,4,456],[4,133]]),
([w0,w1,w188,w2,w3,w67,w147,w164],[[16,440,441],[101,9],[16,440,469],[16,440,470],[16,10,440],[16,440,449],[16,101,440],[10],[444,445,466,484],[466,446,447,485],[10,448,466,134],[16,10],[101,466,452,453],[16,444,0,135],[16,1,136,514],[134,10],[16,450,451,10],[16,101,4],[135,136,444],[135,134,444],[135,16,444],[135,101,444],[136,134,448],[136,16,456],[136,101,446],[134,16,448],[134,10],[16,10]]),
([w189,w0,w1,w2,w3,w67,w147,w164],[[5,440,441],[10],[5,445,0,137],[5,446,48],[5,10,2],[5,10,450],[5,452,4,133],[5,440,441],[137,5,440],[5,48,440],[5,10,440],[5,9,440],[5,440,464],[137,5,466],[5,466,485],[5,10,466],[5,16,450],[5,466,486],[137,48,444],[137,10,445],[137,16,444],[137,444,455],[48,10,448],[16,10],[48,446,456],[16,448,10],[10,448,458],[16,10]]),
([w0,w1,w190,w2,w3,w67,w147,w164],[[5,440,441],[22,9],[5,440,469],[5,440,470],[5,10,440],[5,10,449],[5,22,440],[76],[5,443,445,138],[5,443,446,139],[5,10,443],[5,10,443],[5,22,443],[138,5,445],[139,5,446],[5,10,2],[5,10,450],[5,22,452],[138,139,444],[138,10,445],[138,10,445],[138,22,444],[139,10,448],[139,10,446],[139,22,446],[10,448,457],[10,22,448],[10,450,459]]),
([w191,w0,w1,w2,w3,w67,w147,w164],[[64,440,5],[76],[5,455,0,140],[5,456,48],[5,10,2],[5,10,450],[5,64,452],[5,440,441],[140,5,440],[5,48,440],[5,10,440],[5,9,440],[5,64,440],[140,5,445],[5,443,446,48],[5,10,443],[5,10,443],[5,64,443],[140,48,444],[140,10,445],[140,9,444],[140,64,444],[48,10,448],[48,9,456],[48,64,446],[9,448,10],[10,64,448],[9,10]]),
([w192,w0,w1,w2,w3,w147,w164],[[10],[8,454,5],[444,445,141],[448,465,446,447,142],[448,457,450,451,10,143],[4,133],[454,443,5,468,514],[141,444,445],[142,446,447],[450,451,10,143],[4,133],[141,454,444,445],[142,454,446,447],[454,443,5,450,10,143],[4,133],[141,142,444],[141,444,445],[141,4,455],[142,446,456],[142,4,456],[4,133]]),
([w0,w1,w193,w2,w3,w67,w147,w164],[[5,442,462],[48],[5,449,487],[5,449,488],[5,10,449],[5,10,449],[5,101,449],[101,462,5],[5,442,477],[5,76,442],[5,10,442],[5,16,442],[5,101,442],[5,455,0,144],[5,456,76],[5,10,2],[5,10,450],[5,101,452],[144,76,444],[144,10,445],[144,16,444],[144,101,444],[76,10,448],[76,16,456],[76,101,446],[16,448,10],[10,101,448],[16,10]]),
([w194,w0,w1,w2,w3,w67,w147,w164],[[48],[22,16],[5,445,0,145],[5,446,1,146],[5,10,2],[5,10,450],[5,22,452],[5,442,443],[145,5,449],[146,5,449],[5,10,449],[5,10,449],[5,22,449],[145,5,442],[146,5,442],[5,10,442],[5,10,443],[5,22,442],[145,146,444],[145,10,445],[145,10,445],[145,22,444],[146,10,448],[146,10,446],[146,22,446],[10,448,457],[10,22,448],[10,450,459]]),
([w0,w195,w1,w2,w3,w67,w147,w164],[[10],[5,442,462],[5,445,475,468],[5,446,76],[5,10,468],[5,9,450],[5,475,468],[5,442,462],[5,445,0,147],[5,446,76],[5,10,2],[5,10,450],[5,452,4,133],[147,5,442],[5,76,442],[5,10,442],[5,16,442],[5,442,473],[147,76,444],[147,10,445],[147,16,444],[147,444,455],[76,10,448],[76,16,456],[76,446,456],[16,448,10],[10,448,458],[16,10]]),
([w196,w0,w1,w2,w3,w67,w147,w164],[[10],[64,16],[9,444,0,148],[9,1,149,514],[9,10,448],[9,450,451,10],[9,64,4],[9,442,443],[148,444,445],[149,446,447],[10,448,468,150],[9,10],[64,475,452,453],[148,9,442],[149,9,442],[150,10],[9,442,443],[9,64,442],[148,149,444],[148,150,444],[148,9,444],[148,64,444],[149,150,448],[149,9,456],[149,64,446],[150,9,448],[150,10],[9,10]])]
noncomputable def b14_D7 : List StD := [
([w6,w7,w2,w3,w67,w147,w164],[[5,460],[5,442,477],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[5,440,469],[5,440,470],[5,440,463],[5,440,449],[5,440,464],[76,444,446,447],[444,445,448,465],[16,444,450,451],[444,455,452,453],[76,448,446,447],[76,16,456],[76,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w170,w171,w0,w1,w67,w147,w164],[[55,51],[55,440,445],[55,5],[444,445,448,465],[9,444,450,451],[444,455,452,453],[51,440,446],[51,5],[48,448,446,447],[48,9,456],[48,446,456],[5,440,441],[5,440,463],[5,9,440],[5,440,464],[5,442,454],[5,442,466],[5,442,473],[9,448,450,451],[448,458,452,471],[9,450,459]]),
([w170,w0,w1,w3,w172,w147,w164],[[59,463,445],[59,5],[48,444,446,447],[59,52],[9,444,450,451],[53,54],[5,463,441],[5,48,463],[52,53],[5,9,463],[5,53,452],[5,454,481],[52,5],[5,454,443],[5,53,462],[48,53,448],[48,9,456],[48,53,456],[9,53,448],[53,448,458],[9,53,452]]),
([w170,w0,w1,w3,w67,w173,w164],[[61,449,445],[61,5],[48,444,446,447],[444,445,448,465],[61,444,451],[444,455,452,453],[5,441,449],[5,48,441],[5,441,449],[5,9,441],[5,441,468],[5,466,485],[5,466,482],[5,466,462],[5,466,462],[48,448,446,447],[48,9,456],[48,446,456],[9,448,450,451],[448,458,452,471],[9,450,459]]),
([w170,w174,w0,w1,w3,w67,w164],[[65,9],[65,440,445],[65,5],[48,444,446,447],[444,445,448,465],[444,455,452,453],[5,9,440],[5,442,443],[48,9,456],[9,448,450,451],[9,450,459],[5,440,441],[5,48,440],[5,440,463],[5,440,464],[5,442,472],[5,442,454],[5,442,473],[48,448,446,447],[48,446,456],[448,458,452,471]]),
([w170,w0,w1,w3,w67,w147,w175],[[69,445,464],[69,5],[48,444,446,447],[54,448,465],[9,444,450,451],[69,53],[5,441,464],[5,48,441],[5,54,464],[5,9,441],[5,54,441],[5,443,473],[5,54,443],[5,443,473],[5,54,442],[48,54,448],[48,9,456],[48,54,446],[9,54,448],[54,448,458],[9,54,450]]),
([w170,w176,w0,w1,w3,w67,w147],[[72,54],[72,440,445],[72,5],[48,444,446,447],[53,448,465],[9,444,450,451],[5,53,452],[5,53,473],[48,53,456],[53,448,458],[9,53,452],[5,440,441],[5,48,440],[5,53,440],[5,9,440],[5,442,472],[5,53,442],[5,442,466],[48,53,448],[48,9,456],[9,53,448]]),
([w197,w170,w0,w1,w3,w67,w147,w164],[[444],[441],[514],[446,489],[448,465],[450,490],[452,491],[47],[47,442],[445,446,447],[448,465],[445,455],[445,455],[440,468],[440,470],[440,463],[440,449],[440,464],[442,472],[442,454],[442,466],[442,473],[448,465],[446,456],[446,456],[448,457],[448,458],[450,459]]),
([w198,w170,w0,w1,w3,w67,w147,w164],[[445],[440,475],[442,443],[446,447],[448,457],[450],[452,491],[65,440],[65,442],[444,455],[444,455],[9,444],[444,455],[440,441],[440,470],[440,463],[440,449],[440,464],[442,472],[442,454],[442,466],[442,473],[448,465],[446,456],[446,456],[448,457],[448,458],[451,459]]),
([w170,w199,w0,w1,w3,w67,w147,w164],[[445],[440,441],[442,443],[444,455],[444,455],[9,444],[444,455],[440,449],[442,466],[446,447],[448,465],[451],[452,453],[440,441],[440,470],[440,463],[440,449],[440,464],[442,472],[442,454],[442,466],[442,473],[448,465],[446,456],[446,456],[448,457],[448,458],[450,490]]),
([w69,w170,w0,w1,w3,w147,w164],[[53,448,465],[52],[5,53,442],[53,448,465],[53,448,457],[53,448,458],[78,463,445],[78,5],[444,445,446,447],[444,445,450,451],[53,54],[5,442,443],[5,463,479],[5,463,480],[5,53,452],[5,442,472],[5,442,466],[5,53,473],[446,456,450,151],[151,53,456],[53,54]]),
([w170,w165,w0,w1,w3,w67,w147,w164],[[444,467],[440,441],[442,443],[444,445],[444,445],[444,445],[444,455],[449],[442,466],[446,447],[448,457],[451],[452,453],[440,441],[440,470],[440,463],[5,450],[440,464],[442,472],[442,454],[442,466],[442,473],[448,465],[446,456],[446,456],[448,457],[448,458],[450,452,453]]),
([w170,w0,w1,w3,w167,w147,w164],[[82,440,445],[82,5],[48,444,446,447],[82,465,53],[9,444,450,451],[53,54],[5,440,441],[5,48,440],[5,53,468],[5,9,440],[5,53,464],[5,454,481],[52],[5,454,482],[5,53,452],[48,53,448],[48,9,456],[48,53,456],[9,53,448],[53,448,458],[9,53,452]]),
([w171,w0,w1,w2,w172,w147,w164],[[60,463,446],[60,5],[48,444,446,447],[60,56],[48,9,456],[48,57,456],[5,463,441],[5,463,441],[56,57],[5,9,463],[5,57,452],[5,454,443],[56,5],[5,454,443],[5,57,462],[57,448,465],[9,444,450,451],[57,58],[9,57,448],[57,448,458],[9,57,452]]),
([w171,w0,w1,w2,w67,w173,w164],[[62,441,446],[62,5],[48,444,446,447],[48,448,446,447],[62,456,48],[48,446,456],[5,441,449],[5,441,449],[5,441,449],[5,9,441],[5,441,468],[5,466,484],[5,466,482],[5,466,462],[5,466,462],[444,445,448,465],[9,444,450,451],[444,455,452,453],[9,448,450,451],[448,458,452,471],[9,450,459]]),
([w171,w174,w0,w1,w2,w67,w164],[[66,9],[66,440,446],[66,5],[48,444,446,447],[48,448,446,447],[48,446,456],[5,9,440],[5,442,443],[9,444,450,451],[9,448,450,451],[9,450,459],[5,440,441],[5,440,469],[5,440,463],[5,440,464],[5,442,477],[5,442,454],[5,442,473],[444,445,448,465],[444,455,452,453],[448,458,452,471]]),
([w171,w0,w1,w2,w67,w147,w175],[[70,441,446],[70,5],[48,444,446,447],[48,58,448],[48,9,456],[70,57],[5,441,464],[5,441,464],[5,58,464],[5,9,441],[5,58,441],[5,443,473],[5,58,443],[5,443,473],[5,58,442],[58,448,465],[9,444,450,451],[58,444,452,453],[9,58,448],[58,448,458],[9,58,450]]),
([w171,w176,w0,w1,w2,w67,w147],[[73,58],[73,440,446],[73,5],[48,444,446,447],[48,57,448],[48,9,456],[5,57,452],[5,57,473],[57,455,452,453],[57,448,458],[9,57,452],[5,440,441],[5,440,469],[5,57,440],[5,9,440],[5,442,477],[5,57,442],[5,442,466],[57,448,465],[9,444,450,451],[9,57,448]]),
([w200,w171,w0,w1,w2,w67,w147,w164],[[447],[476],[76],[444,492],[448,465],[450,451],[452,453],[49],[49,442],[444,492],[448,465],[446,456],[446,456],[440,441],[440,469],[440,463],[440,449],[440,464],[442,477],[442,454],[442,466],[442,473],[444,445],[444,445],[444,455],[448,457],[448,458],[450,459]]),
([w201,w171,w0,w1,w2,w67,w147,w164],[[446],[440,468],[442,443],[444,445],[448,465],[450],[452,453],[66,440],[66,442],[444,492],[448,465],[48,9],[456,452,514],[440,441],[440,469],[440,463],[440,449],[440,464],[442,477],[442,454],[442,466],[442,473],[444,445],[444,445],[444,455],[448,457],[448,458],[452,453]]),
([w201,w171,w0,w1,w2,w67,w164],[[9],[440,468,450,451],[48,442,443],[444,445,450,451],[448,465,450,451],[450,459,452,453],[66,440,456],[66,442,48],[48,444,456,152],[48,448,456,10],[48,456,153,514],[48,440,442,443],[152,440,444,445],[440,463,448,154,514],[440,464,452,453],[152,48,442],[154,48,454],[48,442,473],[152,154,444],[152,444,455],[154,448,458]]),
([w202,w171,w0,w1,w2,w67,w164],[[456,48,9],[9,476,450,451],[48,442,462],[9,492,450,451],[9,450,451],[9,450,459],[62,440,446],[62,9],[48,444,446,447],[48,448,446,447],[48,446,489],[48,440,442,443],[440,469,444,445],[440,463,448,155,514],[440,464,452,453],[48,442,477],[155,48,454],[48,442,473],[155,444,448,465],[444,455,452,453],[155,448,458]]),
([w203,w171,w0,w1,w2,w67,w147],[[58],[57,452,453],[48,57,462],[57,455,452,453],[57,448,493],[57,452,453],[73,440,446],[73,442,447],[48,444,446,447],[48,57,448],[48,446,514],[48,440,442,443],[440,469,444,445],[57,440,448,156],[440,449,450,451],[48,442,477],[156,57],[48,442,466],[156,57],[444,445,450,451],[156,57]]),
([w204,w171,w0,w1,w2,w67,w147],[[57],[58,476,452,453],[48,58,443],[58,492,452,453],[58,448,465],[58,450,452,453],[70,440,456],[70,442,489],[48,444,456,494],[48,58,448],[48,456,494],[48,440,442,443],[440,469,444,445],[58,440,448,157],[440,449,450,451],[48,442,477],[157,58],[48,442,466],[157,58],[444,445,450,451],[157,58]]),
([w69,w171,w0,w1,w2,w147,w164],[[57,448,465],[56],[5,57,442],[57,448,465],[57,448,457],[57,448,458],[79,463,446],[79,5],[444,492,446,447],[446,456,450,514],[57,58],[5,442,443],[5,463,441],[5,463,480],[5,57,452],[5,442,477],[5,442,466],[5,57,473],[444,445,450,451],[57,58],[57,58]]),
([w171,w165,w0,w1,w2,w67,w147,w164],[[446,447],[440,476],[442,443],[444,492],[448,465],[446,456],[446,456],[449],[442,466],[444,467],[448,457],[451],[452,453],[440,441],[440,469],[440,463],[5,450],[440,464],[442,477],[442,454],[442,466],[442,473],[444,445],[444,445],[444,455],[448,457],[448,458],[450,452,453]]),
([w171,w0,w1,w2,w167,w147,w164],[[5,48,440],[5,454,461],[48,444,446,447],[48,57,448],[48,9,456],[48,57,456],[5,440,441],[5,440,469],[5,57,468],[5,9,440],[5,57,464],[5,454,461],[56],[5,454,482],[5,57,452],[57,448,465],[9,444,450,451],[57,58],[9,57,448],[57,448,458],[9,57,452]]),
([w0,w1,w2,w3,w172,w173,w164],[[5,441,480],[5,441,480],[5,48,441],[63,441,5],[5,9,441],[5,441,468],[5,443,482],[5,443,482],[63,5],[5,443,462],[5,443,462],[48,444,446,447],[444,445,448,465],[9,444,450,451],[444,455,452,453],[48,448,446,447],[48,9,456],[48,446,456],[63,448,451],[448,458,452,471],[9,450,459]]),
([w176,w0,w1,w2,w3,w67,w173],[[64,441,452],[64,5],[444,455,452,453],[48,446,456],[448,458,452,471],[9,450,459],[5,441,449],[5,441,449],[5,48,441],[5,441,449],[5,9,441],[5,466,484],[5,466,485],[5,466,482],[5,64,442],[48,444,446,447],[444,445,448,465],[9,444,450,451],[48,448,446,447],[48,9,456],[9,448,450,451]]),
([w174,w0,w1,w2,w3,w67,w175],[[64,441,450],[64,5],[9,444,450,451],[48,9,456],[9,448,450,451],[9,64,450],[5,441,464],[5,441,464],[5,48,441],[5,441,464],[5,64,441],[5,443,473],[5,443,473],[5,443,461],[5,64,442],[48,444,446,447],[444,445,448,465],[64,444,452,453],[48,448,446,447],[48,64,446],[64,448,452,471]]),
([w174,w176,w0,w1,w2,w3,w67],[[9,68,452],[5,9,440],[5,442,443],[9,444,450,451],[48,9,456],[9,68,448],[5,68,452],[5,68,473],[68,455,452,453],[48,68,456],[68,448,458],[5,440,441],[5,440,469],[5,48,440],[5,68,440],[5,442,477],[5,442,472],[5,68,442],[48,444,446,447],[68,448,465],[48,68,448]]),
([w64,w0,w2,w3,w67,w147,w164],[[5,440,441],[5,442,477],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[5,445,460,158],[5,446,76],[5,460,159,514],[5,450,16],[5,452,460,474],[158,76,444],[158,159,444],[158,16,444],[158,444,455],[159,76,448],[76,16,456],[76,446,456],[159,16,448],[159,448,458],[16,450,459]]),
([w69,w4,w5,w2,w3,w147,w164],[[77,463,5],[468,5,160],[160,448,465],[76,160,448],[16,160,448],[160,448,458],[5,514],[5,442,477],[5,76,442],[5,16,442],[5,160,473],[5,441,495],[5,441,476],[5,441,443],[5,160,462],[76,444,446,447],[16,444,450,451],[160,455,452,453],[76,16,456],[76,160,456],[16,160,452]]),
([w4,w0,w177,w3,w67,w147,w164],[[5,440],[75,442,5],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[75,5],[5,446,76],[5,495,468],[5,450,16],[5,495,468],[76,444,446,447],[444,443,448,465],[16,444,450,451],[444,462,452,453],[76,448,446,447],[76,16,456],[76,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w4,w0,w178,w2,w67,w147,w164],[[5,440],[5,76,442],[5,442,477],[5,442,454],[5,16,442],[5,442,473],[5,441,460],[5,441,445,161],[5,441,460],[5,441,475],[5,441,474],[161,76,444],[76,448,443,447],[76,16,462],[76,443,462],[161,444,445],[161,16,444],[161,444,455],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w64,w1,w2,w3,w67,w147,w164],[[5,440,441],[158,5,440],[5,48,440],[159,5,463],[5,9,440],[5,440,464],[158,5,445],[5,446,48],[159,5,514],[5,450,9],[5,452,460,474],[158,48,444],[158,159,444],[158,9,444],[158,444,455],[159,48,448],[48,9,456],[48,446,456],[159,9,448],[159,448,458],[9,450,459]]),
([w4,w5,w2,w3,w167,w147,w164],[[5,514],[5,440,469],[5,440,470],[442,5,160],[5,440,449],[5,160,464],[5,441,495],[5,48,441],[77,160],[5,9,441],[5,160,483],[48,444,446,447],[160,448,465],[9,444,450,451],[160,455,452,453],[48,160,448],[48,9,456],[48,160,456],[9,160,448],[160,448,458],[9,160,452]]),
([w4,w0,w187,w2,w3,w147,w164],[[5,440],[454,5,514],[5,442,477],[5,442,472],[5,442,466],[5,11,473],[77,5],[5,441,495],[5,441,476],[5,441,475],[5,11,452],[444,445,448,465],[448,443,446,447],[448,443,450,451],[11,12],[444,492,446,447],[444,445,450,451],[11,12],[446,456,450,162],[162,11,456],[11,12]]),
([w205,w0,w1,w2,w3,w147,w164],[[11,468,2],[11,5],[444,448,465,163,514],[48,448,446,494],[9,448,450,459],[11,12],[5,442,461],[163,5,445],[5,48,441],[5,9,441],[5,11,452],[163,5,442],[5,442,472],[5,442,466],[5,11,473],[163,48,444],[163,9,444],[163,11,455],[48,9,456],[48,11,456],[9,11,452]]),
([w6,w0,w177,w3,w67,w147,w164],[[5,495],[83],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[83,5],[5,440,470],[5,440,463],[5,440,449],[5,440,464],[76,444,446,447],[444,443,448,465],[16,444,450,451],[444,462,452,453],[76,448,446,447],[76,16,456],[76,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w6,w0,w178,w2,w67,w147,w164],[[5,441],[5,76,442],[5,442,477],[5,442,454],[5,16,442],[5,442,473],[5,440,470],[5,440,469],[5,440,463],[5,440,449],[5,440,464],[76,444,443,447],[76,448,443,447],[76,16,462],[76,443,462],[444,445,448,465],[16,444,450,451],[444,455,452,453],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w0,w1,w206,w2,w3,w147,w164],[[5,442,463,468],[17,5],[5,463,478],[5,463,479],[5,463,480],[5,17,452],[17,442,2],[5,442,477],[5,76,442],[5,16,442],[5,17,473],[444,448,465,164,514],[76,448,446,494],[16,448,450,459],[17,18],[164,76,444],[164,16,444],[164,17,455],[76,16,456],[76,17,456],[16,17,452]]),
([w69,w0,w1,w177,w3,w147,w164],[[89],[5,90,442],[84,465,90],[76,90,448],[16,90,448],[90,448,458],[5,442,463,495],[84,5],[5,463,479],[5,463,480],[5,90,452],[84,442,445],[5,76,442],[5,16,442],[5,90,473],[76,444,446,447],[16,444,450,451],[90,91],[76,16,456],[76,90,456],[16,90,452]]),
([w69,w0,w1,w178,w2,w147,w164],[[93],[5,94,442],[76,94,448],[94,448,465],[16,94,448],[94,448,458],[5,442,463,441],[5,463,479],[5,463,441],[5,463,480],[5,94,452],[5,76,442],[5,442,477],[5,16,442],[5,94,473],[76,444,446,447],[76,16,456],[76,94,456],[16,444,450,451],[94,95],[16,94,452]]),
([w192,w1,w5,w2,w3,w147,w164],[[5,440,454,460],[441,5,514],[440,469,444,445],[440,470,446,447],[440,449,450,451],[17,18],[5,443],[5,454,460],[5,454,481],[5,454,482],[5,17,452],[5,468,141],[5,468,165,514],[5,468,10],[5,17,468],[165,444,446,447],[444,445,450,451],[17,18],[165,446,456],[165,17,456],[17,18]]),
([w0,w1,w177,w3,w167,w147,w164],[[5,440,495],[85,5],[5,440,470],[5,90,468],[5,440,449],[5,90,464],[85,454,445],[5,454,481],[89],[5,454,482],[5,90,452],[444,492,446,447],[90,448,465],[444,445,450,451],[90,91],[90,448,465],[446,456,450,166],[166,90,456],[90,448,457],[90,448,458],[90,91]]),
([w0,w1,w178,w2,w167,w147,w164],[[5,440,441],[86,5],[5,440,469],[5,94,514],[5,440,449],[5,94,464],[86,454,446],[5,454,445,167],[93],[5,454,482],[5,94,452],[167,444,492],[94,448,465],[446,456,450,514],[94,95],[167,94,465],[167,444,445],[167,94,455],[94,448,457],[94,448,458],[94,95]]),
([w169,w0,w1,w177,w3,w67,w147,w164],[[440,495],[466],[444,467],[446,447],[448,457],[451],[452,453],[440,495],[440,469],[440,470],[440,463],[440,449],[440,464],[442,477],[442,472],[442,454],[5,450],[442,473],[444,492],[444,445],[444,445],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,452,453]]),
([w169,w0,w1,w178,w2,w67,w147,w164],[[440,475],[466],[446,447],[444,467],[448,457],[451],[452,453],[440,441],[440,470],[440,469],[440,463],[440,449],[440,464],[442,472],[442,477],[442,454],[5,450],[442,473],[444,492],[448,465],[446,456],[446,456],[444,445],[444,445],[444,455],[448,457],[448,458],[450,452,453]]),
([w0,w1,w177,w178,w67,w147,w164],[[5,440,442,460],[92,5],[88,5],[5,440,463],[5,440,449],[5,440,464],[92,442,445],[88,442,446],[5,442,454],[5,16,442],[5,442,473],[92,88],[444,445,448,465],[16,444,450,451],[444,455,452,453],[76,448,446,447],[76,16,456],[76,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w179,w0,w1,w177,w3,w147,w164],[[89,5],[89,90],[96,89],[76,90,448],[16,90,448],[90,448,458],[5,440,495],[96,5],[5,440,470],[5,440,449],[5,90,464],[96,442,445],[5,76,442],[5,16,442],[5,90,473],[76,444,446,447],[16,444,450,451],[90,91],[76,16,456],[76,90,456],[16,90,452]]),
([w0,w1,w177,w180,w3,w67,w164],[[5,440,442,460],[98,5],[5,440,449],[5,440,470],[5,440,463],[5,440,464],[98,442,445],[5,16,442],[5,76,442],[5,442,454],[5,442,473],[98,16],[76,444,446,447],[444,445,448,465],[444,455,452,453],[76,16,456],[16,448,450,451],[16,450,459],[76,448,446,447],[76,446,456],[448,458,452,471]]),
([w181,w0,w1,w177,w3,w67,w164],[[5,440,449],[5,16,442],[103,444,451],[76,16,456],[16,448,450,451],[16,450,459],[5,440,495],[103,5],[5,440,470],[5,440,463],[5,440,464],[103,442,445],[5,76,442],[5,442,454],[5,442,473],[76,444,446,447],[444,445,448,465],[444,455,452,453],[76,448,446,447],[76,446,456],[448,458,452,471]]),
([w0,w1,w177,w182,w3,w67,w147],[[5,440,495],[106,5],[5,90,464],[5,440,470],[5,90,440],[5,440,449],[106,442,445],[5,90,473],[5,76,442],[5,90,442],[5,16,442],[106,91],[76,444,446,447],[90,448,465],[16,444,450,451],[76,90,456],[90,448,458],[16,90,452],[76,90,448],[76,16,456],[16,90,448]]),
([w183,w0,w1,w177,w3,w67,w147],[[5,91,440],[5,91,442],[109,90],[76,91,446],[91,448,458],[16,91,450],[5,440,468],[109,5],[5,440,470],[5,91,440],[5,440,449],[109,442,445],[5,76,442],[5,91,442],[5,16,442],[76,444,446,447],[91,448,465],[16,444,450,451],[76,91,448],[76,16,456],[16,91,448]]),
([w197,w0,w1,w177,w3,w67,w147,w164],[[514],[477],[444],[446,489],[448,465],[450,490],[452,491],[440,495],[440,469],[440,470],[440,463],[440,449],[440,464],[5,445],[442,472],[442,454],[442,466],[442,473],[445,446,447],[448,465],[445,455],[445,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,459]]),
([w0,w1,w207,w177,w3,w67,w147,w164],[[440,495],[440,487],[98,440],[440,470],[440,463],[440,449],[440,464],[442,484],[98,442],[442,472],[442,454],[442,466],[442,473],[445],[446,447],[448,457],[450],[452,491],[444,492],[444,455],[16,444],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[451,459]]),
([w208,w0,w1,w177,w3,w67,w147,w164],[[440,449],[442,466],[445],[446,447],[448,465],[451],[452,453],[440,495],[440,469],[440,470],[440,463],[440,449],[440,464],[442,477],[442,472],[442,454],[442,466],[442,473],[444,492],[444,455],[16,444],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,490]]),
([w179,w0,w1,w178,w2,w147,w164],[[93,5],[93,94],[97,93],[94,448,465],[16,94,448],[94,448,458],[5,440,441],[97,5],[5,440,469],[5,440,449],[5,94,464],[97,442,446],[5,442,477],[5,16,442],[5,94,473],[76,444,446,447],[76,16,456],[76,94,456],[16,444,450,451],[94,95],[16,94,452]]),
([w0,w1,w178,w180,w2,w67,w164],[[5,440,441],[99,5],[5,440,449],[5,440,469],[5,440,463],[5,440,464],[99,442,446],[5,16,442],[5,442,477],[5,442,454],[5,442,473],[99,16],[76,444,446,447],[76,448,446,447],[76,446,456],[16,444,450,451],[16,448,450,451],[16,450,459],[444,445,448,465],[444,455,452,453],[448,458,452,471]]),
([w181,w0,w1,w178,w2,w67,w164],[[5,440,449],[5,16,442],[104,456,76],[16,444,450,451],[16,448,450,451],[16,450,459],[5,440,475],[104,5],[5,440,469],[5,440,463],[5,440,464],[104,442,446],[5,442,477],[5,442,454],[5,442,473],[76,444,446,447],[76,448,446,447],[76,446,456],[444,445,448,465],[444,455,452,453],[448,458,452,471]]),
([w0,w1,w178,w182,w2,w67,w147],[[5,440,441],[107,5],[5,94,464],[5,440,469],[5,94,440],[5,440,449],[107,442,446],[5,94,473],[5,442,477],[5,94,442],[5,16,442],[107,95],[76,444,446,447],[76,94,448],[76,16,456],[94,455,452,453],[94,448,458],[16,94,452],[94,448,465],[16,444,450,451],[16,94,448]]),
([w183,w0,w1,w178,w2,w67,w147],[[5,95,440],[5,95,442],[110,94],[95,444,452,453],[95,448,458],[16,95,450],[5,440,496],[110,5],[5,440,469],[5,95,440],[5,440,449],[110,442,446],[5,442,477],[5,95,442],[5,16,442],[76,444,446,447],[76,95,448],[76,16,456],[95,448,465],[16,444,450,451],[16,95,448]]),
([w200,w0,w1,w178,w2,w67,w147,w164],[[48],[472],[447],[444,492],[448,465],[450,451],[452,453],[440,441],[440,470],[440,469],[440,463],[440,449],[440,464],[5,446],[442,477],[442,454],[442,466],[442,473],[444,492],[448,465],[446,456],[446,456],[444,445],[444,445],[444,455],[448,457],[448,458],[450,459]]),
([w0,w1,w209,w178,w2,w67,w147,w164],[[440,441],[440,488],[99,440],[440,469],[440,463],[440,449],[440,464],[442,485],[99,442],[442,477],[442,454],[442,466],[442,473],[446],[444,445],[448,465],[450],[452,453],[444,492],[448,465],[76,16],[456,452,514],[444,445],[444,445],[444,455],[448,457],[448,458],[452,453]]),
([w0,w1,w209,w178,w2,w67,w164],[[76,440,441],[76,440,488],[99,440,76],[76,440,469],[76,440,463],[76,440,464],[442,485,450,451],[99,442,456],[442,477,444,445],[442,454,448,168,514],[442,473,452,453],[16],[444,445,450,451],[168,448,465],[450,459,452,453],[76,444,456,169],[168,76,448],[76,456,170,514],[169,168,444],[169,444,455],[168,448,458]]),
([w210,w0,w1,w178,w2,w67,w164],[[76,440,470],[16,472,450,451],[456,76,16],[16,492,450,451],[16,450,451],[16,450,459],[76,440,441],[104,16],[76,440,469],[76,440,463],[76,440,464],[104,442,446],[442,477,444,445],[442,454,448,171,514],[442,473,452,453],[76,444,446,447],[171,76,448],[76,446,494],[171,444,448,465],[444,455,452,453],[171,448,458]]),
([w0,w1,w211,w178,w2,w67,w147],[[76,440,441],[76,94,452],[107,440,447],[76,440,469],[76,94,440],[76,440,449],[94,452,453],[107,442,446],[442,477,444,445],[94,442,448,172],[442,466,450,451],[95],[94,455,452,453],[172,448,493],[94,452,453],[76,444,446,447],[172,94],[76,446,514],[172,94],[444,445,450,451],[172,94]]),
([w212,w0,w1,w178,w2,w67,w147],[[76,95,470],[95,472,452,453],[94],[95,492,452,453],[95,448,465],[95,450,452,453],[76,440,441],[110,440,494],[76,440,469],[76,95,440],[76,440,449],[110,442,456],[442,477,444,445],[95,442,448,173],[442,466,450,451],[76,444,456,494],[173,95],[76,456,494],[173,95],[444,445,450,451],[173,95]]),
([w181,w179,w0,w1,w2,w3,w164],[[105,448,451],[5,440,449],[5,16,442],[16,444,450,451],[76,16,456],[16,450,459],[105,5],[105,454,5],[444,445,448,465],[76,448,446,447],[448,458,452,471],[5,440,475],[5,440,469],[5,440,470],[5,440,464],[5,442,477],[5,76,442],[5,442,473],[76,444,446,447],[444,455,452,453],[76,446,456]]),
([w0,w1,w180,w182,w2,w3,w67],[[5,440,441],[5,440,449],[5,102,464],[5,440,469],[5,440,470],[5,102,440],[5,16,442],[5,102,473],[5,442,477],[5,76,442],[5,102,442],[16,102,452],[16,444,450,451],[76,16,456],[16,102,448],[102,455,452,453],[76,102,456],[102,448,458],[76,444,446,447],[102,448,465],[76,102,448]]),
([w183,w0,w1,w180,w2,w3,w67],[[5,101,440],[5,101,442],[16,101,450],[101,444,452,453],[76,101,446],[101,448,452,471],[5,440,496],[101,5],[5,440,469],[5,440,470],[5,440,463],[101,442,450],[5,442,477],[5,76,442],[5,442,454],[16,444,450,451],[76,16,456],[16,448,450,451],[76,444,446,447],[444,445,448,465],[76,448,446,447]]),
([w181,w0,w1,w182,w2,w3,w67],[[5,101,440],[5,16,442],[16,450,459],[16,444,450,451],[76,16,456],[16,448,450,451],[5,440,475],[101,5],[5,440,469],[5,440,470],[5,440,463],[101,442,452],[5,442,477],[5,76,442],[5,442,454],[444,455,452,453],[76,446,456],[448,458,452,471],[76,444,446,447],[444,445,448,465],[76,448,446,447]]),
([w170,w0,w1,w3,w67,w147,w164],[[112],[112,5],[48,444,446,447],[444,445,448,465],[9,444,450,451],[444,455,452,453],[5,440,441],[5,48,440],[5,440,463],[5,9,440],[5,440,464],[5,442,472],[5,442,454],[5,442,466],[5,442,473],[48,448,446,447],[48,9,456],[48,446,456],[9,448,450,451],[448,458,452,471],[9,450,459]]),
([w171,w0,w1,w2,w67,w147,w164],[[5,48,440],[5,442,443],[48,444,446,447],[48,448,446,447],[48,9,456],[48,446,456],[5,440,441],[5,440,469],[5,440,463],[5,9,440],[5,440,464],[5,442,477],[5,442,454],[5,442,466],[5,442,473],[444,445,448,465],[9,444,450,451],[444,455,452,453],[9,448,450,451],[448,458,452,471],[9,450,459]]),
([w0,w1,w177,w3,w67,w147,w164],[[5,440,495],[113,5],[5,440,470],[5,440,463],[5,440,449],[5,440,464],[113],[5,76,442],[5,442,454],[5,16,442],[5,442,473],[76,444,446,447],[444,445,448,465],[16,444,450,451],[444,455,452,453],[76,448,446,447],[76,16,456],[76,446,456],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w0,w1,w178,w2,w67,w147,w164],[[5,440,441],[5,440,470],[5,440,469],[5,440,463],[5,440,449],[5,440,464],[5,76,442],[5,442,477],[5,442,454],[5,16,442],[5,442,473],[76,444,446,447],[76,448,446,447],[76,16,456],[76,446,456],[444,445,448,465],[16,444,450,451],[444,455,452,453],[16,448,450,451],[448,458,452,471],[16,450,459]]),
([w6,w192,w1,w2,w3,w147,w164],[[23,5],[5,454],[5,445,468,497],[5,446,468,174],[5,450,468,10],[5,23,452],[5,440,443,175],[440,469,444,445],[174,440,446,447],[440,449,450,451],[23,464,452,176],[5,443,445,177],[174,5,446],[5,443,462],[5,23,462],[177,174,444],[177,444,445],[177,23,455],[174,446,456],[174,23,456],[23,176]]),
([w6,w0,w187,w2,w3,w147,w164],[[5,441],[23,5],[5,442,477],[5,442,472],[5,442,466],[5,23,473],[5,440,443,178],[5,440,469],[5,440,470],[5,440,449],[5,23,464],[444,445,448,465],[448,443,446,447],[448,443,450,451],[23,176],[444,492,446,447],[444,445,450,451],[23,176],[446,456,450,179],[179,23,456],[23,176]]),
([w184,w6,w7,w2,w3,w147,w164],[[119],[5,120,514],[120,448,465],[120,448,465],[120,448,457],[120,448,458],[5,514],[5,454,441],[5,454,481],[5,454,482],[5,120,452],[5,440,469],[5,440,470],[5,440,449],[5,120,464],[444,492,446,447],[444,445,450,451],[120,121],[446,456,450,180],[180,120,456],[120,121]]),
([w185,w6,w7,w2,w3,w67,w147,w164],[[466],[514],[444,467],[446,447],[448,457],[451],[452,453],[474],[442,477],[442,472],[442,454],[5,450],[442,473],[440,469],[440,470],[440,463],[440,449],[440,464],[444,492],[444,445],[444,445],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,452,453]]),
([w69,w6,w7,w2,w3,w147,w164],[[119,5],[440,5,120],[120,448,465],[76,120,448],[16,120,448],[120,448,458],[5,514],[5,442,477],[5,76,442],[5,16,442],[5,120,473],[5,463,478],[5,463,479],[5,463,443],[5,120,462],[76,444,446,447],[16,444,450,451],[120,121],[76,16,456],[76,120,456],[16,120,452]]),
([w6,w7,w2,w3,w167,w147,w164],[[5,514],[5,454,441],[5,48,454],[119,5],[5,9,454],[5,120,452],[5,440,469],[5,440,470],[443,5,120],[5,440,449],[5,120,464],[48,444,446,447],[120,448,465],[9,444,450,451],[120,121],[48,120,448],[48,9,456],[48,120,456],[9,120,448],[120,448,458],[9,120,452]]),
([w6,w64,w2,w3,w67,w147,w164],[[76],[5,445,460,181],[5,446,460,182],[5,460,183,514],[5,450,460,474],[5,452,460,474],[181,5,440],[182,5,440],[183,5,463],[5,440,449],[5,440,464],[181,182,444],[181,183,444],[181,444,445],[181,444,455],[182,183,448],[182,446,456],[182,446,456],[183,448,457],[183,448,458],[450,459,452,453]]),
([w7,w64,w2,w3,w67,w147,w164],[[181],[181,5,445],[182,5,446],[183,5,514],[5,450,16],[5,452,460,474],[181,5,442],[182,5,442],[183,5,454],[5,16,442],[5,442,473],[181,182,444],[181,183,444],[181,16,444],[181,444,455],[182,183,448],[182,16,456],[182,446,456],[183,16,448],[183,448,458],[16,450,459]]),
([w6,w7,w2,w3,w186,w147,w164],[[5,514],[5,442,477],[5,76,442],[119,5],[5,16,442],[5,120,473],[5,463,478],[5,463,479],[119],[5,463,480],[5,120,452],[76,444,446,447],[120,448,465],[16,444,450,451],[120,121],[76,120,448],[76,16,456],[76,120,456],[16,120,448],[120,448,458],[16,120,452]]),
([w213,w0,w1,w2,w3,w147,w164],[[27,5],[27,5],[444,445,448,465],[76,448,446,447],[16,448,450,451],[27,28],[5,440,441],[5,440,469],[5,440,470],[5,440,449],[5,27,464],[5,442,477],[5,76,442],[5,16,442],[5,27,473],[76,444,446,447],[16,444,450,451],[27,28],[76,16,456],[76,27,456],[16,27,452]]),
([w0,w214,w1,w2,w3,w147,w164],[[27,5],[5,454,443],[5,441,495],[5,48,441],[5,9,441],[5,27,452],[27,5],[444,445,448,465],[48,448,446,447],[9,448,450,451],[27,28],[5,454,443],[5,454,481],[5,454,443],[5,27,462],[48,444,446,447],[9,444,450,451],[27,28],[48,9,456],[48,27,456],[9,27,452]]),
([w0,w1,w215,w2,w67,w147,w164],[[16,440,441],[16,440,470],[16,440,469],[16,440,463],[16,440,449],[16,440,464],[136,442,446],[442,477,444,445],[442,454,448,184,185],[16,184],[442,473,452,453],[444,445,446,447],[185,184],[16,184],[446,456,452,186,514],[185,184],[16,184],[186,444,452,453],[185,16,448],[185,184],[16,184]]),
([w216,w0,w1,w2,w67,w147,w164],[[149,440,446],[9,442,443],[444,445,446,447],[448,465,446,447],[9,450,456,187],[446,456,452,188,514],[9,440,442,443],[440,469,444,445],[187,440,448,189],[9,187],[188,440,452,453],[9,442,477],[189,187],[9,442,466],[9,188,442],[189,187],[9,187],[188,444,452,453],[189,9,448],[189,187],[9,187]])]
noncomputable def b14_D6 : List StD := [
([w170,w0,w217,w3,w67,w147,w164],[[440,460],[5],[477,445],[477,498],[477,484],[477,455],[440,495],[440,470],[440,463],[440,449],[440,464],[442,472],[442,454],[442,466],[442,473],[448,465],[446,456],[446,456],[448,457],[448,458],[450,459]]),
([w201,w203,w0,w1,w2,w67,w147],[[188],[440,495],[442,443],[444,445],[448,465],[450],[440,468],[442,462],[444,455],[448,493],[456,453],[440,441],[440,469],[440,463],[440,449],[442,477],[442,454],[442,466],[444,445],[444,445],[448,457]]),
([w201,w203,w0,w1,w2,w67],[[153,456,453],[440,495,446,447],[48,442,443],[444,445,446,447],[153,448,465],[153,456,453],[48,153,462],[153,455,456,453],[153,448,493],[48,440,442,443],[440,469,444,445],[153,440,448,190],[48,442,477],[190,153],[190,153]]),
([w69,w201,w171,w0,w1,w2,w164],[[448,465],[448,465],[440],[442,454],[444,448,465],[448,458],[446],[463,495],[442,443],[444,445],[450,459],[463,476],[442,443],[444,492],[456,153],[442,443],[463,441],[463,496],[442,477],[442,473],[444,455]]),
([w202,w69,w171,w0,w1,w2,w164],[[448,493],[456],[463,476],[442,462],[444,492],[450,459],[448,465],[440],[442,454],[444,448,465],[448,458],[463,476],[442,443],[444,492],[446,494],[442,443],[463,441],[463,496],[442,477],[442,473],[444,455]]),
([w69,w64,w2,w3,w147,w164],[[5,442,463],[444,448,465,191],[76,191,448],[16,191,448],[191,448,458],[5,442,477],[5,76,442],[5,16,442],[5,191,473],[76,444,446,447],[16,444,450,451],[191,455,452,453],[76,16,456],[76,191,456],[16,191,452]]),
([w64,w2,w3,w167,w147,w164],[[5,440,469],[5,48,440],[5,191,442],[5,9,440],[5,191,464],[48,444,446,447],[191,448,465],[9,444,450,451],[191,455,452,453],[48,191,448],[48,9,456],[48,191,456],[9,191,448],[191,448,458],[9,191,452]]),
([w218,w0,w187,w2,w3,w147,w164],[[440,442,460],[448],[442,477],[442,472],[442,466],[442,473],[159,454],[441,495],[441,476],[441,475],[441,496],[454,444,445],[454,481],[454,482],[454,499],[444,492],[444,445],[444,455],[446,456],[446,456],[450,459]]),
([w219,w205,w0,w1,w3,w147,w164],[[448],[441,495],[442,461],[444,492],[444,445],[444,455],[53,440],[53,442],[446,494],[450,459],[465,54],[442,461],[441,476],[441,475],[441,496],[442,472],[442,466],[442,473],[446,456],[446,456],[450,459]]),
([w0,w1,w220,w206,w3,w147,w164],[[442,463,468],[463,478],[90,495],[463,479],[463,480],[463,468],[442,444,445],[90,442],[442,472],[442,466],[442,473],[448],[444,492],[444,445],[444,455],[446,494],[450,459],[465,91],[446,456],[446,456],[450,459]]),
([w218,w192,w1,w2,w3,w147,w164],[[440],[454,460],[444,445],[446,447],[450,451],[452,468,4],[454,460],[441,495],[441,476],[441,475],[441,496],[454,460],[454,481],[454,482],[454,499],[444,492],[444,445],[444,455],[446,456],[446,456],[450,459]]),
([w192,w1,w178,w2,w147,w164],[[5,440,454,460],[165,440,447],[440,469,444,445],[440,449,450,451],[94,95],[165,454,446],[5,454,460],[5,454,482],[5,94,452],[444,492,446,447],[446,456,450,514],[94,95],[444,445,450,451],[94,95],[94,95]]),
([w0,w1,w209,w178,w2,w167,w164],[[440,441],[440,488],[440,470],[440,469],[440,448,514],[440,464],[454,450,451],[454,481],[454,444,445],[442],[454,499],[446],[444,445],[448,465],[450,459],[444,492],[448,465],[456,170],[444,448,465],[444,455],[448,458]]),
([w210,w0,w1,w178,w2,w167,w164],[[440,470],[454,481],[456],[444,492],[448,493],[450,459],[440,441],[440,470],[440,469],[440,448,514],[440,464],[454,481],[454,444,445],[442],[454,499],[444,492],[448,465],[446,494],[444,448,465],[444,455],[448,458]]),
([w47,w1,w177,w3,w67,w147,w164],[[440,495],[5],[440,470],[440,463],[440,449],[440,464],[442,460],[442,472],[442,454],[442,466],[442,473],[441,476],[441,445],[441,445],[441,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,459]]),
([w0,w1,w209,w211,w2,w67,w147],[[440,441],[440,488],[440,500],[440,469],[440,463],[440,449],[442,485],[442,501],[442,477],[442,454],[442,466],[186],[444,445],[448,465],[450],[444,455],[448,493],[456,453],[444,445],[444,445],[448,457]]),
([w0,w1,w209,w211,w2,w67],[[76,440,441],[76,440,488],[76,170,500],[76,440,469],[76,170,440],[442,485,446,447],[170,501,456,453],[442,477,444,445],[170,442,448,192],[170,456,453],[444,445,446,447],[192,170],[170,455,456,453],[192,448,493],[192,170]]),
([w6,w218,w2,w3,w147,w164],[[183],[5,454,441],[5,454,481],[5,454,482],[5,120,452],[440,469,444,445],[440,470,446,447],[440,449,450,451],[120,121],[444,492,446,447],[444,445,450,451],[120,121],[446,456,450,193],[193,120,456],[120,121]]),
([w184,w64,w2,w3,w147,w164],[[183],[444,448,465,194],[194,448,465],[194,448,457],[194,448,458],[5,440,469],[5,440,470],[5,440,449],[5,194,464],[444,492,446,447],[444,445,450,451],[194,455,452,453],[446,456,450,195],[195,194,456],[194,452,453]]),
([w6,w221,w2,w3,w67,w147,w164],[[16],[442,477],[442,472],[442,454],[442,460],[442,473],[440,469],[440,470],[440,463],[5],[440,464],[444,492],[444,445],[444,445],[444,455],[448,465],[446,456],[446,456],[448,457],[448,458],[450,452,453]]),
([w64,w2,w3,w186,w147,w164],[[5,442,477],[5,76,442],[183],[5,16,442],[5,194,473],[76,444,446,447],[194,448,465],[16,444,450,451],[194,455,452,453],[76,194,448],[76,16,456],[76,194,456],[16,194,448],[194,448,458],[16,194,452]]),
([w0,w1,w222,w215,w2,w67,w147],[[440,441],[440,500],[440,470],[440,469],[440,463],[440,449],[442,452,453],[442,485],[442,477],[442,454],[442,466],[456],[444,455],[448,452,471],[450,452,453],[444,445],[448,465],[446,450,196],[444,445],[444,445],[448,457]]),
([w223,w216,w0,w1,w2,w67,w147],[[456],[440,468],[442,462],[444,455],[448,452,471],[450,452,453],[440,495],[442,443],[444,445],[448,465],[446,450,197],[440,441],[440,469],[440,463],[440,449],[442,477],[442,454],[442,466],[444,445],[444,445],[448,457]])]
noncomputable def b14_D5 : List StD := [
([w192,w1,w209,w178,w2,w164],[[440,441],[440,488],[440,470],[440,469],[440,464],[454,460],[454,481],[454,460],[454,499],[446],[444,445],[450,459],[444,492],[456,170],[444,455]]),
([w210,w192,w1,w178,w2,w164],[[440,470],[454,481],[456],[444,492],[450,459],[440,441],[440,470],[440,469],[440,464],[454,481],[454,460],[454,499],[444,492],[446,468],[444,455]])]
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C6x0 : levelOK true b14_T b14_t 5 (b14_D5.map Prod.fst) ((b14_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C6x1 : levelOK true b14_T b14_t 5 (b14_D5.map Prod.fst) ((b14_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I6 : LevelN true b14_T 6 b14_D6 := levelStep b14_B b14_W b14_I5 (chunks 16 b14_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C6x0
  · exact b14_C6x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x0 : levelOK true b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x1 : levelOK true b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x2 : levelOK true b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x3 : levelOK true b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x4 : levelOK true b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C7x5 : levelOK true b14_T b14_t 6 (b14_D6.map Prod.fst) ((b14_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I7 : LevelN true b14_T 7 b14_D7 := levelStep b14_B b14_W b14_I6 (chunks 16 b14_D7 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C7x0
  · exact b14_C7x1
  · exact b14_C7x2
  · exact b14_C7x3
  · exact b14_C7x4
  · exact b14_C7x5
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x0 : levelOK true b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x1 : levelOK true b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x2 : levelOK true b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C8x3 : levelOK true b14_T b14_t 7 (b14_D7.map Prod.fst) ((b14_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I8 : LevelN true b14_T 8 b14_D8 := levelStep b14_B b14_W b14_I7 (chunks 16 b14_D8 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C8x0
  · exact b14_C8x1
  · exact b14_C8x2
  · exact b14_C8x3
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C9x0 : levelOK true b14_T b14_t 8 (b14_D8.map Prod.fst) ((b14_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I9 : LevelN true b14_T 9 b14_D9 := levelStep b14_B b14_W b14_I8 (chunks 16 b14_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C9x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C10x0 : levelOK true b14_T b14_t 9 (b14_D9.map Prod.fst) ((b14_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I10 : LevelN true b14_T 10 b14_D10 := levelStep b14_B b14_W b14_I9 (chunks 16 b14_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C10x0
  ))
theorem b14_L : LowN true b14_R b14_T 11 := lowSearch b14_B b14_I10 (by decide +kernel)
def b15_T : Nat := 0xffffeae0fc000000ffffeae0fc000000
def b15_R : List Nat := [0, 1, 2, 3, 4, 5]
def b15_E : List (Nat × Nat × Nat) := [(0,36,37),(1,24,26),(2,24,28),(3,18,26),(4,10,26),(5,5,37)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN false b15_R b15_T (0x4444444444444444,4,[2, 3, 4, 5]) := mkSlice (w:=2) b15_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b15_S1 : SliceN false b15_R b15_T (0x2222222222222222,6,[2, 3, 4, 5]) := mkSlice (w:=1) b15_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b15_S2 : SliceN false b15_R b15_T (0x5050505050505050,4,[1, 3, 4, 5]) := mkSlice (w:=4) b15_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b15_S3 : SliceN false b15_R b15_T (0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]) := mkSlice (w:=1) b15_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b15_S4 : SliceN false b15_R b15_T (0x5500550055005500,6,[1, 2, 5, 4]) := mkSlice (w:=8) b15_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b15_S5 : SliceN false b15_R b15_T (0x3030303030303030,4,[0, 3, 4, 5]) := mkSlice (w:=4) b15_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b15_S6 : SliceN false b15_R b15_T (0xc0c0c0c0c0c0c0c,5,[0, 3, 5, 4]) := mkSlice (w:=2) b15_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b15_S7 : SliceN false b15_R b15_T (0xf000f000f000f00,4,[0, 1, 4, 5]) := mkSlice (w:=8) b15_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b15_S8 : SliceN false b15_R b15_T (0xffff00000000,4,[1, 3, 0, 2]) := mkSlice (w:=32) b15_B b4_B (lower_down b4_L) (by decide +kernel)
def b15_Z : List SliceD := [(0x4444444444444444,4,[2, 3, 4, 5]),(0x2222222222222222,6,[2, 3, 4, 5]),(0x5050505050505050,4,[1, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]),(0x5500550055005500,6,[1, 2, 5, 4]),(0x3030303030303030,4,[0, 3, 4, 5]),(0xc0c0c0c0c0c0c0c,5,[0, 3, 5, 4]),(0xf000f000f000f00,4,[0, 1, 4, 5]),(0xffff00000000,4,[1, 3, 0, 2])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN false b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,b15_S1,b15_S2,b15_S3,b15_S4,b15_S5,b15_S6,b15_S7,b15_S8,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(3,[]),(6,[]),(8,[]),(4,[(1,0,2)]),(7,[]),(2,[]),(5,[]),(4,[(1,1,2)]),(1,[(0,1,2)]),(1,[(0,1,3)]),(1,[(0,2,3)]),(4,[(0,2,3)]),(1,[(1,2,3)]),(4,[(1,2,3)]),(1,[(1,0,2)]),(0,[]),(6,[(0,0,2)]),(4,[(1,0,1)]),(4,[(1,0,3)]),(4,[(0,1,3)]),(4,[(1,1,3)]),(4,[(0,1,2)]),(1,[(0,0,1)]),(1,[(0,0,3)]),(4,[(0,2,3),(1,0,4)]),(1,[(0,2,3),(1,0,4)]),(4,[(0,2,3),(1,1,4)]),(4,[(1,2,3),(0,1,4)]),(1,[(1,2,3),(0,0,4)]),(1,[(1,2,3),(0,1,4)]),(1,[(0,1,3),(1,2,4)]),(3,[(1,0,3)]),(4,[(1,1,3),(0,2,4)])]
def b15_t : Tabs := (b15_C.map (mkCut false b15_Z),[(26,25),(41,42),(28,25),(41,44),(26,23),(37,44),(26,15),(38,15),(37,35),(38,44),(28,15),(37,15),(41,15),(48,42),(41,35),(26,42),(37,23),(48,35),(48,23),(38,23),(38,42),(28,23),(48,44),(28,44),(48,25),(41,25),(38,35)],[(37,42,44,41,35,38),(38,25,44,26,15,41),(26,44,25,38,15,28),(38,25,44,26,23,41),(26,44,25,38,42,28),(38,25,44,26,15,48),(38,25,44,26,35,28),(28,35,25,37,23,41),(41,23,35,26,25,48),(38,25,44,26,23,48),(26,35,23,41,15,48)],[[]])
theorem b15_W : TabsP false b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b15_D9 : List StD := [
([w0,w1,w2,w3,w67,w147],[[440,441,0],[442,443,0,1],[444,1,445],[446,445,0,1,514],[447,445,0,1,514],[448,440,0,449,514],[449,0,444,1],[450,440,449,0,514],[451,440,449,0,514],[444,1,448,514],[446,442,448,514],[452,442,448,514],[453,444,1,454,514],[451,444,454,1,514],[455,456,514]])]
noncomputable def b15_D8 : List StD := [
([w1,w2,w3,w67,w224,w147],[[0,449],[0,440],[0,440],[0,441],[0,449],[444,1,448,2],[446,442,448,2,514],[0,441],[452,442,448,2,514],[446,454,444,1,457,514],[0,445],[451,444,454,1,514],[],[456,446,457,514],[0,447,514]]),
([w165,w1,w2,w3,w67,w147],[[1,441],[1,445],[1,445],[1,457,514],[],[448,440,449,0,514],[1,454],[450,440,449,0,514],[458,440,449,0,514],[1,444],[446,442,448,514],[458,442,448,514],[1,454],[1,444],[455,459,514]]),
([w0,w1,w2,w17,w3,w67,w147],[[0,441],[0,441],[0,441],[0,445],[0,445],[0,447,514],[0],[],[0,449],[0,446,3],[0,449],[],[3,460],[3,446,514],[3,448],[3,454,514],[3,457,514],[3,452,514],[453,444,454,502],[451,502,444,454],[455,456,502]]),
([w0,w1,w2,w3,w67,w167,w147],[[0,440],[0,441],[0,445],[0,445],[0,445],[0,447,514],[0,448,3],[0,440],[0],[],[0,3],[3,442],[3,442],[3,448],[3,448],[453,502,444,454],[3,454,514],[451,502,444,454],[],[455,456,502],[3,451,514]]),
([w0,w1,w2,w3,w67,w147,w225],[[0,441],[0,441],[0,445],[0,445],[0,447,514],[0,1,3],[0,449],[0,449],[0,3],[0],[],[3,442],[3,442],[3,448],[3,442,448],[453,444,454,4,5],[451,4,444,502],[3,461,514],[455,456,4],[3,450,514],[]]),
([w0,w1,w24,w2,w3,w67,w147],[[2,445],[2,445],[2,443],[2,445],[2,445],[2,1],[2,449,3],[2,448],[1,454],[3,449],[3,440],[],[],[2,446,514],[2,451,514],[1],[2,446,514],[2,448],[1,454],[1,444],[455,456,502]]),
([w0,w1,w226,w2,w3,w67,w147],[[2,445],[2,445,0],[2,443],[2,445],[2,445],[2,447,514],[2,3,514],[2,448],[3,449],[3,449],[3,440],[],[2,1],[],[2,456,514],[2,460],[446,2,514],[2,448],[453,4,444,6],[451,4,444,502],[455,456,4]]),
([w0,w1,w2,w3,w67,w148,w147],[[440,441,2,7],[442,443,7],[444,445,7,2],[446,445,7,2,514],[443,7,0,1],[447,445,7,2,514],[440,449,3,442,514],[461,449,3,8],[450,440,449,8,3],[440,0,8,3,514],[451,440,449,8,3],[444,442,7,2,514],[446,2,514],[],[452,442,7,2,514],[462,444,454,503],[444,454,503,1,514],[451,444,454,504],[],[456,463,503,505],[452,504,514]]),
([w0,w1,w227,w2,w3,w67,w147],[[2,445],[2,443],[2,442],[2,445],[2,445],[2,458,514],[2,449,3],[2,449,3],[3,449],[3,449],[3,440],[],[2,1],[2,463,514],[],[2,442],[2,442],[452,2,514],[453,444,454,6,514],[464,504,444,454],[455,465,504,506]]),
([w0,w1,w2,w3,w67,w147,w150],[[440,441,7,2],[443,7,466],[444,445,7,2],[446,4,2,514],[447,4,7,514],[445,7,1,0,514],[448,7,2],[461,449,8,3],[450,4,440,3],[451,4,440,8],[440,449,8,0,3],[444,460,7,2],[446,4,7,514],[452,2,514],[],[453,4,444,9],[451,4,444,502],[444,9,502,514],[455,456,4],[446,4,514],[]]),
([w0,w1,w2,w72,w3,w67,w147],[[1,441],[1,445],[1,0,514],[1,445],[1,457,514],[1,445],[448,440,449,502,10],[440,449,10,3,502],[1,454],[457,4,440,502],[451,4,440,10],[442,448,503,2,514],[1,454],[462,4,442,503],[452,4,442,514],[],[],[465,4,514],[1],[1,451,514],[456,4,457,514]]),
([w0,w1,w2,w228,w3,w67,w147],[[1,441],[1,445],[1,445],[1,444],[1,446,514],[1,445],[448,440,449,502,11],[449,11,3,502],[1,461],[450,502,440,449],[451,502,440,449],[460,504,2,514],[1,444],[446,442,448,502,504],[458,504,442,448],[],[455,502,514],[],[1,457,514],[1],[455,456,502]]),
([w0,w1,w2,w3,w152,w67,w147],[[440,441,12],[442,443,12,13],[444,445,13],[445,0,13,12,514],[446,4,12,514],[447,4,13,514],[448,440,449,12,502],[461,449,12,13],[440,12,3,502,514],[450,4,440,502],[451,4,440,12],[444,460,13,502],[442,503,2,514],[446,4,442,503],[452,4,442,504],[444,1,13,4,514],[446,454,444,13,4,514],[451,4,444,502],[],[],[455,456,4]]),
([w0,w1,w2,w3,w67,w147,w153],[[440,441,14],[442,443,14,15],[444,445,15],[457,4,14,514],[459,4,15,514],[445,14,1,15,514],[448,440,449,14,502],[461,449,14,15],[457,4,440,502],[456,4,440,14],[440,0,14,3,4,514],[444,460,15,502],[462,4,442,505],[458,4,442,506],[442,505,2,514],[453,4,444,15],[464,4,444,502],[444,15,502,514],[455,456,4],[],[]])]
noncomputable def b15_D7 : List StD := [
([w1,w2,w3,w67,w224,w148,w147],[[2,449,16],[461,449],[450,440,449],[441,16],[16,440],[451,440,449],[444,442,2],[2],[443,16],[],[452,442,4],[503,446,454],[445,16],[444,454,1,502],[451,444,454],[],[],[456,505],[443,16],[447,504],[452,4,514]]),
([w1,w2,w3,w67,w224,w147,w150],[[448,2],[461,449],[450,4],[441,2],[451,4],[4,0],[444,460],[446,4],[466,443],[2],[],[4,446],[445,2],[451,4],[444,502],[],[456,4],[446,4],[447,4],[2,4,514],[]]),
([w1,w2,w72,w3,w67,w224,w147],[[448,440,449],[10,440],[449,454],[457,4],[441,10],[451,4],[4,442,503],[460,454,1],[4,442,503],[466,443],[452,4],[],[],[],[465,4],[1],[445,10],[451,4],[],[456,4],[447,4]]),
([w1,w2,w228,w3,w67,w224,w147],[[448,440,449],[449,11],[461,449],[450,440,449],[441,11],[451,440,449],[460,2,507],[444,460],[446,442,448],[466,443],[458,442,448],[],[502,446,514],[445,11],[],[1,457,4],[445,11],[1],[],[456,446,457],[447,502]]),
([w1,w2,w3,w152,w67,w224,w147],[[448,440,449],[461,449],[12,4,514],[450,4],[441,12],[451,4],[444,460],[4,503,514],[446,4],[466,443],[452,4],[4,1],[4,446],[445,12],[451,4],[],[],[],[],[456,4],[447,4]]),
([w1,w2,w3,w67,w224,w147,w153],[[448,440,449],[461,449],[457,4],[441,14],[456,4],[14,440],[444,460],[4,442,505],[466,443],[458,4],[4,2],[4,444,15],[445,14],[464,4],[4,502,514],[],[456,4],[],[459,4],[14,1,4],[]]),
([w1,w2,w3,w67,w229,w147],[[0,449],[0,440],[0,440],[0,441,514],[0,449],[444,460,2,13],[446,4,442,504],[466,443,504],[442,448,2,447,4],[446,454,444,457,13,4],[445,504,444,454],[447,4,444,502],[446,457,4,1,508],[455,459,4],[]]),
([w1,w2,w3,w67,w230,w147],[[448,440,449,14,502],[1,461],[457,4,440,502],[441,440,449,14,509],[456,4,440,14],[1,444],[442,448,503,457,514],[466,443,503],[458,4,442,510],[1,454],[1,445,514],[1,444],[],[456,4,457,514],[459,4,0,508]]),
([w165,w1,w2,w17,w3,w67,w147],[[441,7],[466,443],[441,7],[445,7],[457,502],[],[0],[],[461,449],[450,449,17],[458,449,0],[],[444,460],[446,448,7],[458,448,18],[454,17,19],[457,17,4],[458,502],[453,444,454],[447,444,454],[455,459]]),
([w165,w1,w2,w3,w67,w167,w147],[[441,17],[466,443],[445,17],[457,502],[441,17],[],[448,18],[461,440,0],[0],[],[458,440,17],[444,460],[446,442,448],[448,18],[458,442,448],[453,444,454],[454,17,20],[447,444,454],[],[455,459],[17,502,514]]),
([w165,w1,w2,w3,w67,w147,w225],[[441,17],[466,443],[445,17],[457,4],[],[],[448,18],[461,449],[450,4],[0],[],[444,460],[446,4],[458,4],[17,442,2],[453,4],[447,4],[461,5],[455,459],[450,4],[]]),
([w165,w1,w226,w2,w3,w67,w147],[[441,440,18],[2,21,514],[466,443],[445,21],[457,4],[],[2,17,514],[448,2],[461,449],[457,4],[458,4],[],[444,21],[],[459,4],[444,460],[446,4],[458,4],[453,4],[447,4],[455,459]]),
([w165,w1,w2,w3,w67,w148,w147],[[441,7],[443,7],[445,7],[7,503,514],[443,7],[],[7,442],[461,449],[450,440,449],[7,0],[458,440,449],[444,442,22],[446,4],[],[458,442,7],[462,444,454],[7,454,22],[447,444,454],[],[463,459],[7,504,514]]),
([w165,w1,w227,w2,w3,w67,w147],[[441,440,18],[443,17,0],[443,442,23],[445,23],[457,510],[],[2,449,17],[2,449,18],[461,449],[450,440,449],[458,440,449],[],[2,1],[463,2,511],[],[444,23],[446,442,2],[458,4],[453,444,454],[464,444,454],[455,458,504]]),
([w165,w1,w2,w3,w67,w147,w150],[[441,7],[466,443],[445,7],[457,4],[],[],[448,7],[461,449],[450,4],[458,4],[7,0],[444,460],[446,4],[458,4],[],[453,4],[447,4],[444,9],[455,459],[446,4],[]]),
([w165,w1,w2,w3,w152,w67,w147],[[441,13],[466,443],[445,13],[13,0,4],[13,4,514],[],[448,440,449],[461,449],[4,17,514],[450,4],[4,440,12],[444,460],[4,7,514],[446,4],[4,442,504],[13,444],[13,454],[447,4],[],[],[455,459]]),
([w165,w1,w2,w3,w67,w147,w153],[[441,15],[466,443],[445,15],[457,4],[],[],[448,440,449],[461,449],[457,4],[458,4],[4,0],[444,460],[462,4],[458,4],[4,2,514],[453,4],[464,4],[15,4,514],[455,459],[],[]]),
([w0,w1,w17,w3,w67,w148,w147],[[441,16],[442,441],[444,445],[446,445,16],[466,443],[447,445,7],[],[461,449],[450,449,3],[448,7],[451,449,16],[454,502],[462,442,4],[16],[452,442,7],[462,444,454],[460,7],[451,444,454],[],[463,456],[452,502]]),
([w0,w1,w2,w231,w3,w67,w147],[[441,19],[466,443],[445,19],[445,19],[446,445,24],[447,445,19],[448,3],[19],[449,454],[450,449,3],[451,449,24],[24],[460,3],[446,502],[452,448,3],[],[453,502],[451,502],[453,454,19],[451,502],[455,456]]),
([w0,w1,w2,w232,w3,w67,w147],[[441,449,3],[466,443],[4,0],[444,445],[457,4],[447,4],[448,3],[3,449],[461,449],[457,4],[451,4],[3,0,4],[444,460],[462,4],[452,4],[4,1],[],[456,4],[453,4],[451,4],[456,4]]),
([w0,w1,w2,w233,w3,w67,w147],[[440,441],[442,443],[441,17,0],[444,445],[446,445,25],[458,502],[448,3],[25,449],[461,449],[450,440,449],[452,440,449],[25],[444,460],[446,442,448],[452,442,448],[454,502],[455,502],[],[453,444,454],[464,444,454],[455,465]]),
([w0,w1,w2,w234,w3,w67,w147],[[440,441],[442,443],[441,10],[445,10],[446,445,10],[447,445,20],[448,3],[20],[449,454],[450,440,449],[451,440,449],[460,3],[460,3],[446,442,448],[452,442,448],[],[10],[451,502],[453,454,20],[451,502],[455,456]]),
([w0,w1,w2,w3,w67,w235,w147],[[440,441],[442,443],[444,445],[446,445,12],[441,12],[12,502,514],[448,3],[461,440,12],[450,440,12],[12,3],[451,440,3],[444,460],[446,442,448],[448,3],[452,442,448],[453,444,454],[454,502],[451,444,454],[12],[455,456],[]]),
([w0,w1,w2,w236,w3,w67,w147],[[441,11],[442,443],[445,11],[461,445],[446,445,11],[447,445,5],[448,3],[5],[461,449],[450,449,3],[451,449,11],[460,3],[460,3],[446,442,448],[452,442,448],[],[450,502],[11],[453,461,4],[451,461,5],[455,456]]),
([w0,w1,w2,w3,w237,w67,w147],[[441,12],[442,443],[444,445],[12,445],[450,4],[447,4],[448,3],[461,449],[12,3],[450,4],[451,4],[444,460],[3,4,514],[3,442],[452,4],[461,1,4],[4,450],[451,4],[],[12],[463,456]]),
([w0,w1,w2,w3,w67,w238,w147],[[440,441],[442,443],[444,445],[446,445,2],[445,2],[447,445,22],[448,2],[461,449],[450,440,449],[449,3],[451,440,449],[444,460],[446,442,448],[22],[452,442,448],[462,444,454],[22,454],[451,444,454],[],[463,456],[451,502]]),
([w0,w1,w2,w3,w67,w147,w239],[[440,441],[466,443],[444,445],[446,4],[447,4],[2,9],[448,2],[449,454],[450,4],[451,4],[3,440],[444,460],[446,4],[452,4],[9],[453,4],[451,4],[9,444],[455,4],[446,4],[]]),
([w0,w1,w24,w3,w67,w148,w147],[[440,441],[442,445],[444,445],[446,445,2],[466,443],[447,445,22],[449,3],[449,454],[450,440,449],[448,503],[451,440,449],[],[446,442,2],[],[451,442,4],[462,444,454],[460,444,454],[451,444,454],[],[463,456],[452,502]]),
([w0,w2,w240,w3,w67,w147],[[2,466],[2,445],[2,445],[2,445],[2,447,514],[2,448],[2,460],[2,446,514],[2,448],[3,449],[3,449],[3,440],[453,4,444,6],[451,4,444,502],[455,456,4]]),
([w0,w1,w2,w3,w67,w147,w241],[[440,441],[466,443],[444,445],[446,4],[459,4],[2,1,4],[448,2],[461,449],[457,4],[456,4],[3,440],[444,460],[446,4],[458,4],[2,448],[453,4],[4,456],[444,502],[455,456],[455,4],[]]),
([w0,w1,w226,w3,w67,w148,w147],[[440,441],[442,2],[444,445],[446,4],[466,443],[447,4],[2,3,514],[461,449],[3,449],[448,503],[451,4],[444,442,2],[],[],[456,4],[462,4],[460,444,454],[451,4],[],[456,4],[452,4]]),
([w0,w242,w2,w3,w67,w148,w147],[[440,16],[442,443],[444,445],[446,445,16],[443,16],[447,445,7],[16,449],[461,449],[450,440,449],[],[451,440,449],[444,503],[446,503],[],[452,442,7],[462,444,454],[7,454,503],[451,444,454],[],[463,456],[452,504]]),
([w0,w1,w3,w67,w148,w147,w150],[[440,441],[444,445],[446,4],[466,443],[447,4],[442,7],[461,449],[450,4],[448,7],[451,4],[7,442],[462,4],[460,7],[451,4],[444,502],[],[463,456],[446,4],[452,4],[7,442,514],[]]),
([w0,w1,w2,w243,w3,w67,w147],[[440,441],[442,443],[445,22],[445,22],[446,502],[447,445,22],[448,440,449],[449,17,0],[449,454],[450,440,449],[451,440,449],[22],[460,454,7],[446,442,448],[452,442,448],[],[22],[451,502],[453,454,22],[451,502],[463,456]]),
([w0,w1,w2,w3,w67,w156,w147],[[440,441],[442,443],[444,445],[446,445,514],[443,17,0],[504,445,514],[440,449,442,502],[461,449],[450,440,449],[440,449,17,0],[452,440,449],[444,442,502],[446,442,4],[504,442,514],[452,442,4],[462,444,454],[504,444,1],[504,444,452],[463,2,4],[455,465],[]]),
([w0,w1,w2,w3,w67,w147,w244],[[440,441],[442,443],[444,445],[446,4],[447,4],[7,445,1],[448,7],[461,449],[450,4],[451,4],[7,0],[444,460],[446,4],[452,4],[],[453,4],[451,4],[7,502,514],[455,456],[],[]]),
([w0,w1,w2,w3,w67,w245,w147],[[440,441],[442,443],[444,445],[2,445],[443,2],[459,511],[2,449,3],[461,449],[3,449],[3,0,505],[456,440,449],[444,442,2],[462,442,2],[2,442],[452,442,4],[462,444,454],[444,454,1,502],[464,444,454],[],[463,456],[465,4,504]]),
([w0,w1,w227,w3,w67,w147,w150],[[440,441],[466,443],[444,445],[446,4],[458,4],[442,4],[448,2],[461,449],[450,4],[452,4],[3,440],[460,2],[463,4],[],[],[453,4],[4,458],[444,502],[455,4],[446,4],[]]),
([w0,w1,w227,w2,w72,w3,w67,w147],[[440],[443],[442],[445,25],[445],[457],[458],[440,449],[440,449],[440,449],[449],[457],[452],[],[2,514],[454,1],[462],[],[442,2],[442,454],[462],[452],[],[],[465],[453],[464],[465]]),
([w246,w1,w2,w3,w67,w147,w150],[[441,7],[466,443],[444,445],[446,4],[447,4],[],[448,7],[461,449],[450,4],[451,4],[7,440,8],[444,460],[446,4],[452,4],[],[453,4],[451,4],[444,9],[455,456],[446,4],[]]),
([w0,w1,w2,w247,w3,w67,w147],[[440,441],[466,443],[445,9],[444,445],[446,502],[447,445,9],[448,440,449],[449,17,0],[449,444,8],[450,440,449],[451,440,449],[9],[444,460],[446,502],[452,502],[],[446,502],[9],[453,444,4],[451,444,9],[455,456]]),
([w0,w1,w2,w3,w248,w67,w147],[[440,441],[466,443],[444,445],[4,0],[446,4],[447,4],[448,440,449],[461,449],[4,3],[4,446],[451,4],[444,460],[4,7,514],[446,4],[452,4],[444,1,4],[4,446],[451,4],[],[456,4],[455,456]]),
([w1,w2,w72,w3,w104,w67,w147],[[448,440,449],[10,440],[449,454],[441,10],[457,4],[451,4],[4,442,503],[460,454,1],[466,443],[462,4],[452,4],[],[],[],[465,4],[445,10],[1],[451,4],[1],[447,4],[456,4]]),
([w0,w1,w2,w3,w249,w67,w147],[[440,441],[442,443],[444,445],[443,7],[446,503],[447,445,7],[7,442],[461,449],[7,0],[450,440,449],[451,440,449],[444,22],[],[446,442,4],[452,442,7],[7,454,22],[453,444,454],[451,444,454],[22],[452,504],[463,456]]),
([w0,w1,w2,w250,w3,w67,w147],[[440,441],[442,443],[13,0,4],[444,445],[446,4],[447,4],[448,440,449],[4,3],[461,449],[450,4],[451,4],[4,7,514],[444,460],[446,4],[452,4],[],[],[],[453,4],[451,4],[455,456]]),
([w0,w1,w2,w3,w67,w147,w251],[[440,441],[442,443],[445,15],[457,4],[464,4],[15,445],[448,440,449],[449,454],[457,4],[4,465],[4,0],[460,454,15],[462,4],[4,465],[4,2],[453,4],[464,4],[15,4,514],[455,465],[15],[]]),
([w0,w1,w2,w72,w228,w67,w147],[[440,441],[442,443],[444,4],[445,1],[457,4],[447,4],[448,440,449],[461,4],[449,454],[457,4],[451,4],[444,4],[460,507],[462,4],[458,4],[4,502,514],[],[464,4],[453,4],[],[456,4]]),
([w0,w1,w2,w72,w3,w152,w147],[[440,441],[442,443],[446,4],[445,13],[457,4],[447,4],[448,440,449],[450,4],[449,454],[457,4],[451,4],[446,4],[460,454,13],[462,4],[452,4],[],[13],[455,465],[453,4],[451,4],[]]),
([w0,w1,w2,w3,w252,w67,w147],[[440,441],[443,7],[444,445],[7,445,1],[446,507],[447,445,7],[7,440,8],[461,449],[7,0],[450,440,449],[451,440,449],[444,460],[],[446,460,7],[452,504],[444,9],[453,507],[451,444,9],[446,7,4],[9],[455,456]]),
([w0,w1,w2,w3,w67,w253,w147],[[440,441],[442,443],[444,445],[15,502,514],[445,15],[447,445,15],[448,440,449],[461,449],[453,440,449],[449,17,0],[451,440,449],[444,460],[462,442,448],[460,7,2],[458,442,448],[453,444,4],[15,502,514],[451,444,15],[],[455,456],[15]]),
([w1,w2,w3,w152,w67,w254,w147],[[448,440,449],[461,449],[12,4,514],[450,4],[440,441],[451,4],[444,460],[4,503,514],[446,4],[442,443],[452,4],[4,13,514],[4,446],[444,445],[451,4],[],[],[],[446,4],[455,456],[447,4]]),
([w0,w2,w3,w152,w67,w255,w147],[[442,443],[444,445],[4,12,514],[446,4],[440,441],[447,4],[444,460],[4,503,514],[446,4],[448,440,449],[452,4],[4,26,514],[4,446],[461,449],[451,4],[],[],[],[450,4],[455,456],[451,4]]),
([w0,w2,w3,w67,w255,w147],[[3,442],[444,445,26],[446,4,12,514],[3,440],[447,4,17,514],[3,442],[3,442],[3,448],[3,448],[453,4,444,26],[3,449],[451,4,444,502],[3,449],[455,456,4],[3,440]]),
([w0,w1,w2,w3,w67,w158,w147],[[440,441],[443,7],[444,445],[446,503],[443,7],[447,445,7],[7,440,8],[461,449],[450,440,449],[7,0],[451,440,449],[444,7,502],[446,7,4],[],[452,504],[462,444,454],[444,7,502],[451,444,454],[446,7,4],[455,456],[452,504]]),
([w0,w1,w3,w152,w67,w158,w147],[[440,441],[444,445],[4,27,514],[446,4],[442,443],[447,4],[461,449],[4,502,514],[450,4],[448,440,449],[451,4],[4,28,514],[4,446],[444,460],[451,4],[],[],[],[446,4],[455,456],[452,4]]),
([w0,w1,w3,w67,w158,w147],[[440,441,27],[444,445,28],[446,4,27,514],[442,443,7],[447,4,7,514],[461,449,27,28],[450,4,440,502],[448,7,440,27],[451,4,440,27],[462,4,444,28],[444,460,7,502],[451,4,444,502],[446,4,442,7],[455,456,4],[452,4,442,504]]),
([w0,w1,w2,w152,w67,w256,w147],[[440,441],[442,443],[13,4,514],[446,4],[444,445],[447,4],[448,440,449],[4,502,514],[450,4],[461,449],[451,4],[4,503,514],[446,4],[444,460],[452,4],[],[],[],[13,454],[455,456],[451,4]]),
([w257,w1,w2,w3,w67,w147,w153],[[440,441],[442,443],[444,445],[457,4],[459,4],[],[448,440,449],[461,449],[457,4],[456,4],[4,14,514],[444,460],[462,4],[458,4],[4,504,514],[453,4],[464,4],[15,4,514],[455,456],[],[]]),
([w0,w258,w2,w3,w67,w147,w153],[[440,441],[442,443],[444,445],[457,4],[459,4],[14,4,514],[448,440,449],[461,449],[457,4],[456,4],[],[444,460],[462,4],[458,4],[4,505,514],[453,4],[464,4],[4,502,514],[455,456],[],[]]),
([w0,w1,w259,w3,w67,w147,w153],[[440,441],[442,443],[444,445],[457,4],[459,4],[4,29,514],[448,440,449],[461,449],[457,4],[456,4],[4,30,514],[444,460],[462,4],[458,4],[],[453,4],[464,4],[4,502,514],[455,456],[],[]]),
([w0,w1,w259,w3,w67,w147],[[2,445],[2,442],[2,445],[2,445],[2,459,514],[2,448],[3,449],[3,449],[3,440],[2,442],[2,442],[2,448],[453,4,444,29],[464,4,444,502],[455,456,4]]),
([w0,w1,w2,w161,w3,w67,w147],[[440,441],[442,443],[445,15],[445,15],[457,502],[447,445,15],[448,440,449],[449,17,0],[449,15,31],[457,440,449],[451,440,449],[460,7,2],[460,15,502],[462,442,448],[458,442,448],[],[15],[15],[453,15,4],[451,502],[455,456]]),
([w0,w1,w2,w161,w67,w147,w153],[[440,441],[442,443],[444,445],[457,4],[459,4],[4,15,514],[448,440,449],[461,449],[457,4],[456,4],[4,31,514],[444,460],[462,4],[458,4],[4,505,514],[453,4],[464,4],[],[455,456],[],[]]),
([w0,w1,w2,w161,w67,w147],[[440,441,31],[442,443,31,15],[444,445,31,15],[457,4,31,514],[447,4,15,514],[448,440,449,31,502],[461,449,502],[457,4,440,502],[451,4,440,31],[444,460,503],[462,4,442,503],[458,4,442,506],[453,4,444,502],[464,4,444,502],[455,456,4]])]
noncomputable def b15_D6 : List StD := [
([w1,w2,w3,w67,w224,w156,w147],[[440,449],[461],[450],[441],[440,449],[452],[444],[446],[443],[4],[452],[446,454],[445],[444,1],[444,452],[],[446,2],[465],[443],[504],[]]),
([w1,w2,w3,w67,w260,w147],[[448,2],[461,449],[450,4],[441,440,512],[451,4],[444,460],[446,4],[466,443],[452,4],[4,446],[444,445],[451,4],[446,4],[455,456],[2]]),
([w1,w2,w3,w224,w253,w147],[[448,440,449],[461,449],[441,440,449],[450,449],[451,440,449],[444,460],[466,443],[446,460],[458,442,448],[445,444,32],[15,457,502],[451,444,15],[15],[455,447],[15]]),
([w2,w3,w67,w224,w255,w147],[[444,460],[446,4],[466,443],[448,440,449],[452,4],[4,446],[445,12],[461,449],[451,4],[],[12],[456,4],[441,12],[447,4],[12]]),
([w1,w3,w67,w224,w158,w147],[[461,449],[450,4],[441,27],[448,440,449],[451,4],[4,446],[445,27],[444,460],[451,4],[],[446,4],[456,4],[466,443],[447,4],[452,4]]),
([w1,w2,w161,w67,w224,w147],[[448,440,449],[461,449],[457,4],[441,31],[451,4],[444,460],[4,442,503],[466,443],[458,4],[4,444,502],[445,31],[464,4],[],[456,4],[447,4]]),
([w2,w3,w67,w229,w261,w147],[[444,460],[446,442,448],[466,504],[440,448,442,449],[442,448,447,33],[446,454,444,457],[504,444,454],[461,449],[447,444,454],[508,446,457],[450,440,449],[455,459],[],[],[0]]),
([w1,w2,w3,w230,w148,w147],[[7,442],[461,449],[450,440,449],[457,7],[456,440,449],[444,22],[446,503],[],[458,442,7],[445,503],[7,457],[447,444,454],[22],[463,459],[465,504]]),
([w1,w2,w262,w67,w230,w147],[[448,440,449],[461,440,449],[457,440,449],[509,440,445],[456,440,449],[444,442,448],[503,442,448],[466,503],[458,442,448],[1],[],[464,444,454],[],[456,457,503],[459,508]]),
([w1,w2,w3,w152,w230,w147],[[448,440,449],[461,449],[457,4],[450,440,449],[456,4],[444,460],[4,7,514],[446,466],[4,465],[13,444],[445,503],[447,4],[],[],[455,459]]),
([w165,w1,w2,w3,w67,w235],[[451,17],[466,452],[451,17],[456,457],[12],[448,18],[461,440,12],[450,440,12],[458,440,17],[444,460],[446,442,448],[448,458],[453,444,454],[447,454],[12]]),
([w1,w2,w263,w3,w67,w147],[[448,2],[441,440,18],[461,449],[457,4],[456,4],[21],[444,460],[446,4],[458,4],[444,445],[21],[2],[453,4],[447,4],[455,456]]),
([w165,w2,w240,w3,w67,w147],[[466,443],[441,17],[445,17],[457,4],[],[448,2],[444,460],[446,4],[458,4],[449,454],[457,4],[458,4],[453,4],[447,4],[455,459]]),
([w165,w1,w2,w3,w67,w156],[[452,7],[452,7],[445,7],[465,7],[443,7],[7,442],[461,449],[450,440,449],[458,440,449],[444,442,34],[446,442,4],[458,442,7],[462,444,454],[447,444,34],[463,459]]),
([w165,w2,w3,w67,w255,w147],[[466,443],[445,17],[457,4],[441,17],[],[444,460],[446,4],[448,18],[458,4],[453,4],[461,449],[447,4],[450,4],[455,459],[17,440]]),
([w165,w1,w3,w67,w158,w147],[[441,7],[445,7],[7,4,514],[466,443],[],[461,449],[450,4],[448,7],[458,4],[462,4],[444,460],[447,4],[446,4],[455,459],[7,442]]),
([w165,w1,w259,w3,w67,w147],[[441,29],[466,443],[445,29],[457,4],[],[448,2],[461,449],[457,4],[458,4],[444,460],[462,4],[458,4],[453,4],[464,4],[455,459]]),
([w165,w1,w2,w161,w67,w147],[[441,15],[466,443],[445,15],[457,4],[],[448,440,449],[461,449],[457,4],[458,4],[444,460],[462,4],[458,4],[15],[15],[455,459]]),
([w0,w1,w3,w67,w264,w147],[[441,27],[444,445],[446,4],[442,443],[447,4],[461,449],[450,4],[448,7],[451,4],[462,4],[460,7],[451,4],[3],[463,456],[452,4]]),
([w0,w240,w3,w67,w148,w147],[[440,441],[444,445],[446,4],[466,443],[447,4],[449,454],[3,449],[448,503],[451,4],[462,4],[460,444,454],[451,4],[],[456,4],[452,4]]),
([w0,w1,w3,w67,w158,w147],[[440,441],[444,445],[446,4],[442,443],[447,4],[461,449],[450,4],[448,7],[451,4],[462,4],[444,460],[451,4],[446,4],[455,456],[452,4]]),
([w0,w1,w2,w265,w67,w147],[[440,441],[442,443],[444,445],[446,4],[447,4],[448,7],[461,449],[450,4],[451,4],[444,460],[446,4],[452,4],[453,4],[451,4],[455,456]]),
([w0,w1,w2,w3,w266,w67,w147],[[440],[442],[445],[443],[457],[458],[440,449],[449],[440,0],[457],[452],[442,454],[4],[462],[452],[454,2],[453],[464],[462],[465],[463]]),
([w0,w1,w3,w267,w67,w147],[[440,441],[444,445],[442,443],[446,4],[447,4],[461,449],[448,7],[450,4],[451,4],[444,460],[453,4],[451,4],[446,4],[452,4],[455,456]]),
([w0,w1,w2,w161,w67,w147],[[440,441],[442,443],[444,445],[457,4],[447,4],[448,440,449],[461,449],[457,4],[451,4],[444,460],[462,4],[458,4],[15],[15],[455,456]]),
([w2,w3,w67,w254,w255,w147],[[444,460],[446,4],[442,443],[448,440,449],[452,4],[4,446],[444,445],[461,449],[451,4],[446,4],[12],[455,456],[440,441],[447,4],[12]]),
([w1,w3,w67,w254,w158,w147],[[461,449],[450,4],[440,441],[448,440,449],[451,4],[4,446],[444,445],[444,460],[451,4],[446,4],[446,4],[455,456],[442,443],[447,4],[452,4]]),
([w1,w2,w67,w254,w256,w147],[[448,440,449],[450,4],[440,441],[461,449],[451,4],[446,4],[442,443],[444,460],[452,4],[13],[13,454],[455,456],[444,445],[13],[451,4]]),
([w0,w3,w67,w255,w158,w147],[[444,445],[446,4],[440,441],[442,443],[447,4],[4,446],[461,449],[444,460],[451,4],[450,4],[446,4],[455,456],[448,440,449],[451,4],[452,4]]),
([w0,w2,w67,w255,w256,w147],[[442,443],[446,4],[440,441],[444,445],[447,4],[446,4],[448,440,449],[444,460],[452,4],[450,4],[26,454],[455,456],[461,449],[451,4],[451,4]]),
([w0,w1,w67,w158,w256,w147],[[440,441],[446,4],[442,443],[444,445],[447,4],[450,4],[448,440,449],[461,449],[451,4],[446,4],[28,454],[455,456],[444,460],[452,4],[451,4]]),
([w257,w258,w2,w3,w67,w147],[[440,441],[442,443],[444,445],[14],[14],[448,440,449],[461,449],[457,4],[456,4],[444,460],[462,4],[458,4],[453,4],[464,4],[455,456]]),
([w257,w1,w259,w3,w67,w147],[[440,441],[442,443],[444,445],[457,4],[459,4],[448,440,449],[461,449],[457,4],[456,4],[444,460],[462,4],[458,4],[453,4],[464,4],[455,456]]),
([w257,w1,w2,w161,w67,w147],[[440,441],[442,443],[444,445],[457,4],[459,4],[448,440,449],[461,449],[457,4],[456,4],[444,460],[462,4],[458,4],[15],[15],[455,456]]),
([w0,w258,w259,w3,w67,w147],[[440,441],[442,443],[444,445],[457,4],[459,4],[448,440,449],[461,449],[457,4],[456,4],[444,460],[462,4],[458,4],[453,4],[464,4],[455,456]]),
([w0,w258,w2,w161,w67,w147],[[440,441],[442,443],[444,445],[457,4],[459,4],[448,440,449],[461,449],[457,4],[456,4],[444,460],[462,4],[458,4],[453,4],[464,4],[455,456]]),
([w0,w1,w259,w161,w67,w147],[[440,441],[442,443],[444,445],[457,4],[459,4],[448,440,449],[461,449],[457,4],[456,4],[444,460],[462,4],[458,4],[453,4],[464,4],[455,456]])]
noncomputable def b15_D5 : List StD := [
([w1,w3,w230,w158,w147],[[461,449],[450,440,449],[448,7],[456,4],[445,503],[444,460],[447,4],[446,466],[455,459],[7,442]])]
def b15_D4 : List StD := []
theorem b15_I4 : LevelN false b15_T 4 b15_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C5x0 : levelOK false b15_T b15_t 4 (b15_D4.map Prod.fst) ((b15_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN false b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 16 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C6x0 : levelOK false b15_T b15_t 5 (b15_D5.map Prod.fst) ((b15_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C6x1 : levelOK false b15_T b15_t 5 (b15_D5.map Prod.fst) ((b15_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C6x2 : levelOK false b15_T b15_t 5 (b15_D5.map Prod.fst) ((b15_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I6 : LevelN false b15_T 6 b15_D6 := levelStep b15_B b15_W b15_I5 (chunks 16 b15_D6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C6x0
  · exact b15_C6x1
  · exact b15_C6x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C7x0 : levelOK false b15_T b15_t 6 (b15_D6.map Prod.fst) ((b15_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C7x1 : levelOK false b15_T b15_t 6 (b15_D6.map Prod.fst) ((b15_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C7x2 : levelOK false b15_T b15_t 6 (b15_D6.map Prod.fst) ((b15_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C7x3 : levelOK false b15_T b15_t 6 (b15_D6.map Prod.fst) ((b15_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I7 : LevelN false b15_T 7 b15_D7 := levelStep b15_B b15_W b15_I6 (chunks 16 b15_D7 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C7x0
  · exact b15_C7x1
  · exact b15_C7x2
  · exact b15_C7x3
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C8x0 : levelOK false b15_T b15_t 7 (b15_D7.map Prod.fst) ((b15_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I8 : LevelN false b15_T 8 b15_D8 := levelStep b15_B b15_W b15_I7 (chunks 16 b15_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C8x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C9x0 : levelOK false b15_T b15_t 8 (b15_D8.map Prod.fst) ((b15_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I9 : LevelN false b15_T 9 b15_D9 := levelStep b15_B b15_W b15_I8 (chunks 16 b15_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C9x0
  ))
theorem b15_L : LowN false b15_R b15_T 10 := lowSearch b15_B b15_I9 (by decide +kernel)
def b16_T : Nat := 0xffffffc0e0000000ffffffc0e0000000
def b16_R : List Nat := [0, 1, 2, 3, 4, 5]
def b16_E : List (Nat × Nat × Nat) := [(0,28,29),(1,28,30),(2,25,29),(3,21,29),(4,13,29),(5,6,38)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN false b16_R b16_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b16_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b16_S1 : SliceN false b16_R b16_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b16_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b16_S2 : SliceN false b16_R b16_T (0x3333333333333333,6,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b16_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b16_S3 : SliceN false b16_R b16_T (0x4444444444444444,6,[2, 3, 4, 5]) := mkSlice (w:=2) b16_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b16_S4 : SliceN false b16_R b16_T (0x5050505050505050,6,[1, 3, 4, 5]) := mkSlice (w:=4) b16_B b0_B (lower_down b0_L) (by decide +kernel)
def b16_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0x3333333333333333,6,[0, 2, 3, 4, 5]),(0x4444444444444444,6,[2, 3, 4, 5]),(0x5050505050505050,6,[1, 3, 4, 5])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN false b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,b16_S1,b16_S2,b16_S3,b16_S4,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(4,[]),(3,[(0,1,2)]),(1,[(0,2,3)]),(4,[(0,1,2)]),(1,[(1,2,3)]),(0,[(1,2,3)]),(4,[(1,1,2)]),(2,[]),(1,[(0,2,4)]),(0,[(0,2,4)]),(4,[(0,1,3)]),(3,[(0,1,3)]),(1,[(1,2,4)]),(0,[(1,2,4)]),(4,[(1,1,3)]),(1,[(0,3,4)]),(0,[(0,3,4)]),(4,[(0,2,3)]),(3,[(0,2,3)]),(1,[(1,3,4)]),(0,[(1,3,4)]),(4,[(1,2,3)]),(1,[(0,2,3),(1,2,3)]),(0,[(0,2,3),(1,2,3)]),(4,[(0,1,2),(1,1,2)]),(1,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(1,3,5)]),(4,[(0,1,3),(1,2,4)]),(1,[(1,2,4),(0,1,5)]),(1,[(1,2,4),(0,3,5)]),(0,[(1,2,4),(0,3,5)]),(4,[(1,1,3),(0,2,4)]),(1,[(0,3,4),(1,2,5)]),(0,[(0,3,4),(1,2,5)]),(4,[(0,2,3),(1,1,4)]),(1,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(0,2,5)]),(0,[(1,3,4),(0,2,5)]),(4,[(1,2,3),(0,1,4)])]
def b16_t : Tabs := (b16_C.map (mkCut false b16_Z),[(29,27),(38,37),(30,28),(38,35),(29,15),(40,35),(29,23),(48,35),(38,15),(38,23),(29,28),(40,27),(48,27),(40,37),(48,37),(40,28),(30,23),(30,15)],[(30,37,28,38,23,40),(38,28,37,30,15,40),(38,28,37,30,15,48),(38,28,37,30,23,40),(29,35,27,38,37,40),(30,37,28,38,15,29)],[[]])
theorem b16_W : TabsP false b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b16_D8 : List StD := [
([w0,w1,w2,w3,w67,w147],[[0,1],[0,1],[0,1],[0,1],[0,1],[2,440,3],[2,441],[2,441],[2,442],[3,443],[3,443],[3,440],[444,445,446,447,514],[448,446,445,514],[449,444,447,514]])]
noncomputable def b16_D7 : List StD := [
([w0,w1,w2,w72,w3,w67,w147],[[441,4],[443,4,450],[4,450],[445,450,4],[447,450,4],[448,450,5],[440,442,6],[4,441],[445,442,441],[447,442,441],[4,442],[6,443],[6,443],[6,443],[6,440],[],[],[451,502,514],[503,514],[448,445,504],[449,447,503]]),
([w0,w1,w2,w3,w67,w73,w147],[[441,450,7],[443,450,8],[8,450],[8,450],[8,450],[448,450,7],[440,442,9],[446,442,441],[444,442,441],[442,441,2,10],[451,442,441],[9,443],[9,443],[9,443],[9,440],[503,514],[],[448,446,503],[],[449,444,505],[448,502,514]]),
([w0,w1,w2,w228,w3,w67,w147],[[441,450,11],[443,450,12],[12,11],[12,450],[447,450,12],[448,450,11],[440,442,13],[442,2,10,14],[446,442,441],[444,442,441],[14,442],[13,440],[13,443],[13,443],[13,440],[],[504,444,514],[],[504,444,447],[448,504],[449,444,447]]),
([w0,w1,w2,w3,w67,w147,w268],[[441,450,15],[443,450,16],[445,450,16],[447,450,16],[448,450,15],[16,450],[440,442,17],[445,442,441],[444,442,441],[451,442,441],[503,10,442],[17,443],[17,443],[17,440],[17,503,514],[503,444,445],[448,504],[],[451,444,447],[503,444,514],[]]),
([w0,w1,w2,w3,w152,w67,w147],[[441,450,18],[443,450,19],[445,450,19],[19,18],[19,450],[448,450,18],[440,442,20],[446,442,441],[442,2,10,21],[444,442,441],[451,442,441],[20,443],[20,440],[20,443],[20,440],[503,446,514],[503,444,445],[448,446,445],[],[],[449,502]]),
([w0,w1,w2,w3,w67,w147,w153],[[441,450,22],[443,450,23],[445,450,23],[447,450,23],[449,450,22],[23,450],[440,442,24],[446,442,441],[447,442,441],[451,442,441],[502,10,442],[24,443],[24,443],[24,440],[24,502,514],[505,446,445],[452,446,445],[502,446,503,514],[449,502],[],[]])]
noncomputable def b16_D6 : List StD := [
([w0,w1,w2,w3,w67,w147,w251],[[441],[443],[445],[447],[451],[450,0],[440],[445],[447],[451],[442,10],[453],[454],[455],[440,514],[445,506],[452],[502],[451],[447,503],[]]),
([w0,w1,w2,w72,w73,w147],[[441,450,25],[443,450,26],[26,450],[445,450,26],[448,450,25],[440,442,27],[444,442,441],[445,442,441],[451,442,441],[27,443],[453,440,443],[455,440,443],[],[451,506],[448,445,507]]),
([w0,w1,w2,w3,w67,w269,w147],[[441],[443],[456],[457],[450,1],[448],[440],[446],[444],[442,2],[442,448],[446,443],[444,443],[440,3],[440,448],[444,507],[446,502],[448],[503],[449],[]]),
([w0,w1,w2,w3,w253,w147],[[441,450,28],[443,450,29],[456,450,29],[457,450,29],[448,450,28],[440,442,30],[446,442,441],[444,442,441],[451,442,441],[30,443],[454,440,443],[455,440,443],[503,444,447],[448,446,503],[449,444,447]]),
([w0,w1,w270,w3,w67,w147],[[441,450,31],[443,450,17],[445,450,17],[457,450,17],[448,450,31],[440,503],[445,442,441],[444,442,441],[451,442,441],[17],[454,440,443],[17],[503,444,445],[448,504],[451,444,447]]),
([w0,w1,w2,w3,w271,w147],[[441,450,32],[443,450,33],[445,450,33],[457,450,33],[448,450,32],[440,442,34],[445,442,441],[444,442,441],[451,442,441],[453,440,443],[454,440,443],[455,440,443],[503,444,445],[448,504],[451,444,447]]),
([w0,w1,w2,w67,w256,w147],[[441,450,35],[443,450,36],[457,450,36],[456,450,36],[448,450,35],[440,442,37],[444,442,441],[446,442,441],[451,442,441],[37,443],[453,440,443],[455,440,443],[503,444,445],[449,502],[448,446,445]]),
([w0,w1,w259,w3,w67,w147],[[441,450,38],[443,450,24],[456,450,24],[447,450,24],[449,450,38],[440,502],[446,442,441],[447,442,441],[451,442,441],[453,440,443],[24],[24],[505,446,445],[452,446,445],[449,502]]),
([w0,w1,w2,w161,w67,w147],[[441,450,39],[443,450,40],[456,450,40],[447,450,40],[448,450,39],[440,442,41],[446,442,441],[447,442,441],[451,442,441],[453,440,443],[454,440,443],[455,440,443],[503,446,445],[452,446,445],[449,502]])]
noncomputable def b16_D5 : List StD := [
([w0,w1,w272,w3,w67,w147],[[441],[443],[445],[447],[451],[440],[445],[447],[451],[453],[454],[455],[506],[452],[451]])]
def b16_D4 : List StD := []
theorem b16_I4 : LevelN false b16_T 4 b16_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C5x0 : levelOK false b16_T b16_t 4 (b16_D4.map Prod.fst) ((b16_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I5 : LevelN false b16_T 5 b16_D5 := levelStep b16_B b16_W b16_I4 (chunks 16 b16_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C6x0 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I6 : LevelN false b16_T 6 b16_D6 := levelStep b16_B b16_W b16_I5 (chunks 16 b16_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x0 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I7 : LevelN false b16_T 7 b16_D7 := levelStep b16_B b16_W b16_I6 (chunks 16 b16_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C7x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x0 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I8 : LevelN false b16_T 8 b16_D8 := levelStep b16_B b16_W b16_I7 (chunks 16 b16_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C8x0
  ))
theorem b16_L : LowN false b16_R b16_T 9 := lowSearch b16_B b16_I8 (by decide +kernel)
def b17_T : Nat := 0xffffeec0f0000000ffffeec0f0000000
def b17_R : List Nat := [0, 1, 2, 3, 4, 5]
def b17_E : List (Nat × Nat × Nat) := [(0,40,41),(1,36,38),(2,24,28),(3,20,28),(4,12,28),(5,6,38)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN false b17_R b17_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b17_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b17_S1 : SliceN false b17_R b17_T (0x4444444444444444,6,[2, 3, 4, 5]) := mkSlice (w:=2) b17_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b17_S2 : SliceN false b17_R b17_T (0x2222222222222222,5,[2, 3, 4, 5]) := mkSlice (w:=1) b17_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b17_S3 : SliceN false b17_R b17_T (0x5500550055005500,4,[1, 2, 4, 5]) := mkSlice (w:=8) b17_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b17_S4 : SliceN false b17_R b17_T (0x3030303030303030,5,[0, 3, 5, 4]) := mkSlice (w:=4) b17_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b17_S5 : SliceN false b17_R b17_T (0x3300330033003300,4,[0, 2, 4, 5]) := mkSlice (w:=8) b17_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b17_S6 : SliceN false b17_R b17_T (0xffff00000000,4,[0, 2, 1, 3]) := mkSlice (w:=32) b17_B b4_B (lower_down b4_L) (by decide +kernel)
def b17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0x4444444444444444,6,[2, 3, 4, 5]),(0x2222222222222222,5,[2, 3, 4, 5]),(0x5500550055005500,4,[1, 2, 4, 5]),(0x3030303030303030,5,[0, 3, 5, 4]),(0x3300330033003300,4,[0, 2, 4, 5]),(0xffff00000000,4,[0, 2, 1, 3])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN false b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,b17_S1,b17_S2,b17_S3,b17_S4,b17_S5,b17_S6,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(2,[]),(5,[]),(6,[]),(1,[(0,0,1)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(1,[(0,0,3)]),(0,[(0,1,4)]),(0,[(0,2,3)]),(1,[(0,1,2)]),(0,[(1,2,3)]),(3,[]),(1,[(1,1,2)]),(0,[(0,2,4)]),(1,[(0,1,3)]),(0,[(0,3,4)]),(1,[(0,2,3)]),(0,[(1,3,4)]),(1,[(1,2,3)]),(0,[(1,3,4),(0,1,5)]),(1,[(1,2,3),(0,0,4)]),(0,[(1,3,4),(0,2,5)]),(1,[(1,2,3),(0,1,4)])]
def b17_t : Tabs := (b17_C.map (mkCut false b17_Z),[(41,44),(42,44),(38,37),(41,15),(41,37),(28,27),(38,35),(48,37),(48,44),(28,23),(38,15),(28,44),(38,23),(48,35),(48,27),(41,27),(42,35),(38,44),(28,15),(48,23),(41,35)],[(28,35,27,38,15,48),(42,37,44,38,35,41),(38,27,35,28,15,41),(28,35,27,38,23,41)],[[]])
theorem b17_W : TabsP false b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b17_D8 : List StD := [
([w0,w1,w2,w3,w67,w147],[[0,440],[0,440],[0,1],[0,440],[0,1],[1,441],[1,442],[1,442],[1,443,514],[444,445,446,2,514],[447,445,446,2,514],[443,445,446,2,514],[448,444,449,514],[450,449,444,514],[451,452,514]])]
noncomputable def b17_D7 : List StD := [
([w0,w168,w2,w3,w67,w147],[[1,442,2],[1,440],[1,440],[1,447,3],[1,440],[3,442],[3,441],[3,453,514],[],[2,446],[2,446],[2,445],[448,449,444,4,5],[454,5,449,502],[451,5,455]]),
([w0,w1,w24,w2,w3,w67,w147],[[442,2],[440,0,1],[446,440],[456,440,6],[453,440,7],[450,440,6],[441,6],[441,6],[6,442],[453,442,6],[443,442,2],[],[],[448,5,503],[450,5,502],[2],[447,446,2],[443,503],[448,503],[450,503],[451,452]]),
([w0,w1,w226,w2,w3,w67,w147],[[442,2],[5,0],[446,440],[449,440,8],[453,5],[450,5],[8,442],[441,8],[449,457],[453,5],[443,5],[],[5,449,4],[],[452,5],[444,446,2],[2],[443,5],[448,5],[450,5],[452,5]]),
([w0,w1,w227,w2,w3,w67,w147],[[442,2],[440,0,1],[445,440],[449,440,9],[453,440,10],[454,440,9],[441,9],[445,441],[449,457],[453,442,9],[443,442,2],[],[444,4,502],[451,503],[],[444,445,503],[447,445,5],[2],[448,449,444],[454,449,444],[451,455]]),
([w0,w1,w2,w72,w3,w67,w147],[[442,440,11],[445,440],[11,440],[456,440,12],[453,5],[450,5],[445,441],[12,442],[457,12],[453,5],[443,5],[5,2],[444,445,446],[447,5],[443,5],[],[],[455,5],[448,5],[450,5],[452,5]]),
([w0,w1,w2,w3,w67,w73,w147],[[442,4],[445,440],[449,4],[458,440,13],[13,1,4],[450,440,14],[445,441],[449,457],[458,442,15],[457,15],[443,442,4],[14,446,503],[448,445,446],[14,446,503],[443,445,446],[448,5],[],[450,449,14],[],[451,452],[450,14,514]]),
([w0,w1,w2,w228,w3,w67,w147],[[442,440,16],[445,440],[16,1,17],[449,440,17],[458,440,16],[450,440,17],[445,441],[457,17],[449,457],[458,442,17],[454,502],[502,2,445],[449,446,445,503],[447,445,446],[459,445,446],[],[451,5,504],[],[448,449,5],[450,5],[451,452]]),
([w0,w1,w2,w3,w67,w147,w268],[[442,4],[445,440],[456,14],[458,5],[450,5],[14,440,1],[445,441],[457,4],[458,5],[443,5],[14,3],[444,14],[447,5],[443,5],[14,503,514],[448,5],[450,5],[],[451,455],[14,5,514],[]]),
([w0,w1,w2,w3,w152,w67,w147],[[442,440,18],[445,440],[449,440,19],[18,440],[458,5],[450,5],[445,441],[449,457],[19,442],[458,5],[443,5],[444,445,446],[5,2],[5,458],[443,5],[5,14,514],[5,458],[450,5],[],[],[451,452]]),
([w0,w1,w2,w3,w67,w147,w153],[[442,440,20],[445,440],[449,440,21],[453,5],[452,5],[20,21],[445,441],[449,457],[453,5],[455,5],[21,3,5],[444,445,446],[447,5],[459,5],[5,503,514],[448,5],[454,5],[5,504,514],[451,452],[],[]])]
noncomputable def b17_D6 : List StD := [
([w0,w2,w3,w67,w273,w147],[[445,440],[449,440,21],[453,5],[442,440,3],[452,5],[444,445,446],[2,446],[441,445,505],[443,5],[5,449,4],[457,460],[454,5],[],[452,5],[21]]),
([w0,w1,w2,w3,w67,w269,w147],[[442],[445],[449],[458],[440,1],[450],[445],[449],[458],[457],[450,4],[449,446],[448],[445,2],[445,450],[448],[5],[450],[451],[451],[]]),
([w0,w1,w270,w3,w67,w147],[[442,4],[445,440],[456,14],[458,5],[450,5],[445,441],[457,460],[458,5],[443,5],[444,14],[447,5],[443,5],[448,5],[450,5],[451,455]]),
([w0,w1,w2,w3,w271,w147],[[442,4],[445,440],[456,14],[458,5],[450,5],[445,441],[457,460],[458,5],[443,5],[444,14],[447,5],[443,5],[448,5],[450,5],[451,455]]),
([w0,w1,w2,w67,w256,w147],[[442,4],[445,440],[458,5],[449,14],[450,5],[445,441],[458,5],[449,457],[443,5],[448,5],[444,14],[443,5],[14,460],[451,452],[450,5]]),
([w0,w1,w259,w3,w67,w147],[[442,440,22],[445,440],[449,440,23],[453,5],[452,5],[445,441],[449,457],[453,5],[443,5],[444,445,446],[447,5],[459,5],[448,5],[454,5],[451,452]]),
([w0,w1,w2,w161,w67,w147],[[442,440,24],[445,440],[449,440,25],[453,5],[450,5],[445,441],[449,457],[453,5],[455,5],[444,445,446],[447,5],[459,5],[448,5],[454,5],[451,452]])]
def b17_D5 : List StD := []
theorem b17_I5 : LevelN false b17_T 5 b17_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C6x0 : levelOK false b17_T b17_t 5 (b17_D5.map Prod.fst) ((b17_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I6 : LevelN false b17_T 6 b17_D6 := levelStep b17_B b17_W b17_I5 (chunks 16 b17_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C7x0 : levelOK false b17_T b17_t 6 (b17_D6.map Prod.fst) ((b17_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I7 : LevelN false b17_T 7 b17_D7 := levelStep b17_B b17_W b17_I6 (chunks 16 b17_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C7x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C8x0 : levelOK false b17_T b17_t 7 (b17_D7.map Prod.fst) ((b17_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I8 : LevelN false b17_T 8 b17_D8 := levelStep b17_B b17_W b17_I7 (chunks 16 b17_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C8x0
  ))
theorem b17_L : LowN false b17_R b17_T 9 := lowSearch b17_B b17_I8 (by decide +kernel)
def b18_T : Nat := 0xffecf000ffecf000ffecf000ffecf000
def b18_R : List Nat := [0, 1, 2, 3, 4]
def b18_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0x33333333,5,[0, 2, 4, 3]) := mkSlice (w:=0) b18_B b5_B b5_L (by decide +kernel)
def b18_Z : List SliceD := [(0x33333333,5,[0, 2, 4, 3])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],[[]])
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b18_D5 : List StD := [
([w0,w1,w2,w3,w67],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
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
def b19_T : Nat := 0xffa0c000ffa0c000ffa0c000ffa0c000
def b19_R : List Nat := [0, 1, 2, 3, 4]
def b19_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN true b19_R b19_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b19_B b5_B b5_L (by decide +kernel)
def b19_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN true b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b19_t : Tabs := (b19_C.map (mkCut true b19_Z),[],[],[[]])
theorem b19_W : TabsP true b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b19_D5 : List StD := [
([w0,w1,w2,w3,w67],[[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]])]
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
def b20_T : Nat := 0xeaa8ea88e8a8c888eaa8c888a8a88888
def b20_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,38,46),(4,5,21),(5,14,46),(6,14,78)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN false b20_R b20_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[5, 6, 4, 3, 1, 0]) := mkSlice (w:=4) b20_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b20_S1 : SliceN false b20_R b20_T (0xff00ff00ff00ff00ff00ff00ff00ff00,10,[4, 6, 5, 2, 1, 0]) := mkSlice (w:=8) b20_B b15_B b15_L (by decide +kernel)
theorem b20_S2 : SliceN false b20_R b20_T (0xffff0000ffff0000ffff0000ffff,9,[2, 5, 6, 3, 0, 1]) := mkSlice (w:=0) b20_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b20_S3 : SliceN false b20_R b20_T (0xffff0000ffff0000ffff0000ffff0000,9,[6, 5, 3, 1, 2, 0]) := mkSlice (w:=16) b20_B b16_B b16_L (by decide +kernel)
theorem b20_S4 : SliceN false b20_R b20_T (0xffffffff00000000ffffffff00000000,9,[6, 4, 2, 3, 1, 0]) := mkSlice (w:=32) b20_B b17_B b17_L (by decide +kernel)
theorem b20_S5 : SliceN false b20_R b20_T (0x22222222222222222222222222222222,5,[6, 3, 5, 2, 4]) := mkSlice (w:=1) b20_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b20_S6 : SliceN false b20_R b20_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[2, 6, 5, 4, 1]) := mkSlice (w:=9) b20_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b20_S7 : SliceN false b20_R b20_T (0xaaaaaaaa00000000aaaaaaaa00000000,5,[2, 6, 3, 4, 1]) := mkSlice (w:=33) b20_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b20_S8 : SliceN false b20_R b20_T (0x33003300330033003300330033003300,5,[2, 6, 5, 4, 0]) := mkSlice (w:=8) b20_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b20_S9 : SliceN false b20_R b20_T (0x33333333000000003333333300000000,5,[2, 6, 3, 4, 0]) := mkSlice (w:=32) b20_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b20_S10 : SliceN false b20_R b20_T (0xf0f00000f0f00000f0f00000f0f0,8,[5, 6, 3, 0, 1]) := mkSlice (w:=4) b20_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b20_S11 : SliceN false b20_R b20_T (0xf0f0f0f000000000f0f0f0f000000000,6,[6, 4, 3, 1, 0]) := mkSlice (w:=36) b20_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b20_S12 : SliceN false b20_R b20_T (0xf0f0f0f0f0f0f0f00000000000000000,6,[5, 4, 3, 1, 0]) := mkSlice (w:=68) b20_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b20_S13 : SliceN false b20_R b20_T (0xff00ff0000000000ff00ff00,6,[4, 6, 2, 1, 0]) := mkSlice (w:=8) b20_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b20_S14 : SliceN false b20_R b20_T (0xff00ff00ff00ff000000000000000000,6,[4, 5, 2, 1, 0]) := mkSlice (w:=72) b20_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b20_S15 : SliceN false b20_R b20_T (0xffff000000000000ffff00000000,6,[2, 6, 3, 0, 1]) := mkSlice (w:=32) b20_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b20_S16 : SliceN false b20_R b20_T (0xffff000000000000ffff0000,6,[3, 6, 1, 2, 0]) := mkSlice (w:=16) b20_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b20_S17 : SliceN false b20_R b20_T (0xffff000000000000,6,[1, 2, 3, 0]) := mkSlice (w:=48) b20_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b20_S18 : SliceN false b20_R b20_T (0xffff0000ffff0000000000000000,6,[2, 5, 3, 0, 1]) := mkSlice (w:=64) b20_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b20_S19 : SliceN false b20_R b20_T (0xffff0000ffff00000000000000000000,7,[5, 3, 1, 2, 0]) := mkSlice (w:=80) b20_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b20_S20 : SliceN false b20_R b20_T (0xffffffff0000000000000000,6,[3, 4, 2, 0, 1]) := mkSlice (w:=64) b20_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b20_S21 : SliceN false b20_R b20_T (0xffffffff000000000000000000000000,7,[4, 2, 1, 3, 0]) := mkSlice (w:=96) b20_B b13_B (lower_down b13_L) (by decide +kernel)
def b20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[5, 6, 4, 3, 1, 0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,10,[4, 6, 5, 2, 1, 0]),(0xffff0000ffff0000ffff0000ffff,9,[2, 5, 6, 3, 0, 1]),(0xffff0000ffff0000ffff0000ffff0000,9,[6, 5, 3, 1, 2, 0]),(0xffffffff00000000ffffffff00000000,9,[6, 4, 2, 3, 1, 0]),(0x22222222222222222222222222222222,5,[6, 3, 5, 2, 4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[2, 6, 5, 4, 1]),(0xaaaaaaaa00000000aaaaaaaa00000000,5,[2, 6, 3, 4, 1]),(0x33003300330033003300330033003300,5,[2, 6, 5, 4, 0]),(0x33333333000000003333333300000000,5,[2, 6, 3, 4, 0]),(0xf0f00000f0f00000f0f00000f0f0,8,[5, 6, 3, 0, 1]),(0xf0f0f0f000000000f0f0f0f000000000,6,[6, 4, 3, 1, 0]),(0xf0f0f0f0f0f0f0f00000000000000000,6,[5, 4, 3, 1, 0]),(0xff00ff0000000000ff00ff00,6,[4, 6, 2, 1, 0]),(0xff00ff00ff00ff000000000000000000,6,[4, 5, 2, 1, 0]),(0xffff000000000000ffff00000000,6,[2, 6, 3, 0, 1]),(0xffff000000000000ffff0000,6,[3, 6, 1, 2, 0]),(0xffff000000000000,6,[1, 2, 3, 0]),(0xffff0000ffff0000000000000000,6,[2, 5, 3, 0, 1]),(0xffff0000ffff00000000000000000000,7,[5, 3, 1, 2, 0]),(0xffffffff0000000000000000,6,[3, 4, 2, 0, 1]),(0xffffffff000000000000000000000000,7,[4, 2, 1, 3, 0])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN false b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,b20_S1,b20_S2,b20_S3,b20_S4,b20_S5,b20_S6,b20_S7,b20_S8,b20_S9,b20_S10,b20_S11,b20_S12,b20_S13,b20_S14,b20_S15,b20_S16,b20_S17,b20_S18,b20_S19,b20_S20,b20_S21,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,4,5)]),(1,[(0,4,5)]),(2,[(0,4,5)]),(3,[(0,3,5)]),(4,[(0,4,5)]),(17,[]),(19,[]),(0,[(1,4,5)]),(1,[(1,4,5)]),(2,[(1,4,5)]),(3,[(1,3,5)]),(4,[(1,4,5)]),(1,[(0,3,5)]),(10,[]),(4,[(0,2,5)]),(1,[(0,0,5)]),(4,[(0,1,5)]),(13,[]),(0,[(0,0,5)]),(1,[(0,2,5)]),(20,[]),(2,[(0,1,4)]),(0,[(0,1,5)]),(1,[(0,1,5)]),(12,[]),(1,[(1,1,5)]),(21,[]),(1,[(0,3,4)]),(4,[(0,2,4)]),(1,[(1,0,4)]),(0,[(0,0,4)]),(1,[(0,2,4)]),(2,[(0,1,5)]),(0,[(0,1,4)]),(1,[(0,1,4)]),(1,[(1,1,4)]),(11,[]),(1,[(0,2,3)]),(1,[(0,1,3)]),(0,[(0,0,1)]),(1,[(0,1,2)]),(5,[]),(19,[(0,2,4)]),(1,[(0,4,5),(0,3,6)]),(10,[(0,3,4)]),(9,[]),(1,[(0,4,5),(1,3,6)]),(1,[(0,4,5),(1,0,6)]),(16,[]),(17,[(0,0,3)]),(0,[(0,4,5),(0,0,6)]),(8,[]),(0,[(0,4,5),(1,0,6)]),(1,[(0,4,5),(1,2,6)]),(15,[]),(21,[(0,2,4)]),(2,[(0,4,5),(1,1,6)]),(0,[(0,4,5),(0,1,6)]),(1,[(0,4,5),(0,1,6)]),(1,[(0,4,5),(1,1,6)]),(0,[(0,4,5),(1,1,6)]),(18,[]),(2,[(0,4,5),(1,2,6)]),(19,[(1,2,4)]),(3,[(0,3,5),(1,3,5)]),(1,[(0,4,5),(1,4,5)]),(1,[(0,4,5),(0,3,5)]),(3,[(0,4,5)]),(1,[(0,4,5),(0,0,5)]),(4,[(0,4,5),(0,1,5)]),(1,[(0,4,5),(0,2,5)]),(1,[(0,4,5),(0,1,5)]),(1,[(0,4,5),(1,1,5)]),(3,[(0,3,4)]),(1,[(0,4,5),(0,3,4)]),(1,[(0,4,5),(1,0,4)]),(1,[(0,4,5),(1,1,4)]),(1,[(0,4,5),(0,2,3)]),(1,[(0,4,5),(0,1,3)]),(1,[(0,4,5),(0,1,2)]),(1,[(1,4,5),(0,3,5)]),(17,[(1,0,3)]),(10,[(1,3,4)]),(17,[(0,1,3)]),(6,[]),(7,[]),(1,[(1,4,5),(0,0,5)]),(1,[(1,4,5),(0,2,5)]),(2,[(0,2,4)]),(1,[(1,4,5),(0,1,5)]),(1,[(1,4,5),(0,3,4)]),(17,[(0,0,1)]),(1,[(1,4,5),(1,0,4)]),(1,[(1,4,5),(0,2,4)]),(1,[(1,4,5),(0,1,4)]),(2,[(0,2,5)]),(1,[(1,4,5),(1,1,4)]),(21,[(1,2,4)]),(1,[(1,4,5),(0,3,6)]),(3,[(1,3,5),(0,4,6)]),(4,[(1,4,5),(0,2,6)]),(2,[(1,4,5),(0,3,6)]),(0,[(1,4,5),(0,3,6)]),(3,[(1,3,5),(0,2,6)]),(4,[(1,4,5),(0,3,6)]),(1,[(1,4,5),(0,0,6)]),(1,[(1,4,5),(0,2,6)]),(2,[(1,4,5),(0,1,6)]),(0,[(1,4,5),(0,0,6)]),(3,[(1,3,5),(0,1,6)]),(0,[(1,4,5),(0,1,6)]),(1,[(1,4,5),(0,1,6)]),(2,[(1,4,5),(0,2,6)]),(1,[(1,4,5),(0,2,3)]),(1,[(1,4,5),(0,1,3)]),(2,[(0,1,2)]),(1,[(1,4,5),(0,1,2)]),(1,[(0,3,5),(0,4,6)]),(1,[(0,3,5),(1,4,6)]),(1,[(0,3,5),(0,2,6)]),(10,[(0,0,3)]),(1,[(0,3,5),(0,1,6)]),(10,[(0,1,3)]),(1,[(0,3,5),(1,1,6)]),(10,[(1,1,3)]),(19,[(0,3,4)]),(21,[(0,1,4)]),(1,[(0,3,5),(0,2,5)]),(1,[(0,3,5),(0,1,5)]),(1,[(0,3,5),(1,1,5)]),(1,[(0,3,5),(0,3,4)]),(4,[(0,2,5),(0,2,4)]),(1,[(0,3,5),(1,0,4)]),(1,[(0,3,5),(0,2,4)]),(10,[(0,0,4)]),(1,[(0,3,5),(0,1,4)]),(10,[(0,1,4)]),(1,[(0,3,5),(1,1,4)]),(10,[(1,1,4)]),(1,[(0,3,5),(0,1,2)]),(10,[(0,0,1)]),(1,[(0,0,5),(1,4,6)]),(4,[(0,1,5),(1,4,6)]),(1,[(0,0,5),(0,2,5)]),(20,[(0,1,3)]),(1,[(0,0,5),(0,1,5)]),(1,[(0,0,5),(1,1,5)]),(21,[(0,0,4)]),(1,[(0,0,5),(0,2,4)]),(1,[(0,0,5),(0,1,4)]),(1,[(0,0,5),(1,1,4)]),(1,[(0,0,5),(0,1,2)]),(1,[(0,2,5),(1,4,6)]),(2,[(0,1,4),(1,5,6)]),(1,[(0,2,5),(0,3,4)]),(1,[(0,2,5),(1,0,4)]),(0,[(0,0,5),(0,0,4)]),(1,[(0,1,5),(1,4,6)]),(1,[(0,1,5),(1,1,5)]),(1,[(0,1,5),(0,3,4)]),(1,[(1,1,5),(0,3,4)]),(21,[(0,1,2)]),(1,[(1,1,5),(0,4,6)]),(1,[(1,1,5),(0,3,6)]),(1,[(0,3,4),(1,5,6)]),(1,[(0,3,4),(1,0,6)]),(19,[(0,2,3)]),(1,[(0,3,4),(1,1,6)]),(1,[(0,3,4),(1,0,4)]),(1,[(0,3,4),(1,1,4)]),(1,[(0,3,4),(0,1,2)]),(1,[(1,0,4),(0,5,6)]),(1,[(1,0,4),(0,2,4)]),(1,[(1,0,4),(0,2,3)]),(0,[(0,0,4),(1,5,6)]),(2,[(0,1,5),(1,4,6)]),(1,[(0,2,4),(1,5,6)]),(0,[(0,0,4),(1,1,6)]),(1,[(0,2,4),(1,1,6)]),(0,[(0,1,4),(1,5,6)]),(1,[(0,1,4),(1,5,6)]),(1,[(0,1,4),(1,1,4)]),(1,[(1,1,4),(0,5,6)]),(1,[(1,1,4),(0,1,3)]),(1,[(1,1,4),(0,3,6)]),(10,[(1,0,3)]),(17,[(1,1,3)]),(1,[(0,2,3),(1,5,6)]),(1,[(0,2,3),(1,4,6)]),(10,[(1,0,4)]),(17,[(1,0,1)]),(1,[(0,1,3),(1,5,6)]),(1,[(0,1,3),(1,4,6)]),(14,[]),(1,[(0,4,5),(0,3,6),(1,0,7)]),(1,[(0,4,5),(0,3,6),(1,2,7)]),(3,[(0,3,5),(0,4,6)]),(1,[(0,4,5),(1,3,6),(1,0,6)]),(19,[(0,2,4),(1,3,5)]),(17,[(0,0,3),(1,1,4)]),(3,[(0,3,5),(1,4,6)]),(1,[(0,4,5),(1,3,6),(1,2,6)]),(21,[(0,2,4),(1,1,5)]),(10,[(0,3,4),(1,0,5)]),(1,[(0,4,5),(1,3,6),(1,1,6)]),(10,[(0,3,4),(1,1,5)]),(1,[(0,4,5),(1,3,6),(1,0,4)]),(1,[(0,4,5),(1,0,6),(1,2,6)]),(1,[(0,4,5),(1,0,6),(1,1,6)]),(1,[(0,4,5),(1,0,6),(0,5,7)]),(3,[(0,3,5),(0,3,4)]),(13,[(0,0,4)]),(0,[(0,4,5),(1,0,6),(1,1,6)]),(1,[(0,4,5),(1,2,6),(1,1,6)]),(1,[(0,4,5),(1,2,6),(0,0,5)]),(1,[(0,4,5),(1,2,6),(1,0,4)]),(21,[(1,0,2)]),(1,[(0,4,5),(1,1,6),(0,0,5)]),(1,[(0,4,5),(1,1,6),(1,0,4)]),(1,[(0,4,5),(1,1,6),(1,4,5)]),(1,[(0,4,5),(1,1,6),(0,3,5)]),(1,[(0,4,5),(1,4,5),(1,0,4)]),(19,[(1,2,4),(0,3,5)]),(3,[(0,3,5),(1,3,5),(0,4,7)]),(1,[(0,4,5),(1,4,5),(0,3,7)]),(19,[(1,2,4),(0,1,5)]),(3,[(0,3,5),(1,3,5),(0,2,7)]),(1,[(0,4,5),(1,4,5),(0,2,7)]),(1,[(0,4,5),(1,4,5),(0,1,7)]),(1,[(0,4,5),(0,3,5),(0,3,4)]),(1,[(0,4,5),(0,0,5),(1,4,7)]),(4,[(0,4,5),(0,1,5),(1,4,7)]),(10,[(0,3,4),(0,0,3)]),(1,[(0,4,5),(0,0,5),(0,2,5)]),(10,[(0,3,4),(0,1,3)]),(1,[(0,4,5),(0,0,5),(0,1,5)]),(1,[(1,4,5),(0,3,5),(0,3,6)]),(17,[(1,0,3),(0,1,4)]),(17,[(1,0,3),(0,2,4)]),(10,[(1,3,4),(0,2,5)]),(1,[(1,4,5),(0,3,5),(0,2,6)]),(10,[(1,3,4),(0,0,5)]),(1,[(1,4,5),(0,3,5),(0,1,6)]),(10,[(1,3,4),(0,1,5)]),(1,[(1,4,5),(0,0,5),(1,4,7)]),(1,[(1,4,5),(0,0,5),(0,3,6)]),(1,[(1,4,5),(0,0,5),(0,2,6)]),(1,[(1,4,5),(0,0,5),(0,1,6)]),(1,[(1,4,5),(0,2,5),(0,3,6)]),(1,[(1,4,5),(0,1,5),(0,3,6)]),(1,[(1,4,5),(0,3,4),(0,3,6)]),(1,[(1,4,5),(0,3,4),(0,2,6)]),(1,[(1,4,5),(0,3,4),(0,1,6)]),(1,[(1,4,5),(1,0,4),(0,5,7)]),(1,[(1,4,5),(1,0,4),(0,3,6)]),(1,[(1,4,5),(1,0,4),(0,2,6)]),(20,[(1,1,4)]),(1,[(1,4,5),(1,0,4),(0,1,6)]),(1,[(1,4,5),(0,2,4),(1,1,7)]),(1,[(1,4,5),(0,2,4),(0,3,6)]),(1,[(1,4,5),(0,1,4),(0,3,6)]),(1,[(1,4,5),(1,1,4),(0,3,6)]),(21,[(1,2,4),(0,1,5)]),(21,[(1,2,4),(0,3,5)]),(1,[(1,4,5),(0,3,6),(0,2,6)]),(1,[(1,4,5),(0,3,6),(0,1,6)]),(3,[(1,3,5),(0,4,6),(0,2,6)]),(1,[(1,4,5),(0,3,6),(0,0,6)]),(3,[(1,3,5),(0,4,6),(0,1,6)]),(1,[(1,4,5),(0,3,6),(0,2,3)]),(1,[(1,4,5),(0,3,6),(0,1,3)]),(1,[(1,4,5),(0,3,6),(1,4,7)]),(1,[(1,4,5),(0,3,6),(0,2,7)]),(1,[(1,4,5),(0,3,6),(0,1,7)]),(1,[(1,4,5),(0,3,6),(1,1,7)]),(1,[(1,4,5),(0,3,6),(0,1,2)]),(2,[(1,4,5),(0,3,6),(0,1,7)]),(2,[(1,4,5),(0,3,6),(0,2,7)]),(2,[(1,4,5),(0,3,6),(0,1,6)]),(0,[(1,4,5),(0,3,6),(0,0,6)]),(3,[(1,3,5),(0,2,6),(0,1,6)]),(2,[(1,4,5),(0,3,6),(0,2,6)]),(0,[(1,4,5),(0,3,6),(0,1,6)]),(3,[(1,3,5),(0,2,6),(0,1,7)]),(0,[(1,4,5),(0,3,6),(0,1,7)]),(1,[(1,4,5),(0,0,6),(0,2,6)]),(1,[(1,4,5),(0,0,6),(0,1,6)]),(1,[(1,4,5),(0,2,6),(0,1,6)]),(2,[(1,4,5),(0,1,6),(0,2,6)]),(0,[(1,4,5),(0,0,6),(0,1,6)]),(1,[(0,3,5),(0,4,6),(1,1,7)]),(1,[(0,3,5),(1,4,6),(1,0,4)]),(3,[(0,4,5),(1,3,6)]),(17,[(0,1,3),(1,0,4)]),(19,[(0,3,4),(1,2,5)]),(1,[(0,3,5),(1,4,6),(0,3,4)]),(1,[(0,3,5),(1,4,6),(0,3,7)]),(10,[(0,0,3),(1,4,5)]),(3,[(0,4,5),(0,3,4)]),(1,[(0,3,5),(0,3,4),(1,0,7)]),(1,[(0,3,5),(0,3,4),(1,0,4)]),(1,[(0,3,5),(1,0,4),(0,5,7)]),(10,[(0,0,4),(1,3,5)]),(4,[(0,2,5),(1,4,6)]),(1,[(0,3,5),(0,2,4),(1,6,7)]),(1,[(0,3,5),(0,2,4),(1,1,7)]),(10,[(0,0,4),(1,1,5)]),(10,[(0,1,4),(1,3,5)]),(1,[(0,3,5),(0,1,4),(1,6,7)]),(1,[(0,3,5),(1,1,4),(0,6,7)]),(10,[(1,1,4),(0,3,5)]),(1,[(0,3,5),(1,1,4),(0,3,7)]),(1,[(0,0,5),(1,4,6),(0,5,7)]),(1,[(0,0,5),(1,4,6),(0,2,5)]),(1,[(0,0,5),(1,4,6),(0,1,5)]),(1,[(0,0,5),(1,4,6),(1,1,5)]),(21,[(0,0,4),(1,2,5)]),(1,[(0,0,5),(1,4,6),(0,2,4)]),(1,[(0,0,5),(1,4,6),(0,1,4)]),(1,[(0,0,5),(1,4,6),(1,1,4)]),(1,[(0,0,5),(1,4,6),(0,3,7)]),(4,[(0,1,5),(1,4,6),(0,2,7)]),(1,[(0,0,5),(1,4,6),(0,2,7)]),(1,[(0,0,5),(1,4,6),(0,1,7)]),(1,[(0,0,5),(1,4,6),(1,1,7)]),(1,[(0,0,5),(1,4,6),(0,1,2)]),(1,[(0,0,5),(0,2,5),(1,4,7)]),(2,[(0,1,4),(0,1,5)]),(2,[(0,2,4),(1,5,6)]),(10,[(0,1,3),(1,4,5)]),(1,[(0,0,5),(0,1,5),(1,4,7)]),(10,[(0,1,3),(1,1,3)]),(1,[(0,0,5),(1,1,5),(0,4,7)]),(1,[(0,0,5),(0,2,4),(1,6,7)]),(1,[(0,0,5),(0,2,4),(1,1,7)]),(1,[(0,0,5),(0,1,4),(1,6,7)]),(1,[(0,0,5),(0,1,4),(1,1,4)]),(1,[(0,0,5),(1,1,4),(0,5,7)]),(16,[(0,0,2)]),(13,[(1,0,3)]),(1,[(0,2,5),(1,4,6),(0,3,7)]),(2,[(0,1,4),(1,5,6),(0,3,7)]),(0,[(0,0,5),(1,4,6),(0,3,7)]),(0,[(0,0,5),(1,4,6),(0,0,7)]),(1,[(0,2,5),(1,4,6),(0,1,7)]),(1,[(0,2,5),(0,3,4),(1,6,7)]),(1,[(0,2,5),(1,0,4),(0,5,7)]),(12,[(0,0,4)]),(1,[(0,1,5),(1,4,6),(1,1,5)]),(1,[(0,1,5),(1,4,6),(0,3,7)]),(1,[(0,1,5),(1,1,5),(0,4,7)]),(1,[(0,1,5),(1,1,5),(0,3,7)]),(1,[(0,1,5),(0,3,4),(1,6,7)]),(1,[(1,1,5),(0,3,4),(0,3,6)]),(3,[(0,3,4),(0,5,6)]),(1,[(0,3,4),(1,5,6),(1,0,6)]),(3,[(0,3,4),(1,5,6)]),(1,[(0,3,4),(1,5,6),(0,2,7)]),(1,[(0,3,4),(1,5,6),(0,1,7)]),(1,[(0,3,4),(1,5,6),(1,0,4)]),(1,[(0,3,4),(1,0,6),(0,5,7)]),(1,[(0,3,4),(1,0,4),(0,5,7)]),(1,[(1,0,4),(0,5,6),(0,3,7)]),(1,[(1,0,4),(0,5,6),(0,2,7)]),(1,[(1,0,4),(0,5,6),(1,1,7)]),(1,[(1,0,4),(0,5,6),(0,2,4)]),(1,[(1,0,4),(0,5,6),(0,2,3)]),(1,[(1,0,4),(0,2,4),(1,5,7)]),(1,[(1,0,4),(0,2,3),(1,5,7)]),(1,[(1,0,4),(0,2,3),(1,4,7)]),(1,[(0,2,4),(1,5,6),(0,3,7)]),(10,[(0,0,4),(0,3,5)]),(1,[(0,1,4),(1,5,6),(1,1,4)]),(1,[(0,1,4),(1,5,6),(0,3,7)]),(1,[(0,1,4),(1,1,4),(0,5,7)]),(1,[(1,1,4),(0,5,6),(0,1,3)]),(1,[(0,2,3),(1,4,6),(0,5,7)]),(10,[(1,0,4),(0,3,5)]),(1,[(0,1,3),(1,4,6),(0,5,7)]),(1,[(0,4,5),(1,2,6),(0,0,5),(1,4,8)]),(1,[(0,4,5),(1,1,6),(0,0,5),(1,4,8)]),(1,[(0,4,5),(1,1,6),(1,4,5),(0,3,8)]),(1,[(0,4,5),(1,1,6),(1,4,5),(0,7,8)]),(1,[(0,4,5),(1,4,5),(1,0,4),(0,3,7)]),(1,[(0,4,5),(0,0,5),(1,4,7),(0,3,8)]),(1,[(1,4,5),(0,0,5),(1,4,7),(0,3,6)]),(1,[(1,4,5),(0,0,5),(1,4,7),(0,2,6)]),(1,[(1,4,5),(0,0,5),(1,4,7),(0,1,6)]),(10,[(1,3,4),(0,2,5),(0,0,6)]),(1,[(1,4,5),(1,0,4),(0,5,7),(0,3,6)]),(1,[(1,4,5),(1,0,4),(0,5,7),(0,2,6)]),(1,[(1,4,5),(1,0,4),(0,3,6),(0,2,6)]),(1,[(1,4,5),(1,0,4),(0,3,6),(0,1,6)]),(1,[(1,4,5),(1,0,4),(0,3,6),(1,4,8)]),(10,[(1,3,4),(0,2,5),(0,0,5)]),(10,[(1,3,4),(0,2,5),(0,1,5)]),(10,[(1,3,4),(0,2,5),(0,1,6)]),(10,[(1,3,4),(0,0,5),(0,1,5)]),(1,[(1,4,5),(1,0,4),(0,2,6),(0,1,6)]),(1,[(1,4,5),(0,2,4),(1,1,7),(0,3,6)]),(2,[(1,4,5),(0,3,6),(0,1,7),(0,2,7)]),(5,[(0,1,2)]),(1,[(1,4,5),(0,1,6),(0,2,6)]),(0,[(1,4,5),(0,3,6),(0,0,7),(0,1,7)]),(1,[(0,3,5),(1,4,6),(0,3,4),(1,0,4)]),(1,[(0,3,5),(1,4,6),(1,0,4),(0,3,7)]),(1,[(0,3,5),(0,3,4),(1,0,7),(1,6,7)]),(1,[(0,0,5),(1,4,6),(0,5,7),(1,1,8)]),(1,[(0,0,5),(1,4,6),(0,5,7),(0,3,7)]),(1,[(0,0,5),(1,4,6),(1,1,5),(0,4,8)]),(1,[(0,0,5),(1,4,6),(0,2,4),(1,1,8)]),(1,[(0,0,5),(1,4,6),(0,3,7),(0,2,7)]),(1,[(0,0,5),(1,4,6),(0,3,7),(1,1,7)]),(21,[(0,0,4),(1,2,5),(0,1,6)]),(1,[(0,0,5),(1,4,6),(0,2,7),(1,1,8)]),(1,[(0,0,5),(1,4,6),(1,1,7),(0,3,8)]),(10,[(1,1,4),(0,2,5)]),(10,[(1,1,4),(0,0,5)]),(1,[(0,0,5),(1,4,6),(1,1,7),(0,2,8)]),(10,[(0,0,3),(1,4,5),(0,2,6)]),(1,[(0,0,5),(0,2,4),(1,6,7),(1,1,8)]),(1,[(0,0,5),(0,1,4),(1,6,7),(1,1,4)]),(1,[(0,0,5),(0,1,4),(1,1,4),(0,5,8)]),(16,[(1,1,4)]),(1,[(0,2,5),(1,0,4),(0,5,7),(1,1,8)]),(1,[(0,1,5),(1,4,6),(1,1,5),(0,4,8)]),(3,[(0,3,4),(1,5,6),(0,2,7)]),(1,[(0,3,4),(1,5,6),(1,0,4),(0,5,8)]),(1,[(1,0,4),(0,5,6),(0,3,7),(1,1,7)]),(10,[(1,3,4),(0,2,5),(0,0,6),(0,1,6)]),(1,[(0,0,5),(1,4,6),(0,5,7),(1,1,8),(0,3,7)]),(1,[(0,0,5),(1,4,6),(0,3,7),(0,2,7),(1,1,9)]),(1,[(0,0,5),(1,4,6),(0,3,7),(1,1,7),(0,2,9)]),(12,[(0,1,4),(1,3,5)]),(10,[(0,0,4),(1,1,5),(0,2,6)])]
def b20_t : Tabs := (b20_C.map (mkCut false b20_Z),[(21,30),(46,45),(3,30),(21,89),(46,122),(46,118),(21,45),(3,118),(46,30),(57,89),(78,30),(105,45),(3,45),(57,113),(3,89),(57,45),(21,113),(78,118),(21,77),(57,124),(105,122),(21,118),(46,124),(78,124),(105,101),(105,77),(78,122),(3,122),(78,77),(3,77),(21,101),(105,89),(3,113),(57,122),(105,113),(105,124),(21,124)],[(3,124,118,21,77,46),(21,122,30,57,89,46),(78,45,77,46,30,105),(57,101,45,21,113,105),(57,77,45,21,89,105),(21,122,30,3,89,46),(46,113,122,21,118,57),(105,30,77,46,45,78),(21,122,30,3,89,78),(105,30,122,3,45,78),(46,113,45,3,118,57),(3,124,118,21,89,46)],[[]])
theorem b20_W : TabsP false b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def b20_D11 : List StD := [
([w0,w1,w2,w3,w67,w147,w164],[[440,441,514],[442,443,444,0,514],[442,1,445],[442,446,2,3,514],[447,448,449,4,514],[447,450,451,514],[452,443,444,0,514],[1,453],[454,446,2,3,514],[452,448,449,4,514],[454,450,451,514],[1,453],[444,0,2,455],[456,0,449,514],[443,451,0,514],[1,445],[1,457],[1,445],[446,448,2,3],[450,458,2,3],[449,4,450,514]])]
noncomputable def b20_D10 : List StD := [
([w4,w0,w1,w2,w3,w67,w147,w164],[[],[],[443,0,5,514],[6,445],[446,3,2,7,8,514],[448,4,9,514],[450,10,11,514],[440,441,514],[459,443,444,5,514],[6,445],[460,446,7,8,514],[461,448,449,9,514],[461,450,451,514],[443,441,444,5,514],[6,453],[462,446,7,8,514],[463,448,449,9,514],[462,450,451,514],[6,453],[444,455,5,7],[456,5,449,514],[443,451,5,514],[6,445],[6,457],[6,445],[446,448,7,8],[458,450,7,8],[449,9,450,514]]),
([w0,w1,w5,w2,w3,w67,w147,w164],[[440,441,514],[],[442,443,444,12,514],[442,13,445],[442,446,14,15,514],[447,448,449,16,514],[447,450,451,514],[],[452,443,444,12,514],[13,453],[454,446,14,15,514],[452,448,449,16,514],[454,450,451,514],[443,12,514],[13,514],[446,2,15,14,514],[448,16,514],[450,10,11,514],[13,453],[444,455,12,14],[456,12,449,514],[443,451,12,514],[13,445],[13,457],[13,445],[446,448,14,15],[458,450,14,15],[449,16,450,514]]),
([w8,w0,w1,w2,w3,w67,w147,w164],[[],[452,514],[],[464,17],[455,18],[465,4,19,514],[451,10,11,514],[441,460,514],[0],[17,445],[18,446],[447,448,449,19,514],[447,450,451,514],[0,452,514],[17,453],[18,454,514],[452,448,449,19,514],[454,450,451,514],[0,453,17],[0,444],[0,466],[0,444],[17,445],[17,457],[17,445],[18,446],[18,458],[449,19,450,514]]),
([w68,w0,w1,w2,w3,w147,w164],[[],[2,454,514],[2,446],[2,446],[2,446],[2,458],[441,460,514],[18,444],[442,20,445],[447,448,449,21,514],[447,450,451,514],[18,443],[20,453],[452,448,449,21,514],[454,450,451,514],[20,453],[18,443],[18,443],[20,457],[20,445],[449,21,450,514]]),
([w165,w0,w1,w2,w3,w67,w147,w164],[[],[452,22,514],[456,0,22,23,514],[24,445],[446,10,2,22],[],[450,451,10,11,25],[440,441,514],[442,443,444,23,514],[24,445],[442,446,10,26,514],[4],[447,450,451,10,25],[452,443,444,23,514],[24,453],[454,446,26,10,514],[4,452,514],[454,450,451,10,25],[24,453],[444,455,23,26],[4,443,514],[443,451,23,10],[24,445],[24,457],[24,445],[4,448],[458,450,10],[4,448]]),
([w274,w0,w1,w2,w3,w67,w147,w164],[[],[10,454,514],[10,0],[10,1],[10,458],[10,449],[],[440,441,514],[442,443,444,27,514],[442,28,445],[10,442,514],[10,448],[447,10,514],[452,443,444,27,514],[28,453],[10,446],[10,449],[10,450],[28,453],[10,455],[10,449],[10,450],[28,445],[28,457],[28,445],[10,446],[10,458],[10,449]]),
([w0,w1,w2,w3,w67,w147,w164,w275],[[461,441,514],[447,443,444,29,514],[467,30,445],[11,447,514],[447,31,448],[447,10,514],[],[452,443,444,29,514],[30,453],[11,446],[31,449],[11,451],[11,441,514],[30,453],[11,455],[31,449],[11,451],[11,444,514],[30,445],[30,457],[30,445],[30,445],[11,446],[11,458],[11,446,2],[11,448,31],[11,448,31],[]]),
([w0,w16,w1,w2,w3,w67,w147,w164],[[442,514],[440,452,514],[0,442,514],[442,32,445],[18,446],[447,448,449,33,514],[447,450,451,514],[],[],[32,453],[18,3,514],[448,449,33,514],[450,451,10,11,514],[0],[32,453],[18,454,514],[452,448,449,33,514],[454,450,451,514],[0,443],[0,455,18],[0,443],[0,443],[32,445],[32,457],[32,445],[18,446],[18,458],[449,33,450,514]]),
([w0,w1,w2,w3,w167,w147,w164],[[440,454,462,514],[442,443,444,18,514],[442,34,445],[3,460,514],[447,448,449,10,514],[447,450,451,10,11],[454,444,18,443,514],[34,453],[],[463,448,449,10,514],[454,450,451,10,11],[34,453],[3,455],[456,465,18,514],[443,451,18,10],[34,464],[34,457],[34,445],[3,446],[3,446],[449,10,450,451]]),
([w0,w168,w1,w2,w3,w67,w147,w164],[[447,22,514],[440,468,514],[442,443,444,35,514],[442,36,445],[442,446,10,37,514],[4,442,514],[447,450,451,10,25],[],[466,35,22,514],[36,453],[446,37,3,10,514],[],[450,10,31,514],[452,443,444,35,514],[36,453],[454,446,37,10,514],[4],[454,450,451,10,25],[36,453],[444,455,35,37],[4,449],[443,451,35,10],[36,445],[36,457],[36,445],[4,465],[458,450,10],[4,449]]),
([w0,w276,w1,w2,w3,w67,w147,w164],[[10,447,514],[440,441,514],[442,443,444,38,514],[442,39,445],[10,442,514],[10,448],[10,451],[],[10,0],[39,445],[10,446,3],[10,448,4],[],[452,443,444,38,514],[39,453],[10,446],[10,449],[454,10,514],[39,453],[10,455],[10,449],[10,451],[39,445],[39,457],[39,445],[10,446],[10,458],[10,449]]),
([w0,w1,w2,w3,w67,w147,w164,w277],[[440,468,514],[442,443,444,29,514],[442,40,445],[11,442,514],[31,448],[11,450],[11,440,514],[469,443,444,29,514],[40,453],[11,446],[31,449],[469,10,514],[],[40,453],[11,455],[31,449],[11,443,514],[11,443,514],[40,445],[40,457],[40,445],[40,453],[11,446],[11,458],[11,458],[11,450],[11,449,31],[]]),
([w0,w1,w227,w2,w3,w67,w147,w164],[[440,441,514],[447,22,41,514],[0,466],[442,42,445],[18,446],[4,442,514],[447,450,451,10,25],[452,41,22,514],[0,443],[42,453],[18,454,514],[4,449],[469,450,451,10,25],[],[42,453],[18,446],[],[451,10,31],[0,443],[0,466],[0],[0,443],[42,445],[42,457],[42,445],[4,465],[18,458],[4,449]]),
([w0,w1,w278,w2,w3,w67,w147,w164],[[440,441,514],[10,447,514],[0,444],[442,43,445],[18,446],[10,448],[10,451],[10,469,514],[0,443],[43,453],[18,10],[10,449],[10,469,514],[],[43,445],[18,458],[10,465],[],[0,443],[0,444],[0,443],[0],[43,445],[43,457],[43,445],[18,446],[18,458],[10,449]]),
([w0,w1,w2,w3,w67,w279,w147,w164],[[440,441,514],[442,443,444,44,514],[442,45,445],[10,442,514],[10,31],[4,448],[10,31],[452,443,444,44,514],[45,453],[10,446],[10,31],[4,449],[10,450],[45,453],[10,455],[10,0],[4,449],[10,450],[45,445],[45,445],[45,457],[45,445],[10,470],[4,448],[10,458],[],[],[4]])]
noncomputable def b20_D9 : List StD := [
([w280,w4,w0,w1,w2,w3,w67,w147,w164],[[],[],[],[],[445,6,46],[46,8],[46,9],[46,47,514],[],[],[5],[46,48],[46,49,514],[46,50,514],[46,502,514],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[5,443],[48,453],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,48],[445,48],[446,448],[458,450],[449,50]]),
([w280,w0,w1,w2,w3,w67,w147,w164],[[],[],[],[48,445],[49,3,514],[448,4,50,22,514],[450,11,502,10,514],[440,441,46],[5,444],[48,445],[49,446],[447,46,448,502],[447,46,450,502],[5,443],[48,453],[49,454,514],[452,46,448,50],[469,46,450,502],[5,443],[5,444],[5,443],[5,443],[48,445],[48,457],[48,445],[49,446],[49,458],[449,50,450,502]]),
([w4,w0,w1,w281,w3,w67,w147,w164],[[],[],[],[445,51],[49,514],[448,50,41,514],[450,46,29,503,514],[440,441,46],[5,444],[51,445],[49,446],[461,46,448,504],[461,46,450,503],[5,443],[51,453],[49,462,514],[463,46,448,50],[462,46,450,503],[5,443],[5,444],[5,443],[5,443],[51,445],[51,457],[51,445],[49,446],[49,458],[449,50,450,503]]),
([w4,w0,w1,w2,w3,w172,w147,w164],[[],[],[443,49,46,514],[445,52],[],[448,50,10,53,514],[450,11,46,10,47,514],[440,441,46],[459,46,444,504],[52,445],[8,460,514],[461,46,448,504],[461,46,450,54],[443,441,444,46,49,514],[52,453],[8,446],[463,46,448,50],[462,46,450,47],[52,453],[8,455],[456,465,504],[443,451,49,54],[52,445],[52,457],[52,445],[8,446],[8,446],[449,50,450,54]]),
([w282,w4,w0,w1,w2,w3,w67,w147,w164],[[],[],[],[46,5],[46,6],[46,8],[],[46,47,514],[],[],[46,55,514],[46,22],[46,53],[9],[46,25],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[46,441],[46,441],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,448,56],[445,56],[446,448],[458,450],[449,9]]),
([w282,w0,w1,w2,w3,w67,w147,w164],[[],[],[22,0],[22,445,1],[22,3],[],[22,11],[440,441,46],[442,46,444,504],[22,445],[53,442,514],[9,448],[25,450],[452,46,444,55],[22,453],[53,446],[9,449],[25,451],[22,453],[53,455],[9,449],[25,451],[22,445],[9,53],[22,445],[9,448],[53,446],[9,448]]),
([w4,w0,w1,w2,w3,w67,w173,w164],[[],[],[443,46,41,57,514],[445,56,58],[446,10,46,54,59,514],[],[450,54,31,60,514],[440,441,46],[459,46,444,504],[58,445],[460,46,61,514],[9,448],[461,46,450,54],[443,441,444,57,46,514],[58,453],[462,46,54,514],[9,449],[462,46,450,60],[58,453],[444,455,57,61],[9,449],[443,451,57,54],[58,445],[58,457],[58,445],[9,448],[458,450,54],[9,448]]),
([w283,w4,w0,w1,w2,w3,w67,w147,w164],[[],[],[],[46,5],[46,6],[46,8],[46,9],[],[],[],[46,62,514],[46,56,63],[46,10],[46,10],[46,54,514],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[46,441],[63,453],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,63],[445,63],[446,448],[458,450],[449,50]]),
([w4,w0,w1,w2,w3,w67,w147,w164,w175],[[],[],[503,29,443],[445,64],[47,446],[60,448],[46,54,514],[],[440,441],[459,443,444],[440,445,453],[460,446,505],[461,448,449],[461,46,503],[461,46,503],[505,443,441],[64,453],[462,446,47],[463,448,449],[462,46,47],[462,46,47],[443,464],[444,455],[456,465],[443,503],[443,503],[446,445],[457,64],[445,64],[445,64],[446,448],[458,47],[458,47],[449,60],[449,60],[]]),
([w4,w0,w1,w2,w3,w67,w147,w175],[[],[],[443,46,29,65,514],[64,445],[446,11,46,47,66,514],[448,50,31,25,514],[],[440,441,46],[459,46,444,504],[64,445],[460,46,67,514],[461,46,448,504],[461,46,450,503],[443,441,444,65,46,514],[64,453],[462,46,47,514],[463,46,448,50],[462,46,450,47],[64,453],[444,455,65,67],[456,465,504],[443,451,503],[64,445],[64,457],[64,445],[446,448,67,50],[458,450,47],[449,50,450,60]]),
([w0,w1,w2,w3,w67,w147,w175],[[440,441,64,514],[447,443,444,65,514],[64,445],[11,447,514],[31,448],[11,450],[469,443,444,65,514],[64,453],[11,446],[31,449],[11,451],[64,453],[11,455],[31,449],[11,451],[64,445],[64,457],[64,445],[11,446],[11,458],[11,450]]),
([w4,w0,w1,w5,w2,w3,w67,w147,w164],[[],[],[],[46,12],[46,13],[46,15],[46,16],[46,68,514],[],[],[46,460],[440,46],[460,46],[461,46],[461,46],[],[46,441],[46,441],[46,69,514],[46,441],[46,468],[46,504,514],[46,70,514],[46,7],[46,503,514],[46,54,514],[443,464],[444,455],[456,465],[443,451],[446,445],[457,70],[445,70],[446,448],[458,450],[449,450,451]]),
([w4,w8,w0,w1,w2,w3,w67,w147,w164],[[5],[],[],[5,444],[445,17,71],[49,504,72],[504,448,19],[504,450,29,514],[],[441,504],[],[464,71],[455,49],[465,9,503],[451,54,47],[441,460],[5],[71,445],[460,446,49],[504,448,449],[459,450,451],[5,46,514],[71,453],[462,505],[463,448,449],[462,450,451],[464,71],[444,455],[466,465],[444,451],[446,445],[457,71],[445,71],[446,448],[458,450],[449,450,451]]),
([w4,w68,w0,w1,w2,w3,w147,w164],[[7,3,514],[],[],[49,443],[445,20,73],[448,21,46,74,514],[450,505,10,66,514],[],[7,514],[7,446],[73,445],[7,446],[7,458],[441,460,46],[49,444],[73,445],[448,449,74,504,514],[450,451,505,460,514],[49,443],[73,453],[463,46,448,74],[462,46,450,505],[73,453],[49,443],[49,443],[73,457],[73,445],[449,74,450,505]]),
([w4,w165,w0,w1,w2,w3,w67,w147,w164],[[9],[],[],[504,443,23],[445,24,75],[504,446,53],[9,448],[504,25,450],[],[441,503],[456,5,503],[75,445],[446,7,8],[],[450,451,54,47],[440,441],[504,440,444],[440,445,453],[504,440,514],[9],[461,450,451],[504,443,441],[75,453],[462,505],[463,448,46],[462,450,451],[443,464],[444,455],[456,504],[443,451],[446,445],[457,75],[445,75],[446,448],[458,450],[9,448]]),
([w4,w274,w0,w1,w2,w3,w67,w147,w164],[[54,11,503],[],[],[503,27,443],[445,28,76],[54,446],[54,448],[54,11,503],[],[468,503],[443,5,54],[453,76],[458,54],[449,54],[],[440,441],[459,443,444],[440,445,453],[54,505,514],[461,448,449],[461,46],[505,443,441],[76,453],[462,446,54],[463,448,449],[462,450,46],[443,464],[444,455],[456,465],[443,450,54],[446,445],[457,76],[445,76],[446,448],[458,450],[449,54]]),
([w4,w0,w1,w2,w3,w67,w147,w164,w275],[[],[],[46,29],[46,30],[46,10],[46,10],[46,29],[],[461,441],[459,46],[46,461],[460,46],[461,46],[461,46],[],[46,441],[46,441],[462,46],[463,46],[462,46],[441,46],[443,464],[444,455],[456,465],[443,451],[444,505],[446,445],[457,448,77],[445,77],[445,77],[446,448],[458,47],[46,7],[449,60],[46,448,60],[]]),
([w4,w0,w16,w1,w2,w3,w67,w147,w164],[[],[5],[],[5,443],[46,32],[46,49,78],[46,33],[46,29,514],[440,46],[440,46],[459,46],[440,46],[460,46],[461,46],[461,46],[],[],[46,6],[46,8],[46,9],[46,450,47],[5],[46,445,56],[46,49,514],[46,448,50],[46,450,505],[443,464],[455,49],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w4,w0,w16,w2,w3,w67,w147,w164],[[],[5],[5,443],[452,46,56,79],[49,454,514],[452,46,50,514],[469,46,505,514],[440,441,46],[5,459,514],[79,445],[49,446],[461,46,448,504],[461,46,450,505],[],[79,453],[49,462,514],[463,46,448,50],[462,46,450,505],[5,443],[5,455,49],[5,443],[5,443],[79,445],[79,457],[79,445],[49,446],[49,458],[449,50,450,505]]),
([w4,w0,w1,w2,w3,w167,w147,w164],[[],[],[443,18,46,49,514],[445,34,56,80],[],[448,50,10,53,514],[450,54,11,47,514],[440,46,514],[459,46,444,505],[80,445],[8,460,514],[461,46,448,505],[461,46,450,54],[443,444,49,46,514],[80,453],[],[463,46,448,50],[462,46,450,47],[80,453],[8,455],[456,465,505],[443,451,49,54],[80,464],[80,457],[80,445],[8,446],[8,446],[449,50,450,54]]),
([w4,w0,w168,w1,w2,w3,w67,w147,w164],[[],[9],[],[46,35],[46,36],[46,53],[9,449],[46,25],[461,46],[440,468],[459,46],[440,46],[460,46],[461,46],[461,46],[],[466,5,46],[457,56],[46,8],[],[46,47,514],[46,468],[46,468],[463,46],[9],[46,468],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,471],[458,450],[449,9]]),
([w4,w0,w276,w1,w2,w3,w67,w147,w164],[[],[46,10,11],[],[46,38],[46,39],[46,10],[46,10],[46,11],[461,46],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[],[444,5,46],[445,56],[46,8],[46,9],[],[46,441],[46,441],[462,46],[46,441],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,54],[449,50]]),
([w4,w0,w1,w2,w3,w67,w147,w164,w277],[[],[],[503,29,443],[445,40,81],[47,446],[60,448],[47,450],[],[440,468],[459,443,444],[440,445,453],[460,505],[461,448,449],[461,450,46],[440,503],[505,443,444],[81,453],[462,446,47],[463,448,449],[462,46],[],[443,464],[444,455],[456,465],[443,503],[443,505],[446,445],[457,81],[445,81],[453,81],[446,448],[458,450],[458,47],[449,60],[449,60],[]]),
([w4,w0,w1,w227,w2,w3,w67,w147,w164],[[],[],[504,41,22],[5,443],[445,42,82],[49,53,504],[9,449],[504,25,450],[440,441],[461,46,503],[459,443,466],[440,445,453],[460,446,49],[461,504],[461,450,451],[463,46,503],[5,443],[82,453],[462,505],[463,449,9],[462,450,451],[],[457,82],[446,49],[],[451,54,47],[443,464],[455,466],[5],[443,451],[446,445],[457,82],[445,82],[446,471],[458,450],[449,9]]),
([w4,w0,w1,w278,w2,w3,w67,w147,w164],[[],[],[54,29,503],[5,443],[445,43,83],[49,54],[54,448],[54,29,503],[440,441],[461,46,54],[459,443,444],[440,445,453],[460,446,49],[461,448,449],[461,451,54],[462,503],[5,443],[83,453],[462,446,54],[463,448,449],[462,503],[],[445,83],[458,49],[465,54],[],[443,464],[444,455],[456,465],[5],[446,445],[457,83],[445,83],[446,448],[458,49],[449,54]]),
([w4,w0,w1,w2,w3,w67,w279,w147,w164],[[],[],[503,44,443],[445,45,84],[54,446],[54,60],[9,448],[54,60],[440,441],[459,443,444],[440,445,453],[460,505],[461,46,54],[461,448,449],[461,450,60],[505,443,441],[84,453],[462,446,54],[462,46,60],[463,448,449],[462,450,50],[443,464],[444,455],[456,5,54],[456,448,449],[443,450,54],[446,445],[445,84],[457,84],[445,84],[470,54],[446,448],[458,450],[],[],[9]]),
([w8,w0,w1,w5,w2,w3,w67,w147,w164],[[],[452,12,46],[],[],[464,13,85],[455,14,15],[465,16,503],[451,68,86],[441,460],[],[12],[442,445,453],[442,446,87],[447,448,449],[447,450,451],[],[452,444,46],[452,445,453],[454,505],[452,448,449],[469,450,451],[12,504,514],[85,504,514],[87,446],[504,448,514],[504,450,88,514],[464,85],[444,455],[466,465],[444,451],[446,445],[457,85],[445,85],[446,448],[458,450],[449,450,451]]),
([w68,w0,w1,w5,w2,w3,w147,w164],[[],[14,454,514],[],[14,446],[14,446],[14,446],[14,458],[441,460,46],[],[87,444],[442,46,445,89],[447,46,448,90],[447,46,450,505],[],[87,443],[452,46,445,89],[452,46,448,90],[469,46,450,505],[87,514],[445,89,20,91,514],[448,90,21,514],[450,505,10,66,514],[91,453],[87,443],[87,443],[91,457],[91,445],[449,90,450,505]]),
([w165,w0,w1,w5,w2,w3,w67,w147,w164],[[],[452,16,46],[],[456,12,503],[90,445,92],[446,14,15],[],[90,450,86],[440,441],[],[442,90],[442,90],[442,90],[16],[447,90],[],[452,443,444],[452,445,453],[454,505],[452,448,46],[469,450,451],[90,504,514],[92,90,514],[90,26],[16,90,22],[90,10],[443,464],[444,455],[456,504],[443,451],[446,445],[457,92],[445,92],[446,448],[458,450],[16,448]]),
([w274,w0,w1,w5,w2,w3,w67,w147,w164],[[],[469,503],[],[443,12,86],[453,13,86],[458,86],[449,86],[],[440,441],[],[442,443,444],[442,445,453],[442,505],[447,448,449],[447,46],[],[452,443,444],[452,445,453],[454,446,86],[452,448,449],[469,450,46],[505,443,514],[503,445,514],[86,503,93],[86,503,514],[86,450],[443,464],[444,455],[456,465],[443,450,86],[446,445],[457,448,94],[445,94],[446,448],[458,450],[449,86]]),
([w0,w1,w5,w2,w3,w67,w147,w164,w275],[[461,441],[],[447,46],[467,46],[447,46],[447,46],[447,46],[],[],[452,46],[452,46],[454,46],[452,46],[469,46],[441,46],[46,505,514],[46,89,514],[46,66],[46,25],[46,10],[46,29,10],[443,464],[444,455],[456,465],[443,451],[444,505],[446,445],[457,89],[445,89],[445,89],[446,448],[458,68],[46,14],[449,90],[46,448,90],[]]),
([w0,w16,w1,w5,w2,w3,w67,w147,w164],[[442,46],[440,46],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[],[46,13],[46,15],[46,16],[46,450,68],[],[12],[452,46],[454,46],[452,46],[469,46],[12,46,514],[46,95,514],[46,18],[46,505,514],[46,96,514],[443,464],[455,87],[456,465],[443,451],[446,445],[457,95],[445,95],[446,448],[458,450],[449,450,451]]),
([w0,w1,w5,w2,w3,w167,w147,w164],[[440,46,514],[],[442,46,444,505],[442,46,445,97],[15,460,514],[447,46,448,505],[447,46,450,86],[],[454,444,46,87],[97,453],[],[472,46,448,86],[454,46,450,68],[443,87,505,514],[97,514],[15,2,514],[448,86,53,503,514],[450,10,68,86,514],[97,453],[15,455],[456,465,505],[443,451,87,86],[97,464],[97,457],[97,445],[15,446],[15,446],[449,86,450,451]]),
([w0,w168,w1,w5,w2,w3,w67,w147,w164],[[447,46],[440,468],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[466,12,46],[457,13,46],[46,15],[],[46,68,514],[],[452,46],[452,46],[454,46],[16],[469,46],[46,505,514],[46,98,514],[46,37],[16,46,22],[46,10],[443,464],[444,455],[456,465],[443,451],[446,445],[457,98],[445,98],[446,471],[458,450],[449,16]]),
([w0,w276,w1,w5,w2,w3,w67,w147,w164],[[447,46],[440,441],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[444,12,46],[445,13,46],[46,15],[46,16],[],[],[452,46],[452,46],[454,46],[452,46],[469,46],[46,505,514],[46,99,514],[46,86,100],[46,86,514],[46,10],[443,464],[444,455],[456,465],[443,451],[446,445],[457,99],[445,99],[446,448],[458,86],[449,86]]),
([w0,w1,w5,w2,w3,w67,w147,w164,w277],[[440,468],[],[442,443,444],[442,445,453],[442,505],[447,448,449],[447,450,46],[440,503],[],[469,443,444],[469,445,453],[454,446,68],[472,448,449],[469,46],[],[505,443,514],[503,445,514],[68,66,503],[503,448,25],[68,10,503],[68,10,503],[443,464],[444,455],[456,465],[443,503],[443,505],[446,445],[457,448,101],[445,101],[453,101],[446,448],[458,450],[458,68],[449,450,68],[449,16,102],[]]),
([w0,w1,w177,w5,w2,w3,w67,w147,w164],[[440,441],[12],[],[442,504],[442,445,453],[442,446,87],[447,448,449],[447,450,451],[12],[],[452,12,46],[452,445,453],[454,505],[452,448,449],[469,450,451],[],[],[464,13,103],[455,87],[465,504],[451,86,68],[12],[103,504,514],[87,446],[504,448,514],[505,450,514],[464,103],[455,87],[465,504],[451,503],[446,445],[457,103],[445,103],[446,448],[458,450],[449,450,451]]),
([w0,w1,w177,w5,w3,w67,w147,w164],[[440,441,46],[442,46,444,504],[],[103,445],[442,46,87,514],[447,46,448,90],[447,46,450,503],[452,46,444,504],[],[103,453],[454,46,104,514],[452,46,448,90],[469,46,450,503],[],[103,453],[444,455,104,87],[456,465,504],[443,451,503],[103,514],[446,104,87,514],[448,90,105,514],[450,503,514],[103,445],[103,457],[103,445],[446,448,104,87],[458,450,104,87],[449,105,450,503]]),
([w0,w1,w177,w2,w3,w67,w147,w164],[[440,441,504],[12],[12,442,514],[103,445],[87,446],[447,504,448,449],[447,505,450,451],[12],[12,452,514],[103,453],[87,454,514],[452,505,448,449],[469,505,450,451],[],[103,453],[87,446],[465,105,22,504],[451,505,29,10],[12,453,103],[12,455,87],[12,449,514],[12,451,514],[103,445],[103,457],[103,445],[87,446],[87,458],[449,105,450,505]]),
([w0,w1,w177,w3,w67,w147,w164],[[440,441,103,514],[442,443,444,514],[103,445],[442,446,104,87,514],[447,448,449,105,514],[447,450,451,514],[452,443,444,514],[103,453],[454,446,104,87,514],[452,448,449,105,514],[469,450,451,514],[103,453],[444,455,104,87],[456,465,105,514],[443,451,514],[103,445],[103,457],[103,445],[446,448,104,87],[458,450,104,87],[449,105,450,514]]),
([w0,w1,w178,w5,w2,w67,w147,w164],[[440,441,46],[13],[],[442,46,444,504],[442,46,106,514],[447,46,448,90],[447,46,450,503],[13],[],[452,46,444,107],[454,46,108,514],[452,46,448,90],[469,46,450,503],[],[443,464,504],[446,445,106,108],[457,89,503,514],[445,89,503,514],[443,107,504,514],[446,106,108,514],[448,90,109,514],[450,503,514],[444,455,107,106],[456,465,504],[443,451,503],[446,448,106,108],[458,450,106,108],[449,109,450,503]]),
([w0,w1,w178,w2,w67,w147,w164],[[440,441,13,514],[13],[442,443,444,107,514],[442,446,106,108,514],[447,448,449,109,514],[447,450,451,514],[13],[452,443,444,107,514],[454,446,106,108,514],[452,448,449,109,514],[469,450,451,514],[443,464,107,514],[446,445,106,108],[457,448,109,514],[445,450,514],[444,455,107,106],[456,465,107,514],[443,451,107,514],[446,448,106,108],[458,450,106,108],[449,109,450,514]]),
([w0,w1,w284,w5,w2,w3,w147,w164],[[440,441,46],[14,446],[],[87,444],[442,46,445,89],[447,46,448,90],[447,46,450,503],[14,454,514],[],[87,443],[452,46,445,89],[452,46,448,90],[469,46,450,503],[],[14,446],[14,446],[14,446],[14,458],[87,514],[445,89,110,514],[448,90,59,514],[450,503,66,514],[110,453],[87,443],[87,443],[110,457],[110,445],[449,90,450,503]]),
([w0,w1,w180,w5,w2,w3,w67,w147,w164],[[440,441],[16],[],[442,90],[442,90],[442,90],[447,90],[447,90],[16],[],[452,443,444],[452,445,453],[454,503],[452,16,46],[469,450,451],[],[456,504],[457,13,111],[446,14,15],[],[90,450,86],[90,504,514],[111,90,514],[90,112,514],[16],[90,86,514],[443,464],[444,455],[456,504],[443,451],[446,445],[457,111],[445,111],[446,112,16],[458,450],[16,450,503]]),
([w0,w1,w180,w5,w2,w3,w67,w164],[[440,441,46],[447,46,448,90],[],[442,46,444,504],[111,445],[442,46,112,514],[447,46,450,503],[452,46,448,90],[],[452,46,444,113],[111,453],[454,46,114,514],[469,46,450,503],[],[456,465,504],[111,457],[446,448,112,114],[449,90,450,503],[443,113,504,514],[111,514],[446,112,114,514],[450,503,25,514],[111,453],[444,455,113,112],[443,451,503],[111,445],[111,445],[458,450,112,114]]),
([w0,w1,w180,w2,w3,w67,w147,w164],[[440,441,503],[16],[442,90,444,504],[111,445],[53,442,514],[16,22],[25,450],[16],[452,505,443,444],[111,453],[53,446],[16,22],[25,451],[22,0],[111,457],[22,3],[],[22,11],[111,453],[53,455],[16,22],[25,451],[111,445],[111,457],[111,445],[16,22],[53,446],[16,22]]),
([w0,w1,w180,w2,w3,w67,w164],[[440,441,111,514],[447,448,449,22,514],[442,443,444,113,514],[111,445],[442,446,112,114,514],[447,450,451,25,514],[452,448,449,22,514],[452,443,444,113,514],[111,453],[454,446,112,114,514],[469,450,451,25,514],[456,465,113,22],[111,457],[446,448,53],[449,22,451,25],[111,453],[444,455,113,112],[443,451,113,514],[111,445],[111,445],[458,450,112,114]]),
([w0,w1,w182,w5,w2,w3,w67,w147,w164],[[440,441],[447,46,86],[],[442,443,444],[442,445,453],[442,505],[447,448,449],[447,46,86],[469,503],[],[452,443,444],[452,445,453],[454,446,86],[452,448,449],[469,503],[],[443,12,86],[445,13,86],[458,86],[449,86],[],[505,443,514],[503,445,514],[86,503,514],[86,503,514],[46,86,514],[443,464],[444,455],[456,465],[443,86,115],[446,445],[457,448,116],[445,116],[446,448],[458,86],[449,86]]),
([w0,w1,w182,w5,w2,w3,w67,w147],[[440,441,46],[447,46,450,86],[],[442,46,444,504],[116,445],[442,46,117,514],[447,46,448,90],[469,46,450,503],[],[452,46,444,115],[116,453],[454,46,86,514],[452,46,448,90],[],[443,451,115,86],[116,445],[458,450,86],[449,90,450,86],[443,115,504,514],[116,514],[446,117,86,514],[448,90,10,514],[116,453],[444,455,115,117],[456,465,504],[116,445],[116,457],[446,448,86]]),
([w0,w1,w182,w2,w3,w67,w147],[[440,441,116,514],[10,451],[442,443,444,115,514],[116,445],[10,442,514],[10,448],[10,450],[452,443,444,115,514],[116,453],[10,446],[10,449],[10,450],[116,445],[10,458],[10,449],[116,453],[10,455],[10,449],[116,445],[116,457],[10,446]]),
([w0,w1,w5,w2,w3,w67,w147,w164,w285],[[440,441],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[452,46],[452,46],[454,46],[452,46],[469,46],[],[46,504,514],[46,89,514],[46,66],[46,25],[46,86,514],[],[443,464],[444,455],[456,465],[443,451],[46,504,514],[446,445],[457,89],[445,89],[46,89,514],[446,448],[458,450],[46,14],[449,90],[46,90,514],[]]),
([w0,w1,w5,w227,w2,w3,w67,w147,w164],[[440,441],[],[447,46,503],[442,443,466],[442,445,453],[442,446,87],[447,504],[447,450,451],[],[452,46,503],[452,443,466],[452,445,453],[454,505],[452,449,16],[469,450,451],[504,41,22],[12,504,514],[504,445,514],[87,446],[16,22,504],[504,10,450],[],[457,13,118],[446,87],[],[451,86,68],[443,464],[455,466],[12],[443,451],[446,445],[457,118],[445,118],[446,471],[458,450],[449,16]]),
([w0,w1,w5,w278,w2,w3,w67,w147,w164],[[440,441],[],[447,46,86],[442,443,444],[442,445,453],[442,446,87],[447,448,449],[447,451,86],[],[469,503],[452,443,444],[452,445,453],[454,446,86],[452,448,449],[469,503],[86,46,29],[12,503,514],[503,445,514],[87,446],[86,503,514],[86,451],[],[445,13,86],[458,87],[465,86],[],[443,464],[444,455],[456,465],[12],[446,445],[457,448,119],[445,119],[446,448],[458,87],[449,86]]),
([w0,w1,w5,w2,w3,w67,w279,w147,w164],[[440,441],[],[442,443,444],[442,445,453],[442,505],[447,46,86],[447,448,449],[447,450,90],[],[452,443,444],[452,445,453],[454,446,86],[472,46,102],[452,448,449],[469,450,86],[505,443,514],[503,445,514],[86,503,120],[86,102],[16,22,503],[86,450],[443,464],[444,455],[456,12,86],[456,448,449],[443,450,86],[446,445],[445,13,86],[457,448,121],[445,121],[470,86],[446,448],[458,450],[],[],[16]]),
([w280,w8,w0,w1,w2,w3,w67,w147,w164],[[],[],[],[],[445,17,122],[49,72,504],[504,448,19],[504,450,29,514],[],[452,504],[],[464,122],[455,49],[465,502],[451,502],[441,460],[5],[442,445,453],[442,446,49],[447,448,449],[447,450,451],[452,444,46],[452,445,453],[454,505],[452,448,449],[469,450,451],[464,122],[444,455],[466,465],[444,451],[446,445],[457,122],[445,122],[446,448],[458,450],[449,450,451]]),
([w8,w0,w1,w217,w2,w3,w67,w147,w164],[[],[452,504],[],[],[464,123],[455,87],[465,504],[451,505],[441,460],[12],[12],[442,445,453],[442,446,87],[447,448,449],[447,450,451],[],[452,505],[452,445,453],[87,505,514],[452,448,449],[469,450,451],[12,504,514],[464,123],[455,87],[465,504],[451,29,88],[464,123],[444,455],[466,465],[444,451],[446,445],[457,123],[445,123],[446,448],[458,450],[449,450,451]]),
([w0,w1,w217,w2,w3,w67,w147,w164],[[440,441,504],[12],[12,444],[123,445],[87,446],[447,504,448,449],[447,505,450,451],[],[12,452,514],[123,453],[87,514],[452,505,448,449],[469,505,450,451],[12,514],[123,453],[87,446],[465,504,4,22],[451,505,29,10],[12,453,123],[12,444],[12,466],[12,444],[123,445],[123,457],[123,445],[87,446],[87,458],[449,505,450,451]]),
([w286,w8,w0,w1,w2,w3,w67,w147,w164],[[],[],[452,505],[],[464,17,124],[446,72,18],[],[451,29,88],[],[452,504],[],[464,124],[455,53,125],[19],[451,88,25],[441,460],[23],[442,445,453],[442,446,125],[447,448,449],[447,450,451],[452,505],[452,445,453],[454,505],[452,448,449],[469,450,451],[464,124],[444,455],[466,465],[444,451],[446,445],[457,124],[445,124],[446,448],[458,450],[449,19]]),
([w286,w0,w1,w2,w3,w67,w147,w164],[[],[22,452,514],[],[124,445],[125,446],[],[22,11],[440,441,503],[23,444],[124,445],[125,446],[19,448],[25,450],[23,443],[124,453],[125,53],[19,449],[25,451],[23,443],[23,444],[23,443],[23,443],[124,445],[124,457],[124,445],[19,448],[125,458],[19,448]]),
([w287,w8,w0,w1,w2,w3,w67,w147,w164],[[],[],[469,505],[],[464,17,88],[458,88],[465,88],[],[],[452,504],[],[464,126],[455,88],[465,88],[451,29],[441,460],[27],[442,445,453],[442,446,127],[447,448,449],[447,450,451],[452,505],[452,445,453],[454,446,88],[452,448,449],[469,450,451],[464,126],[444,455],[466,465],[444,451],[446,445],[457,126],[445,126],[446,448],[458,450],[449,88]]),
([w8,w0,w1,w2,w3,w67,w147,w164,w288],[[],[452,505],[],[464,128],[455,88,66],[465,88,25],[451,29],[],[441,460],[29],[442,445,453],[442,446,129],[447,448,449],[447,505],[129],[452,505],[452,445,453],[454,446,130],[452,448,449],[469,451,29],[452,505],[464,128],[444,455],[466,465],[444,451],[444,129],[446,445],[457,128],[445,128],[445,128],[446,448],[458,129],[455,129],[449,451,131],[449,131],[]]),
([w8,w165,w0,w1,w2,w3,w67,w147,w164],[[23],[],[452,504],[],[464,24,132],[455,125],[19,448],[451,10,25],[],[452,505],[23,444],[132,445],[446,125],[],[450,451,29,88],[441,504],[23],[442,445,453],[442,446,125],[19],[447,450,451],[452,505],[452,445,453],[454,505],[452,505],[469,450,451],[464,132],[444,455],[466,23],[444,451],[446,445],[457,132],[445,132],[446,448],[458,450],[19,448]]),
([w8,w274,w0,w1,w2,w3,w67,w147,w164],[[27],[],[452,505],[],[464,28,133],[455,127],[465,88],[88,11,505],[],[469,505],[27,444],[453,133],[458,127],[449,88],[],[441,473],[27],[442,445,453],[442,446,127],[447,448,449],[447,505],[452,505],[452,445,453],[454,446,88],[452,448,449],[469,450,88],[464,133],[444,455],[466,465],[444,27],[446,445],[457,133],[445,133],[446,448],[458,450],[449,88]]),
([w8,w0,w1,w2,w3,w67,w147,w164,w275],[[],[452,505],[],[464,30,134],[455,129],[465,131],[451,29],[],[441,473],[129],[467,445,453],[447,446,129],[447,448,449],[447,505],[],[452,444,46],[452,445,453],[454,446,130],[452,448,449],[469,451,29],[441,505],[464,134],[444,455],[466,465],[444,451],[444,129],[446,445],[457,134],[445,134],[445,134],[446,448],[458,129],[129,446],[449,131],[29,448,131],[]]),
([w8,w0,w16,w1,w3,w67,w147,w164],[[],[443,505,444,514],[452,46,505,514],[443,464,135],[18,446],[456,465,505],[443,451,505],[442,46,444,514],[473,46,452,514],[135,445],[18,446],[447,46,448,505],[447,46,450,505],[],[135,453],[18,444,514],[466,46,448,136],[444,46,450,505],[135,453],[18,454,514],[452,46,448,136],[469,46,450,505],[135,445],[135,457],[135,445],[18,446],[18,458],[449,136,450,505]]),
([w8,w0,w1,w2,w3,w167,w147,w164],[[],[454,505,514],[],[464,137],[72,455],[465,88,53,505],[451,88,130],[473,505,454,462],[18],[137,445],[72,460,514],[447,505,448,449],[447,450,451,88,130],[18,454,514],[137,453],[],[472,505,448,449],[454,450,451,88,130],[137,453],[72,455],[18,466],[18,444],[137,464],[137,457],[137,445],[72,446],[72,446],[449,88,450,451]]),
([w8,w0,w168,w1,w2,w3,w67,w147,w164],[[],[505,22,514],[452,505],[],[464,36,138],[455,37,53],[465,19],[451,10,25],[447,504],[473,468],[35],[442,445,453],[442,446,139],[447,505],[447,450,451],[],[466,35],[457,138],[139,72,505],[],[505,450,514],[452,444,46],[452,445,453],[454,505],[19],[469,450,451],[464,138],[444,455],[466,465],[444,451],[446,445],[457,138],[445,138],[446,471],[458,450],[449,19]]),
([w8,w0,w276,w1,w2,w3,w67,w147,w164],[[],[88,505,514],[452,505],[],[464,39,140],[455,88],[465,88],[451,88],[447,505],[441,473],[38],[442,445,453],[442,446,141],[447,448,449],[447,451,88],[],[444,38],[445,140],[141,72,88],[88,448,19],[],[452,444,46],[452,445,453],[454,446,88],[452,448,449],[469,505],[464,140],[444,455],[466,465],[444,451],[446,445],[457,140],[445,140],[446,448],[458,141],[449,88]]),
([w8,w0,w1,w2,w3,w67,w147,w164,w277],[[],[469,505],[],[464,40,142],[455,130],[465,131],[29,450],[29,504,514],[473,468],[29],[442,445,453],[442,446,143],[447,448,449],[447,450,29],[473,505],[469,505],[469,445,453],[454,446,130],[472,448,449],[469,505],[],[464,142],[444,455],[466,465],[444,143],[143,29,514],[446,445],[457,142],[445,142],[453,142],[446,448],[458,450],[458,143],[449,131],[449,131],[]]),
([w8,w0,w1,w2,w3,w67,w279,w147,w164],[[],[452,505],[],[464,45,144],[455,88],[88,131],[19,448],[88,131],[441,473],[44],[442,445,453],[442,446,145],[447,88,131],[447,448,449],[447,450,131],[452,505],[452,445,453],[454,446,88],[472,88,131],[452,448,449],[469,450,88],[464,144],[444,455],[444,44],[466,44],[444,44],[446,445],[445,144],[457,144],[445,144],[470,145],[446,448],[458,450],[],[],[19]]),
([w0,w1,w289,w2,w3,w147,w164],[[440,454,514],[460,446,3,514],[18,444],[442,445,453,146],[447,448,449,147,514],[447,450,451,514],[],[18,443],[146,453],[472,448,449,147,514],[454,450,451,514],[18,455,514],[146,464],[446,471,147,514],[458,450,451,514],[146,453],[18,443],[18,443],[146,457],[146,445],[449,147,450,514]]),
([w68,w165,w0,w1,w2,w3,w147,w164],[[21],[],[26,454,514],[26,446],[26,446],[26,446],[26,458],[],[452,90,53,514],[125,443],[445,453,148],[],[450,451,10,90,66],[441,504,442,514],[125,444],[148,445],[21],[447,90,450,10],[125,443],[148,453],[21,452,514],[469,450,451,10,149],[148,453],[21,443,125],[125,443],[148,457],[148,445],[21,448]]),
([w68,w274,w0,w1,w2,w3,w147,w164],[[93,458],[],[93,454,514],[93,446],[93,446],[93,446],[93,458],[],[10,469,514],[127,443],[10,20],[10,449],[],[441,505,442,514],[127,444],[442,445,453,150],[10,448],[447,10,514],[127,443],[150,453],[10,449],[10,450],[150,453],[127,443],[127,443],[150,457],[150,445],[10,449]]),
([w68,w0,w1,w2,w3,w147,w164,w275],[[],[129,454,514],[129,455],[129,446],[129,446],[129,458],[],[441,460,46],[129,444],[467,46,445,89],[447,46,448,90],[447,10,514],[],[129,443],[452,46,445,89],[452,46,448,90],[66,451],[66,441,514],[129,443],[129,443],[129,443],[129,444],[457,89,149,151],[151,445],[151,445],[66,448,152],[66,448,152],[]]),
([w68,w0,w168,w1,w2,w3,w147,w164],[[],[37,514],[37,454,514],[37,446],[37,446],[37,446],[37,458],[447,46,514],[468,460,46],[139,444],[442,46,445,153],[21,442,514],[447,46,450,10],[],[139,443],[153,453],[],[450,10,152,514],[139,443],[153,453],[21],[469,46,450,149],[153,453],[21,449],[139,443],[153,457],[153,445],[21,449]]),
([w68,w0,w276,w1,w2,w3,w147,w164],[[],[100,10,514],[100,454,514],[100,446],[100,446],[100,446],[100,458],[10,447,514],[441,460,46],[141,444],[442,46,445,154],[10,448],[10,451],[],[141,443],[154,445],[10,448,21],[],[141,443],[154,453],[10,449],[469,10,514],[154,453],[141,443],[141,443],[154,457],[154,445],[10,449]]),
([w68,w0,w1,w2,w3,w147,w164,w277],[[],[143,454,514],[143,455],[143,446],[143,446],[143,458],[143,458],[468,460,505],[143,444],[442,445,453,155],[152,448],[66,450],[66,514],[143,443],[155,453],[152,449],[469,10,514],[],[155,453],[143,443],[143,443],[143,443],[155,457],[155,445],[155,453],[66,450],[66,449,152],[]]),
([w68,w0,w1,w2,w3,w279,w147,w164],[[],[120,454,514],[120,446],[120,446],[120,470],[120,446],[120,458],[441,460,505],[145,444],[442,445,453,156],[10,152],[21,448],[10,152],[145,443],[156,453],[10,152],[21,449],[10,450],[156,453],[145,443],[21,449],[145,443],[156,445],[156,457],[156,445],[],[],[21]]),
([w165,w0,w1,w188,w2,w3,w67,w147,w164],[[],[22],[],[456,90,22],[90,53],[446,53],[],[90,22],[440,441],[16],[442,90],[442,90],[442,90],[16],[447,90],[],[452,443,444],[452,445,453],[472,446,53],[452,448,22],[472,450,451],[456,505],[90,22,514],[446,53],[16,22],[90,10],[443,464],[444,455],[456,448,22],[443,451],[446,445],[457,22],[445,22],[446,448],[458,450],[16,448]]),
([w0,w1,w188,w2,w3,w67,w147,w164],[[440,441,503],[16],[442,90,444,505],[442,90,445,157],[442,90,158,514],[16,448],[447,90,450,86],[],[452,505,443,444],[157,453],[472,446,158,53,514],[16,452,514],[472,450,451,86,25],[456,505,0,514],[157,514],[446,158,53],[16,514],[450,10,25,86,514],[157,453],[444,455,158,53],[16,443,514],[443,451,86,25],[157,445],[157,457],[157,445],[16,448],[458,450,86],[16,448]]),
([w165,w0,w16,w1,w2,w3,w67,w147,w164],[[],[505,22,514],[452,505],[456,23],[445,453,32,159],[446,125],[],[450,451,29,96],[442,90,502],[440,504],[442,505],[442,445,453],[442,446,125],[33],[447,450,451],[],[],[159,453],[125,53,505],[33,46,22],[450,451,10,25],[23],[452,445,453],[454,505],[452,448,46],[469,450,451],[443,464],[455,125],[456,23],[443,451],[446,445],[457,159],[445,159],[446,448],[458,450],[33,448]]),
([w165,w0,w1,w2,w3,w167,w147,w164],[[],[53,472,514],[53,18],[53,34],[53,446],[],[53,11],[440,505,454,462],[442,505,443,444],[442,445,453,160],[53,514],[10],[10,451],[454,444,125,443,505],[160,453],[],[53,448],[10,450],[160,453],[53,455],[53,448],[10,450],[160,464],[160,457],[160,445],[53,446],[53,446],[53,451,10]]),
([w165,w0,w168,w1,w2,w3,w67,w164],[[],[22,448,514],[22,452,514],[22,465],[22,445,449],[22,449],[22,449],[22,447,514],[440,468,46],[442,46,444,505],[22,445],[53,442,514],[25,450],[],[22,448],[22,457],[22,448],[22,25,514],[452,46,444,161],[22,453],[53,446],[25,451],[22,453],[53,455],[25,451],[22,445],[22,445],[53,446]]),
([w165,w0,w1,w227,w2,w3,w67,w164],[[],[22,452,514],[23],[23,443],[22,445,449],[125,446],[22,449],[440,441,504],[22,447,514],[23,466],[22,445],[125,446],[25,450],[22,448],[23,443],[22,453],[125,53],[25,451],[],[22,457],[125,446],[22,451,25],[23,443],[23,466],[23,443],[125,446],[22,445],[125,458]]),
([w0,w1,w290,w2,w3,w67,w147,w164],[[440,468,503],[440,503,11,514],[442,505,443,444],[442,445,453,162],[10,442,514],[10,448],[10,447,514],[],[469,505,443,444],[162,453],[10,446],[10,449],[10,450],[443,505,0,514],[162,453],[10,446],[10,449],[10,450],[162,453],[10,455],[10,449],[10,450],[162,445],[162,457],[162,445],[10,446],[10,458],[10,449]]),
([w274,w0,w1,w2,w3,w67,w147,w275],[[],[10,469,514],[10,451],[10,451],[10,458],[10,449],[],[461,441,46],[447,46,444,505],[467,46,445,89],[10,447,514],[10,448],[],[452,46,444,29],[452,46,445,89],[10,446],[10,449],[11,441,514],[443,464,89,163],[10,455],[10,449],[11,444,514],[163,445],[163,457],[163,445],[10,446],[10,450,11],[10,448]]),
([w274,w0,w16,w1,w2,w3,w67,w147,w164],[[],[96,505,514],[469,505],[443,27],[453,32,96],[458,127],[449,96],[],[442,505],[440,505],[442,505],[442,445,453],[442,446,127],[447,448,449],[447,46],[],[],[445,453,28,164],[127,96],[96,449],[96,450],[27],[452,445,453],[454,446,96],[452,448,449],[469,450,46],[443,464],[455,127],[456,465],[443,27],[446,445],[457,164],[445,164],[446,448],[458,450],[449,96]]),
([w0,w16,w1,w2,w3,w67,w147,w164,w275],[[447,46],[461,46],[447,46],[467,46],[447,46],[447,46],[447,46],[],[],[],[46,30],[46,10],[46,10],[46,29],[46,29,514],[129],[452,46],[454,46],[452,46],[469,46],[46,452,514],[443,464],[455,129],[456,465],[443,451],[46,129,514],[446,445],[457,448,165],[445,165],[445,165],[446,448],[458,129],[46,18],[449,451,166],[46,448,166],[]]),
([w0,w291,w1,w2,w3,w67,w147,w164],[[461,46,10,514],[440,441,46],[447,46,444,505],[467,46,445,167],[11,447,514],[31,448],[11,447,514],[],[444,29,46,514],[167,445],[11,446],[31,448],[11,451],[443,441,444,46,29,514],[167,453],[11,446],[31,449],[11,451],[167,453],[11,455],[31,449],[11,451],[167,445],[167,457],[167,445],[11,446],[11,458],[11,448,31]]),
([w0,w1,w292,w2,w3,w67,w147,w164],[[461,441,505],[129],[129,444],[442,445,453,168],[129,446],[31,448],[29,442,514],[29,452,514],[129,452,514],[168,453],[129,11],[31,449],[29,451],[],[168,445],[129,446],[29,448,22],[129],[168,453],[129,444],[129,449,25],[129,444],[168,445],[168,457],[168,445],[129,446],[129,458],[29,448,31]]),
([w280,w0,w16,w1,w2,w3,w67,w147,w164],[[],[],[],[],[46,32],[46,78],[46,33],[46,29,514],[442,46],[440,46],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[46,445,56],[46,49,514],[46,448,50],[46,450,502],[5],[452,46],[454,46],[452,46],[469,46],[443,464],[455,49],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w0,w16,w1,w293,w2,w3,w67,w147,w164],[[442,46],[440,46],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[],[46,445,89],[46,87,514],[46,448,90],[46,450,505],[12],[12],[452,46],[454,46],[452,46],[469,46],[12,46,514],[46,169,514],[46,18],[46,505,514],[46,96,514],[443,464],[455,87],[456,465],[443,451],[446,445],[457,169],[445,169],[446,448],[458,450],[449,450,451]]),
([w0,w1,w293,w2,w3,w67,w147,w164],[[440,441,46],[],[12,442,514],[169,445],[87,446],[447,46,448,90],[447,46,450,505],[12],[12,443],[169,453],[87,454,514],[452,46,448,90],[469,46,450,505],[12,514],[169,514],[87,446],[448,90,4,22,514],[450,10,505,29,514],[12,443],[12,455,87],[12,443],[12,443],[169,445],[169,457],[169,445],[87,446],[87,458],[449,90,450,505]]),
([w0,w16,w1,w2,w3,w294,w147,w164],[[442,46,514],[440,46,452,514],[18,442,514],[442,46,445,170],[78,442,514],[447,46,448,505],[447,46,450,96],[],[],[170,453],[],[448,449,50,53,10],[450,451,96,11,171],[18],[170,453],[18],[452,46,448,50],[469,46,450,171],[170,453],[78,455],[18,443],[18,443],[170,464],[170,457],[170,445],[78,446],[78,446],[449,50,450,96]]),
([w0,w295,w16,w1,w2,w3,w67,w147,w164],[[447,46],[442,46],[440,46],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[],[457,56],[46,78],[],[46,29,514],[],[],[46,22],[46,53],[33],[46,25],[35],[452,46],[454,46],[452,46],[469,46],[443,464],[455,139],[456,465],[443,451],[446,445],[457,56],[445,56],[446,471],[458,450],[449,33]]),
([w0,w295,w1,w2,w3,w67,w147,w164],[[22,447,514],[440,468,46],[35,466],[22,445],[139,446],[33,22],[25,450],[],[],[22,457],[139,3,22],[],[22,11],[35,443],[22,453],[139,53],[33,449],[25,451],[35,443],[35,466],[35,443],[35,443],[139,446],[33,53],[22,445],[33,465],[139,458],[33,449]]),
([w0,w296,w16,w1,w2,w3,w67,w147,w164],[[447,46],[442,46],[440,46],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[],[445,56],[46,78],[46,33],[],[],[],[46,445,56],[46,10],[46,10],[46,29,514],[38],[452,46],[454,46],[452,46],[469,46],[443,464],[455,141],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,141],[449,50]]),
([w0,w16,w1,w2,w3,w67,w147,w164,w297],[[442,505],[440,505],[442,505],[442,445,453],[442,446,143],[447,448,449],[447,450,46],[442,505],[],[],[445,453,172],[143,171],[166,449],[46,29,514],[],[143],[452,445,453],[454,446,171],[452,448,449],[469,450,46],[143],[443,464],[455,143],[456,465],[443,143],[443,143],[446,445],[457,172],[445,172],[453,172],[446,448],[458,450],[458,143],[449,166],[449,166],[]]),
([w0,w16,w1,w2,w3,w167,w147,w164],[[442,46,514],[440,46,454,514],[18,442,514],[442,46,445,173],[78,460,514],[447,46,448,505],[447,46,450,96],[],[],[173,453],[],[448,449,50,53,10],[450,451,96,171],[18],[173,453],[],[472,46,448,50],[454,46,450,171],[173,453],[78,455],[18,443],[18,443],[173,464],[173,457],[173,445],[78,446],[78,446],[449,50,450,96]]),
([w0,w16,w168,w1,w2,w3,w67,w147,w164],[[442,46],[447,46],[440,46],[442,46],[442,46],[442,46],[447,46],[447,46],[35],[],[],[46,36],[46,53],[33,449],[46,25],[],[35,443],[457,56],[46,78],[],[46,29,514],[35],[452,46],[454,46],[33],[469,46],[443,464],[455,139],[456,465],[443,451],[446,445],[457,56],[445,56],[446,471],[458,450],[449,33]]),
([w0,w16,w276,w1,w2,w3,w67,w147,w164],[[442,46],[447,46],[440,46],[442,46],[442,46],[442,46],[447,46],[447,46],[38],[],[],[46,39],[46,10],[46,10],[46,11],[],[38,443],[445,56],[46,78],[46,33],[],[38],[452,46],[454,46],[452,46],[469,46],[443,464],[455,141],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,141],[449,50]]),
([w0,w16,w1,w2,w3,w67,w147,w164,w277],[[442,505],[440,505],[442,505],[442,445,453],[442,446,143],[447,448,449],[447,450,46],[440,505],[],[],[445,453,40,174],[143,171],[166,449],[29,46,10],[],[143],[469,445,453],[454,446,171],[472,448,449],[469,46],[],[443,464],[455,143],[456,465],[443,143],[443,143],[446,445],[457,174],[445,174],[453,174],[446,448],[458,450],[458,143],[449,166],[449,166],[]]),
([w0,w16,w1,w2,w3,w67,w279,w147,w164],[[442,505],[440,505],[442,505],[442,445,453],[442,446,145],[447,46,96],[447,448,449],[447,450,166],[],[],[445,453,45,175],[145,96],[96,166],[33,449],[96,450],[44],[452,445,453],[454,446,96],[472,46,166],[452,448,449],[469,450,50],[443,464],[455,145],[456,44],[456,44],[443,44],[446,445],[445,175],[457,175],[445,175],[470,145],[446,448],[458,450],[],[],[33]]),
([w192,w0,w1,w2,w3,w147,w164],[[],[454,446,441,2,514],[455,443,444,49,514],[446,474,176],[446,471,10,514],[458,450,10,11,514],[441,460,514],[475,443,444,49,514],[176,445],[448,449,10,514],[450,451,10,11],[454,441,443,444,49,514],[176,453],[472,448,449,10,514],[454,450,451,10,11],[176,453],[456,465,49,514],[443,451,49,10],[176,457],[176,445],[449,10,450,451]]),
([w0,w168,w1,w2,w3,w167,w147,w164],[[53,447,514],[440,46,454,463],[442,46,444,505],[442,46,445,177],[53,460,514],[53,449],[10,451],[],[53,18],[177,453],[],[],[53,11],[454,444,46,139],[177,453],[],[10],[10,450],[177,453],[53,455],[53,465],[10,450],[177,464],[177,457],[177,445],[53,446],[53,446],[53,449]]),
([w0,w1,w227,w2,w3,w167,w147,w164],[[440,505,454,462],[53,447,514],[18,466],[442,445,453,178],[53,460,514],[53,449],[10,451],[53,462,514],[18,443],[178,453],[],[53,10],[10,450],[],[178,453],[53,446],[],[53,11],[178,453],[18,455,53],[18],[18,443],[178,464],[178,457],[178,445],[53,446],[53,446],[53,449]]),
([w0,w168,w1,w193,w2,w3,w67,w147,w164],[[22],[461,468],[],[447,46],[467,46],[447,46],[447,46],[447,46],[],[],[466,46,179],[457,22],[46,53,514],[],[46,25,514],[16],[452,46],[452,46],[454,46],[16],[469,46],[466,505],[457,22],[46,37],[16,22],[46,10],[443,464],[444,455],[456,465],[443,451],[446,445],[457,22],[445,22],[446,471],[458,450],[449,16]]),
([w0,w1,w193,w2,w3,w67,w147,w164],[[461,441,46],[],[447,46,444,504],[467,46,445,89],[447,46,180,514],[16,447,514],[447,46,450,86],[16],[452,46,444,179],[452,46,445,89],[454,46,53,514],[16,449],[469,46,450,25],[466,179,504,514],[457,89,1,181],[446,2,53,180,514],[16,514],[450,451,86,25],[181,453],[444,455,179,180],[16,449],[443,451,179,86],[181,445],[181,457],[181,445],[16,465],[458,450,86],[16,449]]),
([w0,w168,w1,w2,w3,w273,w147,w164],[[22,447,514],[440,468,46],[442,46,444,505],[22,445],[53,442,514],[22,449],[10,451],[],[22,444,139],[22,457],[],[],[22,11],[452,46,444,139],[22,453],[53,446],[10],[10,450],[22,453],[53,455],[22,465],[10,450],[22,457],[22,457],[22,445],[22,449],[53,446],[22,449]]),
([w0,w168,w1,w2,w3,w67,w147,w298],[[22,447,514],[440,468,46],[442,46,444,505],[22,445],[53,442,514],[22,449],[25,450],[],[22,444,29],[22,457],[22,11],[],[],[452,46,444,182],[22,453],[53,446],[31],[25,451],[22,453],[53,455],[22,465],[25,451],[22,445],[22,457],[22,453],[22,449],[53,446],[22,449]]),
([w0,w1,w2,w3,w67,w147,w298],[[440,468,514],[442,443,444,182,514],[442,445,453,22,183],[11,442,514],[31,442,514],[11,450],[452,443,444,182,514],[183,453],[11,446],[31,449],[11,451],[183,453],[11,455],[31,449],[11,451],[183,445],[183,457],[183,453],[11,446],[11,458],[11,450]]),
([w0,w1,w299,w2,w3,w67,w147,w164],[[461,441,46],[],[447,46,444,505],[467,46,445,89],[10,447,514],[10,448],[10,451],[441,46,11,514],[452,46,444,184],[452,46,445,89],[10,446],[10,449],[10,469,514],[444,184,505,514],[445,89,1,185],[10,2,514],[10,448],[10,451],[185,453],[10,455],[10,449],[10,451],[185,445],[185,457],[185,445],[10,446],[10,458],[10,449]]),
([w0,w276,w1,w2,w3,w67,w147,w277],[[10,447,514],[440,46,469,462],[442,46,444,505],[442,46,445,186],[10,442,514],[10,448],[11,440,514],[],[10,450],[186,445],[10,450],[10,448,31],[],[469,46,444,29],[186,453],[10,446],[10,449],[],[186,453],[10,455],[10,449],[11,451],[186,445],[186,457],[186,453],[10,446],[10,446],[10,449]]),
([w300,w0,w1,w2,w3,w67,w147,w164],[[],[468,503,10,514],[443,29,503,514],[453,187],[11,446],[31,448],[11,450],[440,441,503],[459,505,443,444],[187,445],[11,514],[31,448],[11,450],[469,505,443,444],[187,453],[11,446],[31,449],[11,469,514],[187,453],[11,455],[31,449],[11,443,514],[187,445],[187,457],[187,445],[11,446],[11,458],[11,450]]),
([w0,w1,w278,w2,w3,w67,w147,w277],[[440,468,503],[29,450],[143,444],[442,445,453,188],[143,446],[10,448],[29,440,514],[29,10],[143,443],[188,453],[143,10],[10,449],[],[],[188,445],[143,458],[29,450],[],[188,453],[143,444],[143,443],[143,443],[188,445],[188,457],[188,453],[143,446],[143,458],[29,449,10]]),
([w0,w1,w301,w2,w3,w67,w147,w164],[[440,468,505],[29,442,514],[143,442,514],[442,445,453,189],[143,446],[31,448],[29,450],[143],[143,443],[189,453],[143,11],[31,449],[29,451],[],[189,453],[143,458],[29,449,22],[143],[189,453],[143,455],[143,443],[143,443],[189,445],[189,457],[189,445],[143,446],[143,458],[29,450]]),
([w0,w1,w2,w302,w3,w67,w147,w164],[[461,441,46],[41,466],[],[476,46,445,89],[447,46,190],[41,447,514],[447,46,450,191],[190,443],[41,468,514],[452,46,445,89],[190,454,514],[41,449],[469,46,450,25],[190,466],[190,443],[190,455],[190,443],[190,443],[41,457,192],[190,446],[190],[41,10],[192,445],[192,457],[192,445],[190,446],[190,458],[41,449]]),
([w0,w1,w2,w303,w3,w67,w147,w164],[[440,441,503],[41,444],[41,440,514],[442,445,453,22,193],[442,194,446],[41,448],[447,450,451,25,195],[194,443],[],[193,453],[194,462,514],[41,449],[462,450,451,195,25],[194,443],[193,453],[194,444],[194,443],[194,443],[193,453],[194,446],[194],[41,10],[193,445],[193,457],[193,445],[194,446],[194,458],[41,448]]),
([w0,w1,w2,w304,w3,w67,w147,w164],[[461,441,46],[129,444],[],[476,46,445,89],[129,446],[10,448],[29,10],[129,443],[29,441,514],[452,46,445,89],[129,10],[10,449],[29,451],[129,444],[129,443],[129,444],[129,443],[129,443],[29,445,196],[129,446],[29,448,22],[129],[196,445],[196,457],[196,445],[129,446],[129,458],[29,448,10]]),
([w0,w1,w2,w305,w3,w67,w147,w164],[[440,468,503],[143,444],[29,440,514],[442,445,453,197],[143,446],[10,448],[29,450],[143,443],[],[197,453],[143,10],[10,449],[29,451],[143,443],[197,453],[143,444],[143,443],[143,443],[197,453],[143,458],[29,449,22],[143],[197,445],[197,457],[197,445],[143,446],[143,458],[29,450]])]
noncomputable def b20_D8 : List StD := [
([w4,w0,w1,w2,w3,w67,w147,w306],[[],[],[65,443],[46,56,198],[46,11],[46,31],[65],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[65,443],[46,441],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w280,w0,w1,w2,w3,w172,w147,w164],[[],[],[],[46,52],[],[46,10],[46,11],[440,441],[442,46],[442,46],[49],[447,46],[447,46],[46,441],[454,46],[49],[472,46],[454,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w280,w0,w1,w2,w3,w67,w173,w164],[[],[],[],[46,58],[46,10],[],[46,31],[440,441],[447,46],[467,46],[447,46],[461,46],[447,46],[452,46],[452,46],[472,46],[463,46],[472,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w280,w0,w1,w2,w3,w67,w147,w175],[[],[],[],[46,64],[46,11],[46,31],[],[440,441],[447,46],[467,46],[447,46],[447,46],[461,46],[469,46],[469,46],[454,46],[472,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w280,w0,w1,w2,w3,w307,w147,w164],[[],[],[],[46,56,199],[],[46,10],[46,11],[440,441],[442,46],[442,46],[49],[447,46],[447,46],[452,46],[452,46],[49],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,199],[445,199],[446,448],[458,450],[449,50]]),
([w280,w0,w1,w2,w3,w67,w308,w164],[[],[],[],[46,56,200],[46,10],[],[46,31],[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,200],[445,200],[446,448],[458,450],[449,50]]),
([w280,w0,w1,w2,w3,w67,w147,w306],[[],[],[],[46,198],[46,11],[46,31],[],[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w280,w0,w1,w2,w3,w167,w147,w164],[[],[],[],[46,34],[],[46,10],[46,11],[440,46],[442,46],[442,46],[460,46],[447,46],[447,46],[46,462],[454,46],[],[472,46],[454,46],[443,464],[455,443,201],[456,465],[443,451],[446,474],[457,56],[445,56],[446,471],[458,201],[449,50]]),
([w4,w0,w1,w281,w3,w172,w147,w164],[[],[],[],[46,56,202],[],[46,50,514],[46,203,514],[440,441],[459,46],[440,46],[49],[461,46],[461,46],[46,441],[202,453],[49],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,202],[445,202],[446,448],[458,450],[449,50]]),
([w0,w1,w281,w3,w172,w147,w164],[[440,441,46],[49,444],[202,445],[49],[447,46,448,504],[447,46,450,204],[49,443],[202,453],[49],[463,46,448,50],[462,46,450,203],[202,453],[49,444],[49,443],[49,443],[202,445],[202,457],[202,445],[446,448,204],[458,450,204],[449,50,450,204]]),
([w282,w0,w1,w281,w3,w67,w147,w164],[[],[],[],[46,51],[46,204,205],[],[46,29],[440,441],[459,46],[442,46],[442,46],[447,46],[447,46],[55,443],[452,46],[462,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w4,w0,w1,w281,w3,w67,w173,w164],[[],[],[],[46,56,206],[46,204,514],[],[46,207,514],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[57,443],[206,453],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,206],[445,206],[446,448],[458,450],[449,50]]),
([w0,w1,w281,w3,w67,w173,w164],[[440,441,46],[57,444],[206,445],[447,46,208],[41,448],[447,46,450,204],[57,443],[206,453],[208,462,514],[41,449],[462,46,450,207],[57,443],[57,444],[57,443],[57,443],[206,445],[206,457],[206,445],[208,446],[208,458],[41,448]]),
([w283,w0,w1,w281,w3,w67,w147,w164],[[],[],[],[46,51],[46,205],[46,41],[],[440,441],[459,46],[442,46],[442,46],[447,46],[447,46],[62,443],[452,46],[462,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w4,w0,w1,w281,w3,w67,w147,w175],[[],[],[],[46,56,209],[46,203,514],[46,50,514],[],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[65,443],[209,453],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,209],[445,209],[446,448],[458,450],[449,50]]),
([w0,w1,w281,w3,w67,w147,w175],[[440,441,46],[65,444],[209,445],[447,46,210],[447,46,448,502],[29,450],[65,443],[209,453],[210,462,514],[463,46,448,50],[29,451],[65,443],[65,444],[65,443],[65,443],[209,445],[209,457],[209,445],[210,446],[210,458],[29,450]]),
([w4,w0,w1,w281,w3,w167,w147,w164],[[],[],[],[46,56,211],[],[46,50,514],[46,203,514],[440,46],[459,46],[440,46],[460,46],[461,46],[461,46],[46,462],[211,453],[],[463,46],[462,46],[443,464],[455,205],[456,465],[443,451],[446,474],[457,211],[445,211],[446,471],[458,205],[449,50]]),
([w4,w0,w1,w2,w3,w172,w173,w164],[[],[],[46,208,514],[46,56,212],[],[],[46,54,514],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[46,441],[212,453],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,212],[445,212],[446,448],[458,450],[449,50]]),
([w4,w0,w1,w2,w3,w172,w147,w175],[[],[],[46,210,514],[46,56,213],[],[46,50,514],[],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[46,441],[213,453],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,213],[445,213],[446,448],[458,450],[449,50]]),
([w4,w192,w0,w1,w2,w3,w147,w164],[[],[],[],[46,49],[46,214],[46,10],[46,11],[],[7],[455,443,444],[446,474],[446,471],[458,504],[441,460],[475,46],[214,445],[46,448,504],[46,450,54],[46,441],[214,453],[463,46],[462,46],[443,464],[456,465],[443,451],[457,214],[445,214],[449,450,451]]),
([w4,w0,w16,w2,w3,w172,w147,w164],[[],[49],[46,49],[454,46],[],[472,46],[454,46],[440,441],[459,46],[440,46],[49],[461,46],[461,46],[],[46,441],[49],[463,46],[462,46],[443,464],[455,443,215],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w4,w0,w1,w2,w3,w67,w147,w309],[[],[],[46,29],[46,22],[46,53],[46,31],[46,29],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[46,441],[46,441],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w282,w68,w0,w1,w2,w3,w147,w164],[[46,3],[],[],[46,18],[46,20],[],[46,66],[],[454,46],[455,443,444],[446,474],[446,471],[458,450,149],[441,460],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[452,46],[469,46],[443,464],[456,465],[443,451],[457,448,53],[445,450,216],[449,74]]),
([w4,w0,w1,w2,w3,w67,w173,w175],[[],[],[46,217,514],[46,56,218],[46,54,514],[],[],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[46,441],[218,453],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,218],[445,218],[446,448],[458,450],[449,50]]),
([w4,w68,w0,w1,w2,w3,w173,w164],[[61,46,10],[],[],[46,208],[46,219],[],[46,152],[],[61,46,514],[455,61],[446,474],[446,471],[458,61],[441,460],[475,46],[219,445],[74,448],[46,450,54],[46,441],[219,453],[463,46],[462,46],[443,464],[456,465],[443,451],[457,219],[445,219],[449,74]]),
([w4,w0,w16,w2,w3,w67,w173,w164],[[],[57],[452,46],[452,46],[472,46],[],[472,46],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[],[46,441],[462,46],[463,46],[462,46],[443,464],[455,208],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w4,w0,w1,w2,w3,w167,w173,w164],[[],[],[46,208,514],[46,56,220],[],[],[46,54,221],[440,46],[459,46],[440,46],[460,46],[461,46],[461,46],[46,462],[220,453],[],[463,46],[462,46],[443,464],[455,54],[456,465],[443,451],[446,474],[457,220],[445,220],[446,471],[458,54],[449,50]]),
([w283,w0,w1,w2,w3,w67,w147,w175],[[],[],[46,65],[46,64],[46,11],[46,31],[],[440,441],[447,46],[467,46],[447,46],[447,46],[54],[469,46],[469,46],[454,46],[472,46],[54],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w4,w68,w0,w1,w2,w3,w147,w175],[[67,46,11],[],[],[46,210],[46,222],[46,152],[],[],[67,46,514],[455,67],[446,474],[446,471],[458,67],[441,460],[475,46],[222,445],[46,448,504],[46,450,503],[46,441],[222,453],[463,46],[462,46],[443,464],[456,465],[443,451],[457,222],[445,222],[449,450,451]]),
([w4,w0,w16,w2,w3,w67,w147,w175],[[],[65],[469,46],[469,46],[454,46],[472,46],[],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[],[46,441],[462,46],[463,46],[462,46],[443,464],[455,210],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w4,w0,w1,w2,w3,w167,w147,w175],[[],[],[46,210,514],[46,56,223],[],[46,221],[],[440,46],[459,46],[440,46],[460,46],[461,46],[461,46],[46,462],[223,453],[],[463,46],[462,46],[443,464],[455,47],[456,465],[443,451],[446,474],[457,223],[445,223],[446,471],[458,47],[449,50]]),
([w0,w1,w5,w2,w3,w67,w147,w175],[[440,441],[],[447,46],[467,46],[447,46],[447,46],[461,46],[],[469,46],[469,46],[454,46],[472,46],[46,469],[46,504,514],[46,224,514],[46,67],[46,25],[46,68,514],[443,464],[444,455],[456,465],[443,451],[446,445],[457,224],[445,224],[446,448],[458,450],[449,102]]),
([w8,w0,w1,w2,w3,w67,w147,w175],[[],[469,504],[],[464,64,225],[455,210],[465,131],[451,29],[441,473],[65],[467,445,453],[447,446,210],[447,448,449],[473,450,451],[469,444,46],[469,445,453],[454,446,130],[472,448,449],[462,450,451],[464,225],[444,455],[466,465],[444,451],[446,445],[457,225],[445,225],[446,448],[458,450],[449,131]]),
([w68,w0,w1,w2,w3,w147,w175],[[],[67,454,514],[67,446],[222,445],[67,446],[67,458],[441,460,46],[210,444],[222,445],[152,448],[66,450],[210,443],[222,453],[152,449],[66,451],[222,453],[210,443],[210,443],[222,457],[222,445],[66,450]]),
([w0,w16,w1,w2,w3,w67,w147,w175],[[447,46],[440,46],[447,46],[467,46],[447,46],[447,46],[461,46],[],[],[46,64],[46,11],[46,31],[46,29],[65],[469,46],[454,46],[472,46],[46,469],[443,464],[455,210],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w4,w0,w5,w2,w3,w167,w147,w164],[[],[],[46,87],[454,46],[],[472,46],[454,46],[],[46,473],[440,46],[441,460],[461,46],[461,46],[46,504,514],[46,226,514],[69,7,46],[463,46],[462,46],[443,464],[455,69],[456,465],[443,451],[446,474],[457,226],[445,226],[446,471],[458,69],[449,450,451]]),
([w4,w0,w1,w177,w3,w67,w147,w164],[[],[],[46,12],[46,103],[46,104],[46,105],[46,227,514],[440,441],[46,473],[440,46],[460,46],[461,46],[461,46],[46,441],[46,441],[46,228,514],[46,441],[46,468],[443,464],[444,455],[456,465],[443,451],[446,445],[457,448,229],[445,229],[446,448],[458,450],[449,450,451]]),
([w4,w0,w1,w178,w2,w67,w147,w164],[[],[],[70],[46,107],[46,108],[46,109],[46,230,514],[70],[70],[46,473],[460,46],[461,46],[461,46],[70],[46,441],[46,231,514],[46,441],[46,468],[443,464],[446,445],[457,503],[445,503],[444,455],[456,465],[443,451],[446,448],[458,450],[449,450,451]]),
([w4,w0,w1,w180,w2,w3,w67,w164],[[],[],[46,16],[46,113],[46,111],[46,114],[46,25],[440,441],[461,46],[46,473],[440,46],[460,46],[461,46],[46,441],[46,441],[46,441],[463,46],[46,468],[456,465],[457,448,232],[446,448],[449,450,451],[443,464],[444,455],[443,451],[446,445],[445,232],[458,450]]),
([w4,w0,w1,w182,w2,w3,w67,w147],[[],[],[46,54,514],[46,115],[46,116],[46,10],[46,10],[440,441],[461,46],[459,46],[440,46],[460,46],[461,46],[46,468],[46,441],[46,441],[462,46],[46,441],[443,451],[445,450,54],[458,450],[449,54],[443,464],[444,455],[456,465],[446,445],[457,448,233],[446,448]]),
([w4,w8,w0,w16,w3,w67,w147,w164],[[5],[],[5],[452,46],[454,46],[452,46],[469,46],[],[441,46],[443,464],[455,49],[456,465],[443,451],[441,46],[46,445,234],[460,46],[46,448,504],[473,46],[234,453],[444,46],[466,46],[444,46],[446,445],[457,234],[445,234],[446,448],[458,450],[449,450,451]]),
([w4,w0,w1,w289,w2,w3,w147,w164],[[],[],[],[46,18],[46,146],[46,147],[46,66,514],[440,46],[460,46],[475,46],[440,46],[461,46],[461,46],[],[46,49],[46,445,235],[46,448,236],[46,450,503],[455,503],[446,474],[446,471],[458,450,451],[443,464],[456,465],[443,451],[457,235],[445,235],[449,450,451]]),
([w4,w0,w289,w2,w3,w147,w164],[[],[],[49,443],[235,445],[472,46,236,514],[454,46,503,514],[441,460,7,46],[49,444],[235,445],[461,46,448,504],[461,46,450,503],[49,455,514],[235,464],[446,471,503],[458,503,450,451],[235,453],[49,443],[49,443],[235,457],[235,445],[449,236,450,503]]),
([w4,w68,w165,w1,w2,w3,w147,w164],[[504,442,53],[74],[],[442,443,237],[442,445,238],[447,448,74],[447,504],[74],[440,237],[455,237],[440,474],[446,237],[458,237],[441,460],[456,475],[238,445],[],[450,451,460,54],[237,443],[238,453],[463,448,46],[462,450,451],[443,464],[456,237],[443,451],[457,238],[445,238],[74,448]]),
([w4,w68,w274,w1,w2,w3,w147,w164],[[54],[54,66,503],[],[442,443,239],[442,445,240],[447,448,54],[447,503],[458,239],[440,239],[455,239],[440,474],[446,471],[458,239],[468,460],[443,475],[453,240],[449,54],[],[239,443],[240,453],[463,448,449],[462,450,46],[443,464],[456,465],[443,239],[457,240],[445,240],[449,54]]),
([w4,w0,w16,w2,w3,w167,w147,w164],[[],[49],[46,18],[454,46],[],[472,46],[454,46],[440,46],[459,46],[440,46],[460,46],[461,46],[461,46],[],[46,462],[],[463,46],[462,46],[443,464],[455,215],[456,465],[443,451],[446,474],[457,56],[445,56],[446,471],[458,215],[449,50]]),
([w4,w0,w16,w2,w3,w294,w147,w164],[[],[49],[452,46],[452,46],[49],[452,46],[469,46],[440,46],[459,46],[440,46],[460,46],[461,46],[461,46],[],[46,462],[],[463,46],[462,46],[443,464],[455,215],[456,465],[443,451],[446,474],[457,56],[445,56],[446,471],[458,215],[449,50]]),
([w4,w0,w1,w2,w3,w67,w147,w298],[[],[],[46,182],[46,183],[46,53],[46,10],[46,29],[440,468],[459,46],[440,46],[460,46],[461,46],[461,46],[46,462],[46,462],[462,46],[463,46],[46,462],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[453,56],[446,471],[458,450],[449,50]]),
([w8,w0,w1,w177,w3,w67,w147,w164],[[],[452,12,46],[],[464,103,241],[455,87],[465,105,503],[451,227,242],[441,473],[12],[442,445,453],[442,446,87],[447,448,449],[447,450,451],[12],[452,445,453],[454,505],[452,448,449],[469,450,451],[464,241],[444,455],[466,465],[444,451],[446,445],[457,241],[445,241],[446,448],[458,450],[449,450,451]]),
([w8,w0,w1,w178,w2,w67,w147,w164],[[],[452,107,46],[85],[],[455,106,108],[465,109,503],[451,230,243],[441,473],[85],[107],[442,446,244],[447,448,449],[447,450,451],[85],[452,444,46],[454,505],[452,448,449],[469,450,451],[464,504],[446,445],[457,504],[445,504],[444,455],[466,465],[444,451],[446,448],[458,450],[449,450,451]]),
([w8,w0,w1,w180,w2,w3,w67,w164],[[],[452,113,46],[465,16,22],[],[464,111,245],[455,112,114],[451,86,25],[441,473],[447,448,449],[113],[442,445,453],[442,446,246],[447,450,451],[452,448,449],[452,444,46],[452,445,453],[454,505],[469,450,451],[466,465],[457,245],[446,448],[449,450,451],[464,245],[444,455],[444,451],[446,445],[445,245],[458,450]]),
([w8,w0,w1,w182,w2,w3,w67,w147],[[],[452,115,46],[451,88],[],[464,116,247],[455,88],[465,88],[441,473],[447,450,451],[115],[442,445,453],[442,446,248],[447,448,449],[469,450,451],[452,444,46],[452,445,453],[454,446,88],[452,448,449],[444,451],[445,247],[458,450],[449,88],[464,247],[444,455],[466,465],[446,445],[457,247],[446,448]]),
([w0,w1,w289,w5,w2,w3,w147,w164],[[440,46],[15],[],[442,46],[442,46],[447,46],[447,46],[],[],[46,87],[454,46],[472,46],[454,46],[],[455,503],[446,474],[446,471],[458,450,451],[46,87,514],[46,249,514],[46,503,514],[46,86,514],[443,464],[456,465],[443,451],[457,249],[445,249],[449,450,451]]),
([w68,w0,w1,w177,w5,w3,w147,w164],[[],[454,46],[455,87],[],[446,474],[446,471],[458,87],[441,460],[87],[],[442,46],[447,46],[447,46],[87],[],[452,46],[452,46],[469,46],[],[443,464],[456,465],[443,451],[46,89,514],[46,90,514],[46,505,514],[457,89],[445,89],[449,90]]),
([w68,w0,w1,w177,w3,w147,w164],[[],[87,454,514],[87,446],[87,446],[87,446],[87,458],[441,460,46],[87],[442,46,445,89],[447,46,448,90],[447,46,450,505],[87],[452,46,445,89],[452,46,448,90],[469,46,450,505],[443,464,89,250],[456,465,504],[443,451,505],[250,457],[250,445],[449,90,450,505]]),
([w68,w0,w1,w178,w5,w2,w147,w164],[[],[454,46],[91],[],[455,106],[446,471],[458,106],[441,460],[91],[],[442,46],[447,46],[447,46],[91],[],[452,46],[452,46],[469,46],[],[443,464],[457,89],[445,89],[46,244,514],[46,90,514],[46,505,514],[456,465],[443,451],[449,90]]),
([w68,w0,w1,w178,w2,w147,w164],[[],[106,454,514],[91],[106,446],[106,446],[106,458],[441,460,46],[91],[244,444],[447,46,448,90],[447,46,450,505],[91],[244,443],[452,46,448,90],[469,46,450,505],[244,443],[457,89,504,514],[445,89,506,514],[244,443],[244,443],[449,90,450,505]]),
([w68,w0,w1,w180,w5,w2,w3,w164],[[],[454,46],[446,471],[],[455,112],[446,474],[458,112],[441,460],[447,46],[],[442,46],[442,46],[447,46],[452,46],[],[452,46],[452,46],[469,46],[],[456,465],[457,89],[449,90],[46,246,514],[46,89,514],[46,505,514],[443,464],[443,451],[445,89]]),
([w68,w0,w1,w180,w2,w3,w147,w164],[[],[454,503],[446,112],[455,112],[446,474],[446,112],[458,112],[441,460],[447,90],[442,90],[442,90],[447,90],[447,90],[452,21,90],[452,443,444],[452,445,453],[452,46,90],[469,450,451],[456,246],[457,216],[],[90,216],[443,464],[456,246],[443,451],[457,216],[445,216],[90,216]]),
([w68,w0,w1,w180,w2,w3,w164],[[],[112,454,514],[112,446],[112,446],[112,446],[112,458],[441,460,46],[447,46,448,90],[246,444],[442,46,445,89],[447,46,450,505],[452,46,448,90],[246,443],[452,46,445,89],[469,46,450,149],[246,443],[457,89,216,251],[449,90,216],[251,453],[246,443],[251,445]]),
([w68,w0,w1,w182,w5,w2,w3,w147],[[],[454,46],[458,117],[],[455,117],[446,474],[446,471],[441,460],[447,46],[],[442,46],[442,46],[447,46],[469,46],[],[452,46],[452,46],[452,46],[],[443,451],[445,89],[449,90],[46,248,514],[46,89,514],[46,90,514],[443,464],[456,465],[457,89]]),
([w68,w0,w1,w182,w2,w3,w147],[[],[117,454,514],[117,458],[117,446],[117,446],[117,446],[441,460,46],[10,451],[248,444],[442,46,445,89],[10,448],[10,450],[248,443],[452,46,445,89],[10,449],[248,443],[10,450],[10,449],[248,443],[248,443],[10,457,252]]),
([w165,w0,w1,w177,w3,w67,w147,w164],[[],[452,105,46],[456,12,503],[90,445,253],[446,104,87],[],[90,450,242],[440,441],[442,90],[442,90],[442,90],[105],[447,90],[452,443,444],[452,445,453],[454,505],[452,448,46],[469,450,451],[443,464],[444,455],[456,504],[443,451],[446,445],[457,253],[445,253],[446,448],[458,450],[105,448]]),
([w165,w0,w1,w178,w2,w67,w147,w164],[[],[452,109,46],[92],[456,107,503],[446,106,108],[],[90,450,243],[440,441],[92],[442,90],[442,90],[109],[447,90],[92],[452,443,444],[454,505],[452,448,46],[469,450,451],[443,464],[446,445],[457,504],[445,504],[444,455],[456,504],[443,451],[446,448],[458,450],[109,448]]),
([w274,w0,w1,w177,w3,w67,w147,w164],[[],[469,503],[443,12,242],[453,103,242],[458,242],[449,242],[],[440,441],[442,443,444],[442,445,453],[442,505],[447,448,449],[447,46],[452,443,444],[452,445,453],[454,446,242],[452,448,449],[469,450,46],[443,464],[444,455],[456,465],[443,450,242],[446,445],[457,448,254],[445,254],[446,448],[458,450],[449,242]]),
([w274,w0,w1,w178,w2,w67,w147,w164],[[],[469,503],[94],[443,107,243],[458,243],[449,243],[],[440,441],[94],[442,443,444],[442,505],[447,448,449],[447,46],[94],[452,443,444],[454,446,243],[452,448,449],[469,450,46],[443,464],[446,445],[457,503],[445,450,243],[444,455],[456,465],[443,450,243],[446,448],[458,450],[449,243]]),
([w274,w0,w1,w180,w2,w3,w67,w164],[[],[469,503],[449,25],[443,113,86],[453,111,86],[458,86],[],[440,441],[86],[442,443,444],[442,445,453],[442,505],[25],[86],[452,443,444],[452,445,453],[454,446,86],[469,450,46],[456,465],[457,448,25],[446,448],[449,25],[443,464],[444,455],[443,450,86],[446,445],[445,450,86],[458,450]]),
([w0,w1,w177,w3,w67,w147,w164,w275],[[461,441],[447,46],[467,46],[447,46],[447,46],[447,46],[],[452,46],[452,46],[454,46],[452,46],[469,46],[441,46],[443,464],[444,455],[456,465],[443,451],[444,505],[446,445],[457,89],[445,89],[445,89],[446,448],[458,227],[46,87],[449,90],[46,448,90],[]]),
([w0,w1,w178,w2,w67,w147,w164,w275],[[461,441],[467,46],[447,46],[447,46],[447,46],[447,46],[],[452,46],[452,46],[454,46],[452,46],[469,46],[441,46],[443,464],[446,445],[457,89],[445,89],[445,89],[444,455],[456,465],[443,451],[444,505],[446,448],[458,230],[46,106],[449,90],[46,448,90],[]]),
([w0,w16,w1,w177,w3,w67,w147,w164],[[442,46],[440,46],[12],[442,46],[442,46],[447,46],[447,46],[],[],[46,103],[46,104],[46,105],[46,450,227],[12],[452,46],[454,46],[452,46],[469,46],[443,464],[455,87],[456,465],[443,451],[446,445],[457,448,255],[445,255],[446,448],[458,450],[449,450,451]]),
([w0,w16,w1,w178,w2,w67,w147,w164],[[442,46],[440,46],[95],[442,46],[442,46],[447,46],[447,46],[],[95],[],[46,108],[46,109],[46,450,230],[95],[107],[454,46],[452,46],[469,46],[443,464],[446,445],[457,506],[445,506],[455,244],[456,465],[443,451],[446,448],[458,450],[449,450,451]]),
([w0,w16,w1,w180,w2,w3,w67,w164],[[442,46],[440,46],[447,46],[442,46],[442,46],[442,46],[447,46],[],[46,16],[],[46,111],[46,114],[46,25],[452,46],[113],[452,46],[454,46],[469,46],[456,465],[457,448,256],[446,448],[449,450,451],[443,464],[455,246],[443,451],[446,445],[445,256],[458,450]]),
([w0,w16,w1,w182,w2,w3,w67,w147],[[442,46],[440,46],[447,46],[442,46],[442,46],[442,46],[447,46],[],[46,450,96],[],[46,116],[46,10],[46,10],[469,46],[115],[452,46],[454,46],[452,46],[443,451],[445,450,96],[458,450],[449,96],[443,464],[455,248],[456,465],[446,445],[457,448,257],[446,448]]),
([w192,w0,w1,w5,w2,w3,w147,w164],[[],[46,454],[],[455,443,444],[446,474],[446,471],[458,504],[441,460],[],[46,460],[46,445,258],[46,448,504],[46,450,86],[],[46,441],[454,46],[472,46],[454,46],[46,504,514],[258,46,514],[46,53,514],[46,10],[443,464],[456,465],[443,451],[457,258],[445,258],[449,450,451]]),
([w0,w1,w177,w5,w3,w167,w147,w164],[[440,46],[442,46],[],[442,46],[460,46],[447,46],[447,46],[46,444,504],[],[454,46],[],[472,46],[454,46],[],[443,464],[455,104],[456,465],[443,451],[46,259,514],[104,46,514],[46,503,514],[46,242,514],[446,474],[457,259],[445,259],[446,471],[458,104],[449,450,451]]),
([w0,w1,w177,w2,w3,w167,w147,w164],[[440,504],[87],[442,505],[442,445,453],[460,504],[447,448,449],[447,450,451],[87],[87,454,46],[454,445,453],[],[472,448,449],[454,450,451],[],[464,259],[87],[465,50,53],[451,10,66],[464,259],[455,104],[465,505],[451,87,242],[446,474],[457,259],[445,259],[446,471],[458,104],[449,450,451]]),
([w0,w1,w177,w3,w167,w147,w164],[[440,259,46,514],[442,46,444,505],[259,445],[104,460,514],[447,46,448,505],[447,46,450,242],[454,444,46,505,514],[259,453],[],[472,46,448,242],[454,46,450,227],[259,453],[104,455],[456,465,505],[443,451,242,227],[259,464],[259,457],[259,445],[104,446],[104,446],[449,242,450,451]]),
([w0,w1,w178,w5,w2,w167,w147,w164],[[440,46],[97],[],[442,46],[460,46],[447,46],[447,46],[97],[],[46,444,244],[],[472,46],[454,46],[],[443,464],[446,474],[457,503],[445,503],[46,505,514],[108,46,514],[46,503,514],[46,243,514],[455,108],[456,465],[443,451],[446,471],[458,108],[449,450,451]]),
([w0,w1,w178,w2,w167,w147,w164],[[440,97,46,514],[97],[442,46,444,505],[108,460,514],[447,46,448,505],[447,46,450,243],[97],[454,444,46,244],[],[472,46,448,243],[454,46,450,230],[443,464,244,505],[108,446],[457,503,448,514],[445,450,243,230,514],[108,455],[456,465,505],[443,451,244,243],[108,446],[108,446],[449,243,450,451]]),
([w0,w1,w180,w5,w2,w3,w167,w164],[[440,46],[447,46],[],[442,46],[442,46],[460,46],[447,46],[472,46],[],[46,444,246],[454,46],[],[454,46],[],[456,465],[457,448,260],[446,471],[449,450,451],[46,505,514],[260,46,514],[114,46,514],[46,86,514],[443,464],[455,114],[443,451],[446,474],[445,260],[458,114]]),
([w0,w1,w180,w2,w3,w167,w164],[[440,260,463,46],[53,449],[442,46,444,505],[260,445],[114,460,514],[447,46,450,86],[53,448],[454,444,46,246],[260,453],[],[454,46,450,261],[53,448],[260,457],[114,446],[53,449],[260,453],[114,455],[443,451,246,86],[260,464],[260,445],[114,446]]),
([w0,w1,w182,w5,w2,w3,w167,w147],[[440,46],[447,46],[],[442,46],[442,46],[460,46],[447,46],[454,46],[],[46,444,248],[454,46],[],[472,46],[],[443,451],[445,450,86],[458,86],[449,86],[46,505,514],[46,262,514],[46,86,514],[46,86,514],[443,464],[455,86],[456,465],[446,474],[457,262],[446,471]]),
([w0,w1,w5,w2,w3,w67,w147,w298],[[440,468],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[452,46],[452,46],[454,46],[452,46],[469,46],[46,505,514],[46,263,514],[46,66],[46,22],[46,10],[443,464],[444,455],[456,465],[443,451],[446,445],[457,263],[453,263],[446,471],[458,450],[449,102]]),
([w0,w168,w1,w177,w3,w67,w147,w164],[[447,46],[440,468],[442,46],[442,46],[442,46],[447,46],[447,46],[],[466,12,46],[457,103,46],[46,104],[],[46,227,514],[452,46],[452,46],[454,46],[105],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,449,264],[445,264],[446,471],[458,450],[449,105]]),
([w0,w168,w1,w178,w2,w67,w147,w164],[[447,46],[440,468],[98],[442,46],[442,46],[447,46],[447,46],[],[98],[466,107,46],[46,108],[],[46,230,514],[98],[452,46],[454,46],[109],[469,46],[443,464],[446,445],[457,503],[445,503],[444,455],[456,465],[443,451],[446,471],[458,450],[449,109]]),
([w0,w276,w1,w177,w3,w67,w147,w164],[[447,46],[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[],[444,12,46],[445,103,46],[46,104],[46,105],[],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,448,265],[445,265],[446,448],[458,242],[449,242]]),
([w0,w276,w1,w178,w2,w67,w147,w164],[[447,46],[440,441],[99],[442,46],[442,46],[447,46],[447,46],[],[99],[444,107,46],[46,108],[46,109],[],[99],[452,46],[454,46],[452,46],[469,46],[443,464],[446,445],[457,503],[445,451,243],[444,455],[456,465],[443,451],[446,448],[458,243],[449,243]]),
([w0,w276,w1,w180,w2,w3,w67,w164],[[447,46],[440,441],[86],[442,46],[442,46],[442,46],[447,46],[],[46,16],[444,113,46],[445,111,46],[46,114],[],[86],[452,46],[452,46],[454,46],[25],[456,465],[457,448,25],[446,448],[449,25],[443,464],[444,455],[443,451],[446,445],[445,451,86],[458,86]]),
([w0,w1,w177,w3,w67,w147,w164,w277],[[440,468],[442,443,444],[442,445,453],[442,505],[447,448,449],[447,450,46],[440,503],[469,443,444],[469,445,453],[454,446,227],[472,448,449],[469,46],[],[443,464],[444,455],[456,465],[443,503],[443,505],[446,445],[457,448,266],[445,266],[453,266],[446,448],[458,450],[458,227],[449,450,227],[449,105,267],[]]),
([w0,w1,w178,w2,w67,w147,w164,w277],[[440,468],[101],[442,443,444],[442,505],[447,448,449],[447,450,46],[440,503],[101],[469,443,444],[454,446,230],[472,448,449],[469,46],[],[443,464],[446,445],[457,503],[445,503],[453,503],[444,455],[456,465],[443,503],[443,505],[446,448],[458,450],[458,230],[449,450,230],[449,109,268],[]]),
([w0,w1,w177,w178,w2,w67,w147,w164],[[440,441],[107],[103],[442,504],[442,446,244],[447,448,449],[447,450,451],[107],[103],[452,107,46],[454,505],[452,448,449],[469,450,451],[107],[],[455,244],[465,504],[451,243,230],[464,107,103],[446,445],[457,504],[445,504],[455,244],[465,504],[451,503],[446,448],[458,450],[449,450,451]]),
([w0,w1,w177,w180,w2,w3,w67,w164],[[440,441],[113],[447,448,449],[442,504],[442,445,453],[442,446,246],[447,450,451],[113],[452,448,449],[452,113,46],[452,445,453],[454,505],[469,450,451],[113],[],[464,111,269],[455,246],[451,86,25],[465,504],[457,269],[446,448],[449,450,451],[464,269],[455,246],[451,503],[446,445],[445,269],[458,450]]),
([w0,w1,w177,w182,w2,w3,w67,w147],[[440,441],[115],[447,450,451],[442,504],[442,445,453],[442,446,248],[447,448,449],[115],[469,450,451],[452,115,46],[452,445,453],[454,505],[452,448,449],[115],[],[464,116,270],[455,248],[465,504],[451,115,242],[445,270],[458,450],[449,450,451],[464,270],[455,248],[465,504],[446,445],[457,270],[446,448]]),
([w0,w1,w177,w178,w5,w67,w147,w164],[[440,441],[442,46],[103],[],[442,46],[447,46],[447,46],[452,46],[103],[],[454,46],[452,46],[469,46],[103],[],[444,455],[456,465],[443,451],[],[446,445],[457,89],[445,89],[46,244,514],[46,90,514],[46,503,514],[446,448],[458,450],[449,90]]),
([w0,w1,w177,w178,w67,w147,w164],[[440,441,46],[442,46,444,504],[103],[442,46,244,514],[447,46,448,90],[447,46,450,503],[452,46,444,504],[103],[454,46,271,514],[452,46,448,90],[469,46,450,503],[103],[444,455,271,244],[456,465,504],[443,451,503],[446,445,271,244],[457,89,503,514],[445,89,503,514],[446,448,271,244],[458,450,271,244],[449,90,450,503]]),
([w0,w1,w177,w284,w5,w3,w147,w164],[[440,441],[87],[442,46],[],[442,46],[447,46],[447,46],[87],[454,46],[],[452,46],[452,46],[469,46],[444,455],[],[443,464],[456,465],[443,451],[],[446,445],[446,448],[458,450],[46,89,514],[46,90,514],[46,503,514],[457,89],[445,89],[449,90]]),
([w0,w1,w177,w284,w3,w147,w164],[[440,441,46],[87],[87,446],[442,46,445,89],[447,46,448,90],[447,46,450,503],[87],[87,454,514],[452,46,445,89],[452,46,448,90],[469,46,450,503],[87,446],[443,464,89,272],[456,465,504],[443,451,503],[272,445],[87,446],[87,458],[272,457],[272,445],[449,90,450,503]]),
([w0,w1,w177,w180,w5,w3,w67,w164],[[440,441],[442,46],[447,46],[],[442,46],[442,46],[447,46],[452,46],[452,46],[],[452,46],[454,46],[469,46],[456,465],[],[443,464],[444,455],[443,451],[],[457,269],[446,448],[449,90],[269,46,514],[46,246,514],[46,503,514],[446,445],[445,269],[458,450]]),
([w0,w1,w177,w180,w3,w67,w147,w164],[[440,441],[442,90],[105],[442,90],[442,90],[447,90],[447,90],[452,443,444],[105],[452,445,453],[454,503],[452,105,46],[469,450,451],[105],[443,464],[444,455],[456,504],[443,451],[457,269],[446,104,87],[],[90,450,242],[446,445],[457,269],[445,269],[446,105,246],[458,450],[105,450,503]]),
([w0,w1,w177,w180,w3,w67,w164],[[440,441,46],[442,46,444,504],[447,46,448,90],[269,445],[442,46,246,514],[447,46,450,503],[452,46,444,504],[452,46,448,90],[269,453],[454,46,273,514],[469,46,450,503],[456,465,504],[269,453],[444,455,273,246],[443,451,503],[269,457],[446,448,273,246],[449,90,450,503],[269,445],[269,445],[458,450,273,246]]),
([w0,w1,w177,w182,w5,w3,w67,w147],[[440,441],[442,46],[447,46],[],[442,46],[442,46],[447,46],[452,46],[469,46],[],[452,46],[454,46],[452,46],[443,451],[],[443,464],[444,455],[456,465],[],[445,270],[458,450],[449,90],[270,46,514],[46,248,514],[46,90,514],[446,445],[457,270],[446,448]]),
([w0,w1,w177,w182,w3,w67,w147,w164],[[440,441],[442,443,444],[447,46,242],[442,445,453],[442,505],[447,448,449],[447,46,242],[452,443,444],[469,503],[452,445,453],[454,446,242],[452,448,449],[469,503],[443,12,242],[443,464],[444,455],[456,465],[443,503],[445,270],[458,242],[449,242],[],[446,445],[457,270],[445,270],[446,448],[458,242],[449,242]]),
([w0,w1,w177,w182,w3,w67,w147],[[440,441,46],[442,46,444,504],[447,46,450,242],[270,445],[442,46,248,514],[447,46,448,90],[452,46,444,504],[469,46,450,503],[270,453],[454,46,242,514],[452,46,448,90],[443,451,503],[270,453],[444,455,248,242],[456,465,504],[270,445],[458,450,242],[449,90,450,242],[270,445],[270,457],[446,448,242]]),
([w0,w1,w177,w3,w67,w147,w164,w285],[[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[],[452,46],[452,46],[454,46],[452,46],[469,46],[],[443,464],[444,455],[456,465],[443,451],[],[446,445],[457,89],[445,89],[46,89,514],[446,448],[458,450],[46,87],[449,90],[46,90,514],[]]),
([w0,w1,w177,w227,w3,w67,w147,w164],[[440,441],[12],[447,46,503],[442,445,453],[442,446,87],[447,504],[447,450,451],[12],[452,46,503],[452,445,453],[454,505],[452,449,105],[469,450,451],[105],[443,464],[455,466],[456,465],[443,451],[457,103,274],[446,87],[],[451,242,227],[446,445],[457,274],[445,274],[446,471],[458,450],[449,105]]),
([w0,w1,w177,w278,w3,w67,w147,w164],[[440,441],[12],[447,46,242],[442,445,453],[442,446,87],[447,448,449],[447,451,242],[12],[469,503],[452,445,453],[454,446,242],[452,448,449],[469,503],[242,29,504],[443,464],[444,455],[456,465],[443,451],[445,103,242],[458,87],[465,242],[],[446,445],[457,448,275],[445,275],[446,448],[458,87],[449,242]]),
([w0,w1,w177,w293,w3,w67,w147,w164],[[440,441],[12],[],[442,46],[442,46],[447,46],[447,46],[12],[12],[452,46],[454,46],[452,46],[469,46],[],[443,464],[455,87],[456,465],[443,451],[46,89,514],[46,87],[46,90,514],[46,242,514],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w177,w217,w3,w67,w147,w164],[[440,441],[12],[12],[442,445,453],[442,446,87],[447,448,449],[447,450,451],[12],[],[452,445,453],[87,505,514],[452,448,449],[469,450,451],[],[464,444,276],[444,455],[466,465],[444,451],[464,276],[455,87],[465,105,503],[451,242,227],[446,445],[457,276],[445,276],[446,448],[458,450],[449,450,451]]),
([w0,w1,w207,w177,w3,w67,w147,w164],[[440,441],[447,46,503],[442,443,466],[442,445,453],[442,504],[447,504],[447,450,451],[452,46,503],[452,443,466],[452,445,453],[454,505],[452,449,105],[469,450,451],[],[457,103,277],[446,104,87],[],[451,242,227],[443,464],[455,466],[105],[443,451],[446,445],[457,277],[445,277],[446,471],[458,450],[449,105]]),
([w0,w1,w310,w177,w3,w67,w147,w164],[[440,441],[447,46,242],[442,443,444],[442,445,453],[442,505],[447,448,449],[447,451,242],[469,503],[452,443,444],[452,445,453],[454,446,242],[452,448,449],[469,503],[],[445,103,242],[458,242],[465,242],[],[443,464],[444,455],[456,465],[443,451],[446,445],[457,448,278],[445,278],[446,448],[458,242],[449,242]]),
([w0,w1,w177,w3,w67,w147,w164,w311],[[440,441],[442,443,444],[442,445,453],[442,504],[447,448,449],[447,450,451],[442,12,46],[452,443,444],[452,445,453],[454,446,227],[452,448,449],[469,450,451],[452,12,227],[443,464],[444,455],[456,465],[443,451],[],[446,445],[457,448,279],[445,279],[453,279],[446,448],[458,450],[455,227],[449,267],[449,267],[]]),
([w0,w1,w177,w3,w67,w279,w147,w164],[[440,441],[442,443,444],[442,445,453],[442,505],[447,46,242],[447,448,449],[447,450,90],[452,443,444],[452,445,453],[454,446,242],[472,46,267],[452,448,449],[469,450,242],[443,464],[444,455],[456,242,267],[456,448,449],[443,450,242],[446,445],[445,103,242],[457,448,280],[445,280],[470,242],[446,448],[458,450],[],[],[105]]),
([w0,w1,w209,w178,w5,w2,w67,w164],[[440,441],[467,89],[111],[],[442,89],[442,89],[447,89],[452,448,449],[111],[],[452,443,444],[454,503],[469,450,451],[],[],[466,465],[446,448],[449,450,451],[],[443,504],[446,457],[89,503,514],[89,504,514],[89,281,514],[89,503,514],[444,455],[443,451],[458,450]]),
([w0,w1,w211,w178,w5,w2,w67,w147],[[440,441],[467,89],[116],[],[442,89],[442,89],[447,89],[469,450,451],[116],[],[452,443,444],[454,503],[452,448,449],[],[],[443,451],[458,450],[449,450,451],[],[443,445,453],[446,445],[89,503,514],[89,504,514],[89,282,514],[89,503,514],[444,455],[456,465],[446,448]]),
([w0,w1,w178,w284,w5,w2,w147,w164],[[440,441],[110],[442,46],[],[442,46],[447,46],[447,46],[110],[454,46],[],[452,46],[452,46],[469,46],[110],[],[443,464],[457,89],[445,89],[],[444,455],[446,448],[458,450],[46,244,514],[46,90,514],[46,503,514],[456,465],[443,451],[449,90]]),
([w0,w1,w178,w284,w2,w147,w164],[[440,441,46],[110],[106,446],[244,444],[447,46,448,90],[447,46,450,503],[110],[106,454,514],[244,443],[452,46,448,90],[469,46,450,503],[110],[244,443],[457,89,503,514],[445,89,503,514],[106,446],[106,446],[106,458],[244,443],[244,443],[449,90,450,503]]),
([w0,w1,w178,w180,w5,w2,w67,w164],[[440,441],[111],[447,46],[],[442,46],[442,46],[447,46],[111],[452,46],[],[452,46],[454,46],[469,46],[111],[],[443,464],[446,445],[445,89],[],[456,465],[446,448],[449,90],[46,504,514],[46,283,514],[46,503,514],[444,455],[443,451],[458,450]]),
([w0,w1,w178,w180,w2,w67,w147,w164],[[440,441],[111],[109],[442,90],[442,90],[447,90],[447,90],[111],[109],[452,443,444],[454,503],[452,109,46],[469,450,451],[111],[443,464],[446,445],[457,111,109],[445,503],[456,504],[446,106,108],[],[90,450,243],[444,455],[456,504],[443,451],[446,283,109],[458,450],[109,450,503]]),
([w0,w1,w178,w180,w2,w67,w164],[[440,441,46],[111],[447,46,448,90],[442,46,444,504],[442,46,283,514],[447,46,450,503],[111],[452,46,448,90],[452,46,444,284],[454,46,285,514],[469,46,450,503],[111],[443,464,504],[446,445,283,285],[445,89,503,514],[456,465,504],[446,448,283,285],[449,90,450,503],[444,455,284,283],[443,451,503],[458,450,283,285]]),
([w0,w1,w178,w182,w5,w2,w67,w147],[[440,441],[116],[447,46],[],[442,46],[442,46],[447,46],[116],[469,46],[],[452,46],[454,46],[452,46],[116],[],[443,464],[446,445],[457,89],[],[443,451],[458,450],[449,90],[46,504,514],[46,286,514],[46,90,514],[444,455],[456,465],[446,448]]),
([w0,w1,w178,w182,w2,w67,w147,w164],[[440,441],[116],[447,46,243],[442,443,444],[442,505],[447,448,449],[447,46,243],[116],[469,503],[452,443,444],[454,446,243],[452,448,449],[469,503],[116],[443,464],[446,445],[457,503],[445,116,89],[443,107,243],[458,243],[449,243],[],[444,455],[456,465],[443,243,287],[446,448],[458,243],[449,243]]),
([w0,w1,w178,w182,w2,w67,w147],[[440,441,46],[116],[447,46,450,243],[442,46,444,504],[442,46,286,514],[447,46,448,90],[116],[469,46,450,503],[452,46,444,287],[454,46,243,514],[452,46,448,90],[116],[443,464,504],[446,445,286,89],[457,89,503,514],[443,451,287,243],[458,450,243],[449,90,450,243],[444,455,287,286],[456,465,504],[446,448,243]]),
([w0,w1,w178,w2,w67,w147,w164,w285],[[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[],[452,46],[452,46],[454,46],[452,46],[469,46],[],[443,464],[446,445],[457,89],[445,89],[],[444,455],[456,465],[443,451],[46,504,514],[446,448],[458,450],[46,106],[449,90],[46,90,514],[]]),
([w0,w1,w312,w178,w2,w67,w147,w164],[[440,441],[442,46,503],[103],[442,504],[442,446,244],[447,448,449],[447,450,451],[452,46,503],[103],[452,443,107],[454,505],[452,448,449],[469,450,451],[],[],[446,244],[465,504],[451,243,230],[107],[446,474],[504,448,514],[453,504],[455,244],[456,465],[443,451],[446,448],[458,450],[449,450,451]]),
([w0,w1,w209,w178,w2,w67,w147,w164],[[440,441],[467,504],[111],[442,443,444],[442,504],[447,504],[447,450,451],[452,503],[111],[452,443,444],[454,503],[452,503],[469,450,451],[],[466,504],[446,106,108],[],[450,451,243,230],[443,504],[446,457],[109],[503,450,514],[444,455],[456,504],[443,451],[446,281,109],[458,450],[109,450,503]]),
([w0,w1,w209,w178,w2,w67,w164],[[440,441,503],[467,89,448,504],[111],[442,89,444,504],[442,89,281,514],[447,89,450,503],[452,503,448,449],[111],[452,506,443,444],[454,446,281,288,514],[469,503,450,451],[],[466,465,504],[446,448,281,288],[449,503,450,451],[443,504,457,514],[446,457,281,288],[450,503,457,514],[444,455,281,288],[443,451,503],[458,450,281,288]]),
([w0,w1,w211,w178,w2,w67,w147,w164],[[440,441],[467,46,243],[116],[442,443,444],[442,506],[447,448,449],[447,89,243],[469,503],[116],[452,443,444],[454,446,243],[452,448,449],[469,503],[],[443,107,243],[458,243],[449,243],[],[443,445,453],[446,445],[243,503,514],[445,89],[444,455],[456,465],[443,243,289],[446,448],[458,243],[449,243]]),
([w0,w1,w211,w178,w2,w67,w147],[[440,441,503],[467,89,450,243],[116],[442,89,444,504],[442,89,282,514],[447,89,448,504],[469,503,450,451],[116],[452,506,443,444],[454,446,282,243,514],[452,503,448,449],[],[443,451,289,243],[458,450,243],[449,243,450,451],[443,289,453,504],[446,445,282,89],[448,243,503,514],[444,455,289,282],[456,465,504],[446,448,243]]),
([w0,w1,w178,w2,w67,w147,w164,w313],[[440,441],[442,89],[442,89],[442,89],[447,89],[447,89],[442,89],[452,445,453],[452,443,444],[454,446,230],[452,448,449],[469,450,451],[452,13,89],[443,464],[446,445],[457,89],[445,89],[],[444,455],[456,465],[443,451],[443,504],[446,448],[458,450],[446,230],[449,268],[89,268,514],[]]),
([w0,w1,w178,w227,w2,w67,w147,w164],[[440,441],[118],[447,46,503],[442,443,466],[442,446,244],[447,504],[447,450,451],[118],[452,46,503],[452,443,466],[454,505],[452,449,109],[469,450,451],[457,504],[443,464],[446,445],[457,504],[445,504],[],[446,244],[],[451,243,230],[455,466],[107],[443,451],[446,471],[458,450],[449,109]]),
([w0,w1,w178,w278,w2,w67,w147,w164],[[440,441],[119],[447,46,243],[442,443,444],[442,446,244],[447,448,449],[447,451,243],[119],[469,503],[452,443,444],[454,446,243],[452,448,449],[469,503],[445,89,243],[443,464],[446,445],[457,503],[445,451,243],[],[458,244],[465,243],[],[444,455],[456,465],[107],[446,448],[458,244],[449,243]]),
([w0,w1,w178,w2,w67,w279,w147,w164],[[440,441],[121],[442,443,444],[442,505],[447,46,243],[447,448,449],[447,450,90],[121],[452,443,444],[454,446,243],[472,46,268],[452,448,449],[469,450,243],[443,464],[446,445],[445,89,243],[457,503],[445,450,243],[444,455],[456,107,243],[456,448,449],[443,450,243],[470,243],[446,448],[458,450],[],[],[109]]),
([w0,w1,w284,w180,w5,w2,w3,w164],[[440,441],[442,46],[447,46],[],[442,46],[442,46],[447,46],[454,46],[452,46],[],[452,46],[452,46],[469,46],[446,448],[],[444,455],[446,445],[458,450],[],[456,465],[457,89],[449,90],[46,246,514],[46,89,514],[46,503,514],[443,464],[443,451],[445,89]]),
([w0,w1,w284,w180,w2,w3,w147,w164],[[440,441],[442,90],[447,90],[442,90],[442,90],[447,90],[447,90],[454,503],[452,46,90],[452,443,444],[452,445,453],[452,46,90],[469,450,451],[446,112],[444,455],[446,445],[446,112],[458,450],[456,246],[457,110,290],[],[90,450,86],[443,464],[456,246],[443,451],[457,290],[445,290],[90,450,503]]),
([w0,w1,w284,w180,w2,w3,w164],[[440,441,46],[112,446],[447,46,448,90],[246,444],[290,445],[447,46,450,503],[112,454,514],[452,46,448,90],[246,443],[290,453],[469,46,450,503],[112,446],[112,446],[290,445],[112,458],[246,443],[290,457],[449,90,450,503],[290,453],[246,443],[290,445]]),
([w0,w1,w284,w182,w5,w2,w3,w147],[[440,441],[442,46],[447,46],[],[442,46],[442,46],[447,46],[454,46],[469,46],[],[452,46],[452,46],[452,46],[458,450],[],[444,455],[446,445],[446,448],[],[443,451],[445,89],[449,90],[46,248,514],[46,89,514],[46,90,514],[443,464],[456,465],[457,89]]),
([w0,w1,w284,w182,w2,w3,w147,w164],[[440,441],[86],[447,46,86],[442,443,444],[442,445,453],[447,448,449],[447,46,86],[86],[469,503],[452,443,444],[452,445,453],[452,448,449],[469,503],[458,117],[444,455],[446,445],[446,448],[458,117],[443,248],[445,110,86],[449,86],[],[443,464],[456,465],[443,248],[457,448,291],[445,291],[449,86]]),
([w0,w1,w284,w182,w2,w3,w147],[[440,441,46],[117,446],[447,46,450,86],[248,444],[291,445],[447,46,448,90],[117,454,514],[469,46,450,503],[248,443],[291,453],[452,46,448,90],[117,458],[117,446],[291,445],[117,446],[248,443],[291,445],[449,90,450,86],[291,453],[248,443],[291,457]]),
([w0,w1,w180,w182,w2,w3,w67,w147],[[440,441],[86],[447,90],[442,90],[442,90],[442,90],[447,90],[86],[469,450,451],[452,443,444],[452,445,453],[454,446,86],[452,46,90],[90,10],[456,504],[457,116,292],[446,86],[],[443,451],[445,292],[458,450],[90,450,86],[443,464],[444,455],[456,504],[446,445],[457,292],[446,86]]),
([w0,w1,w180,w182,w5,w2,w3,w67],[[440,441],[447,46],[447,46],[],[442,46],[442,46],[442,46],[452,46],[469,46],[],[452,46],[452,46],[454,46],[449,90],[],[456,465],[457,292],[446,448],[],[443,451],[445,292],[458,450],[46,504,514],[292,46,514],[46,293,514],[443,464],[444,455],[446,445]]),
([w0,w1,w180,w182,w2,w3,w67,w164],[[440,441],[86],[447,46,86],[442,443,444],[442,445,453],[442,505],[447,46,86],[86],[469,503],[452,443,444],[452,445,453],[454,446,86],[469,503],[449,16,22],[456,465],[457,292],[446,448],[449,90,86],[443,113,86],[445,292],[458,86],[],[443,464],[444,455],[443,86,294],[446,445],[445,292],[458,86]]),
([w0,w1,w180,w182,w2,w3,w67],[[440,441,46],[447,46,448,90],[447,46,450,86],[442,46,444,504],[292,445],[442,46,293,514],[452,46,448,90],[469,46,450,503],[452,46,444,294],[292,453],[454,46,86,514],[449,90,450,86],[456,465,504],[292,457],[446,448,293,90],[443,451,294,86],[292,445],[458,450,86],[292,453],[444,455,294,293],[292,445]]),
([w0,w1,w180,w193,w2,w3,w67,w164],[[461,441],[16],[],[447,46],[467,46],[447,46],[447,46],[16],[16],[452,46],[452,46],[454,46],[469,46],[],[456,465],[457,89],[446,471],[449,90],[466,504],[457,89],[46,112],[46,450,86],[443,464],[444,455],[443,451],[446,445],[445,89],[458,450]]),
([w0,w1,w180,w188,w2,w3,w67,w164],[[440,441],[16],[16],[442,90],[442,90],[442,90],[447,90],[16],[],[452,443,444],[452,445,453],[472,446,53],[472,450,451],[],[456,448,22],[457,22],[446,448],[90,448],[456,505],[90,22,514],[446,53],[90,86,514],[443,464],[444,455],[443,451],[446,445],[445,22],[458,450]]),
([w0,w1,w180,w278,w2,w3,w67,w164],[[440,441],[86],[447,46,86],[442,443,444],[442,445,453],[442,446,246],[447,451,86],[86],[469,503],[452,443,444],[452,445,453],[454,446,86],[469,451,25],[465,25],[456,465],[457,448,25],[446,448],[449,25],[],[445,111,86],[458,246],[],[443,464],[444,455],[113],[446,445],[445,451,86],[458,246]]),
([w0,w1,w182,w2,w3,w67,w147,w285],[[440,441],[68],[442,46],[442,46],[442,46],[447,46],[],[68],[452,46],[452,46],[454,46],[452,46],[],[443,451],[445,89],[458,450],[449,90],[],[443,464],[444,455],[456,465],[46,502,514],[446,445],[457,89],[46,89,514],[446,448],[46,117],[46,90,514]]),
([w0,w1,w5,w314,w3,w67,w147,w164],[[440,441],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[452,46],[452,46],[454,46],[452,46],[469,46],[46,12,504],[46,89,514],[46,66],[46,25],[46,242,514],[443,464],[444,455],[456,465],[443,451],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w5,w2,w315,w67,w147,w164],[[440,441],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[452,46],[452,46],[454,46],[452,46],[469,46],[46,504,514],[46,13,89],[46,66],[46,25],[46,243,514],[443,464],[444,455],[456,465],[443,451],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w5,w2,w3,w67,w316,w164],[[440,441],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[452,46],[452,46],[454,46],[452,46],[469,46],[46,504,514],[46,89,514],[46,66],[46,22],[46,86,514],[443,464],[444,455],[456,465],[443,451],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w8,w0,w1,w2,w3,w67,w147,w306],[[],[452,504],[],[464,56,295],[455,210],[465,131],[451,29],[441,473],[65],[442,445,453],[442,446,210],[447,448,449],[447,450,451],[452,444,46],[452,445,453],[454,446,130],[452,448,449],[469,450,451],[464,295],[444,455],[466,465],[444,451],[446,445],[457,295],[445,295],[446,448],[458,450],[449,131]]),
([w8,w0,w217,w2,w3,w167,w147,w164],[[],[],[],[464,296],[452,87,297],[465,504],[451,298,299],[87],[87],[442,445,453],[441,460],[447,448,449],[447,450,451],[87,454,504],[454,464],[87],[472,465],[454,451],[464,296],[452,297],[466,465],[444,451],[452,474],[457,296],[445,296],[452,471],[469,297],[449,450,451]]),
([w0,w16,w1,w217,w3,w67,w147,w164],[[442,46],[440,46],[12],[442,46],[442,46],[447,46],[447,46],[],[],[46,444],[444,46],[466,46],[444,46],[],[452,46],[46,87,514],[452,46],[469,46],[443,464],[455,87],[456,465],[443,451],[446,445],[457,448,300],[445,300],[446,448],[458,450],[449,450,451]]),
([w0,w1,w217,w2,w3,w167,w147,w164],[[440,504],[87],[442,444,46],[442,445,453],[460,504],[447,448,449],[447,450,451],[],[87,46,514],[296,453],[],[505,448,449],[450,451,298,299],[87,505,514],[464,296],[87],[465,50,53],[451,10,66],[464,296],[455,297],[466,465],[444,451],[446,474],[457,296],[445,296],[446,471],[458,297],[449,450,451]]),
([w0,w217,w2,w3,w167,w147,w164],[[87],[87,444],[296,445],[297,441],[447,504,448,449],[447,450,451,298,299],[87,454,514],[296,453],[87],[472,465,504],[454,451,298,299],[296,453],[297,452],[87,466],[87,444],[296,464],[296,457],[296,445],[297,452],[297,452],[449,298,450,451]]),
([w0,w1,w177,w3,w67,w147,w164],[[440,441,46],[12],[442,46,445,89],[87,446],[447,46,448,90],[447,46,450,503],[12],[452,46,445,89],[87,454,514],[452,46,448,90],[469,46,450,503],[443,464,89,301],[87,446],[456,465,504],[443,451,503],[301,445],[301,457],[301,445],[87,446],[87,458],[449,90,450,503]]),
([w0,w1,w317,w2,w3,w67,w147,w164],[[440,441],[440,46,41],[442,443,444],[442,445,453],[442,446,302],[447,448,449],[447,450,451],[],[452,443,444],[452,445,453],[302,53],[452,448,449],[25,451],[302,443],[464,22],[446,302],[22,448],[451,25],[443,464],[444,455],[456,465],[443,451],[446,445],[457,22],[445,22],[446,448],[458,450],[449,22]]),
([w8,w0,w1,w293,w3,w67,w147,w164],[[],[452,46],[],[443,464],[455,87],[456,465],[443,451],[441,46],[],[442,46],[442,46],[447,46],[447,46],[12],[452,46],[454,46],[452,46],[469,46],[46,89,514],[444,46],[466,46],[444,46],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w8,w0,w16,w1,w3,w294,w147,w164],[[],[46,505,514],[452,46],[443,464],[455,443,303],[456,465],[443,451],[442,46],[473,46],[442,46],[442,46],[447,46],[447,46],[],[46,444],[],[466,46],[444,46],[452,46],[18],[452,46],[469,46],[446,474],[457,448,304],[445,304],[446,471],[458,303],[449,450,451]]),
([w8,w0,w16,w1,w3,w167,w147,w164],[[],[46,505,514],[46,505,514],[443,464],[455,303],[456,465],[443,451],[442,46],[473,46],[442,46],[460,46],[447,46],[447,46],[],[46,444],[],[466,46],[444,46],[454,46],[],[472,46],[454,46],[446,474],[457,448,305],[445,305],[446,471],[458,303],[449,450,451]]),
([w8,w192,w0,w1,w2,w3,w147,w164],[[72],[],[441,504],[],[464,176,306],[465,53,10],[451,10,11],[],[49],[455,444,49],[446,474],[446,471],[458,504],[441,460],[49],[306,445],[504,448,449],[450,451,460,88],[49,454,46],[454,445,453],[472,448,449],[454,450,451],[464,306],[466,465],[444,451],[457,306],[445,306],[449,450,451]]),
([w0,w1,w318,w2,w3,w67,w147,w164],[[461,441],[179],[442,444,179],[442,445,453],[442,446,307],[447,504],[447,450,451],[452,4,308],[452,444,46],[452,445,453],[454,505],[452,449,308],[469,450,451],[466,179],[457,1,309],[455,307],[465,308],[451,29,10],[464,309],[444,455],[466,465],[444,451],[446,445],[457,309],[445,309],[446,471],[458,450],[449,308]]),
([w8,w0,w1,w2,w3,w67,w147,w298],[[],[452,505],[],[464,183,310],[455,130],[465,131],[451,29],[473,468],[182],[442,445,453],[442,446,311],[447,505],[447,450,451],[452,444,46],[452,445,453],[454,446,130],[452,449,131],[469,450,451],[464,310],[444,455],[466,465],[451,29],[446,445],[457,310],[453,310],[446,471],[458,450],[449,131]]),
([w0,w1,w319,w2,w3,w67,w147,w164],[[461,441],[184],[442,444,184],[442,445,453],[442,446,312],[447,448,449],[447,451,88],[452,46,504],[452,444,46],[452,445,453],[454,446,88],[452,448,449],[469,505],[88],[445,1,313],[455,312],[465,88],[451,88],[464,313],[444,455],[466,465],[444,451],[446,445],[457,313],[445,313],[446,448],[458,312],[449,88]]),
([w320,w0,w1,w2,w3,w67,w147,w164],[[],[469,46,10],[],[464,1,314],[458,130],[465,131],[29,450],[440,441],[442,443,444],[442,445,453],[442,446,315],[447,448,449],[447,450,451],[452,443,444],[452,445,453],[454,446,130],[452,448,449],[469,450,451],[443,464],[444,455],[456,465],[443,451],[446,445],[457,314],[445,314],[446,448],[458,450],[449,131]]),
([w8,w0,w1,w301,w3,w67,w147,w164],[[],[452,505],[130],[443,464],[455,143],[456,465],[443,451],[473,468],[442,444,46],[442,445,453],[442,446,143],[447,448,449],[447,450,451],[143],[452,445,453],[454,446,130],[452,448,449],[469,450,451],[464,444,316],[458,444],[466,465],[143],[446,445],[457,316],[445,316],[446,448],[458,450],[449,131]]),
([w192,w0,w1,w289,w2,w3,w147,w164],[[],[7],[],[49,444],[474,146,317],[471,147,507],[450,86,66,508,514],[460,454,7],[15],[475,443,444],[317,445],[448,449,460,507],[450,451,460,86],[],[49,443],[454,445,453],[472,448,449],[454,450,451],[49,508,514],[474,317],[471,53,10],[450,451,10,11],[443,464],[456,465],[443,451],[457,317],[445,317],[449,450,451]]),
([w165,w0,w1,w289,w2,w3,w147,w164],[[],[472,503],[446,507],[456,125],[445,453,146,318],[],[450,451,86,66],[440,504],[507,53,442],[442,443,444],[442,445,453],[147],[447,450,451],[],[125,443],[454,445,453],[472,448,46],[454,450,451],[455,507],[446,474],[446,507],[458,450,451],[443,464],[456,125],[443,451],[457,318],[445,318],[147,448]]),
([w274,w0,w1,w289,w2,w3,w147,w164],[[],[454,503],[458,15,86],[443,127],[453,146,86],[449,86],[],[440,503],[86],[442,443,444],[442,445,453],[447,448,449],[447,46],[],[127,443],[454,445,453],[472,448,449],[454,450,46],[455,503],[446,474],[446,471],[458,450,86],[443,464],[456,465],[443,127],[457,448,319],[445,319],[449,86]]),
([w0,w1,w289,w2,w3,w147,w164,w275],[[461,46],[68],[447,46],[467,46],[447,46],[447,46],[],[],[46,129],[454,46],[472,46],[454,46],[46,454,514],[455,508],[446,474],[446,471],[458,451,66],[46,10,508],[443,464],[456,465],[443,451],[444,129],[457,448,320],[445,320],[445,320],[449,451,321],[46,448,321],[]]),
([w0,w168,w1,w289,w2,w3,w147,w164],[[447,46],[440,46],[460,46],[442,46],[442,46],[447,46],[447,46],[],[],[466,139],[457,146,46],[],[46,66,514],[],[46,139],[454,46],[147],[454,46],[455,503],[446,474],[446,471],[458,450,451],[443,464],[456,465],[443,451],[457,449,322],[445,322],[449,147]]),
([w0,w276,w1,w289,w2,w3,w147,w164],[[447,46],[440,46],[86],[442,46],[442,46],[447,46],[447,46],[],[],[444,141],[445,146,46],[46,147],[],[],[46,141],[454,46],[472,46],[454,46],[455,503],[446,474],[446,471],[458,503],[443,464],[456,465],[443,451],[457,448,323],[445,323],[449,86]]),
([w0,w1,w289,w2,w3,w147,w164,w277],[[440,503],[68],[442,443,444],[442,445,453],[447,448,449],[447,450,46],[440,503],[],[143,443],[454,445,453],[472,448,449],[454,46],[],[455,503],[446,474],[446,471],[458,503],[143],[443,464],[456,465],[443,143],[443,143],[457,448,324],[445,324],[453,324],[449,321],[449,321],[]]),
([w0,w1,w321,w289,w3,w147,w164],[[440,503,454,514],[442,443,444,509],[460,508,455,514],[442,445,453,325],[447,448,449,507,326],[447,508,450,451],[18],[],[325,453],[472,503,448,449],[454,503,450,451],[],[325,453],[456,448,449,326,510],[443,503,450,451],[325,464],[471,326,503,514],[455,450,503,451,514],[325,457],[325,445],[449,326,450,503]]),
([w0,w1,w322,w289,w2,w3,w147,w164],[[440,503],[447,46,507],[460,446,53],[442,443,444],[442,445,453],[447,465,507],[447,450,451],[37],[],[139,443],[454,445,453],[472,465,147],[454,450,451],[],[456,139],[457,146,327],[],[503,450,514],[139,503,514],[446,474],[147],[458,450,451],[443,464],[456,465],[443,451],[457,327],[445,327],[147,450,503]]),
([w0,w1,w323,w289,w2,w3,w147,w164],[[440,503],[447,46,86],[86],[442,443,444],[442,445,453],[447,448,449],[447,451,86],[100],[],[141,443],[454,445,453],[472,448,449],[454,503],[],[443,141],[445,146,86],[449,86],[],[455,503],[446,474],[446,471],[458,503],[443,464],[456,465],[443,451],[457,448,328],[445,328],[449,86]]),
([w0,w1,w289,w2,w3,w147,w164,w324],[[440,503],[68],[442,443,444],[442,445,453],[447,448,449],[447,450,66],[66,15],[],[143,443],[454,445,453],[472,448,449],[454,503],[],[143,503,514],[458,474],[470,471],[458,503],[],[443,464],[456,465],[443,143],[143,66,514],[457,448,329],[445,329],[329,66,514],[449,321],[66,321,514],[]]),
([w0,w1,w289,w2,w3,w279,w147,w164],[[440,503],[86],[442,443,444],[442,445,453],[447,46,86],[447,448,449],[447,450,321],[],[145,443],[454,445,453],[472,46,321],[472,448,449],[454,450,86],[455,503],[446,474],[470,86,321],[446,503],[458,450,86],[443,464],[456,145],[456,145],[443,145],[445,146,86],[457,448,330],[445,330],[],[],[147]]),
([w68,w0,w1,w188,w2,w3,w147,w164],[[],[472,503],[446,158],[455,158],[446,474],[446,158],[458,158],[441,460],[90,442,21],[442,90],[442,90],[447,90],[447,90],[],[452,443,444],[452,445,453],[452,448,46],[472,450,451],[456,302],[90,331,514],[90,448,514],[90,10],[443,464],[456,302],[443,451],[457,331],[445,331],[90,448]]),
([w68,w165,w0,w168,w1,w2,w3,w164],[[21],[],[46,332,514],[454,46],[455,332],[446,474],[458,332],[],[46,90,514],[452,46],[456,465],[216,445,449],[449,216],[447,46],[468,46],[442,46],[442,46],[447,46],[],[466,448,46],[457,216],[46,149,514],[452,46],[452,46],[469,46],[443,464],[443,451],[445,216]]),
([w68,w0,w1,w290,w2,w3,w147,w164],[[],[454,503],[458,2,333],[455,333],[446,474],[446,471],[458,333],[468,460],[442,66,46,503],[442,443,444],[442,445,453],[447,448,449],[447,450,46],[],[469,443,444],[469,445,453],[472,448,449],[469,450,46],[443,18,334],[453,20,335],[449,10],[10,450],[443,464],[456,465],[443,334],[457,335],[445,335],[449,10]]),
([w68,w274,w0,w1,w2,w3,w147,w275],[[11],[],[454,46],[455,66],[446,474],[446,471],[],[],[469,46],[443,451],[453,89],[449,90],[],[441,46],[447,46],[467,46],[447,46],[],[452,46],[452,46],[452,46],[441,46],[443,464],[456,465],[444,450,336],[457,89],[445,89],[46,450]]),
([w68,w0,w291,w1,w2,w3,w147,w164],[[],[46,10],[46,66,514],[455,66],[446,474],[446,471],[458,66],[460,46],[441,460],[447,46],[467,46],[447,46],[447,46],[],[444,46,18],[445,20,46],[46,21],[46,66],[46,441],[46,441],[46,441],[462,46],[443,464],[456,465],[443,451],[457,448,337],[445,337],[449,152]]),
([w0,w168,w1,w325,w2,w3,w147,w164],[[447,46],[461,468],[216],[442,46],[442,46],[447,46],[447,46],[],[],[466,139],[457,216],[],[46,149,514],[37],[452,46],[452,46],[147],[469,46],[455,466],[446,457],[37],[458,450,149],[443,464],[456,465],[443,451],[457,216],[445,216],[449,147]]),
([w0,w1,w325,w2,w3,w147,w164],[[461,468,46],[447,46,3,508],[139,444],[442,46,445,338],[147,442,514],[447,46,450,86],[37],[139,443],[338,453],[147,449],[469,46,450,149],[139,466],[338,457],[37],[458,450,86,149,514],[338,453],[147,449],[139,443],[338,457],[338,445],[147,449]]),
([w68,w0,w1,w193,w2,w3,w147,w164],[[],[454,46],[],[455,180],[446,474],[446,471],[458,180],[441,460],[],[447,46],[467,46],[447,46],[447,46],[468,46],[452,46],[452,46],[452,46],[469,46],[466,307],[457,89],[46,90,514],[46,10],[443,464],[456,465],[443,451],[457,89],[445,89],[449,90]]),
([w68,w0,w168,w1,w2,w3,w147,w298],[[],[46,311,514],[454,46],[455,311],[446,474],[446,471],[458,311],[447,46],[468,460],[442,46],[442,46],[447,46],[447,46],[],[466,311],[457,216],[],[],[452,46],[452,46],[152],[469,46],[443,464],[456,465],[443,451],[457,216],[453,216],[449,216]]),
([w68,w0,w1,w2,w3,w147,w298],[[],[311,454,514],[311,455],[311,446],[311,446],[311,458],[468,460,46],[311,444],[442,46,445,339],[152,442,514],[66,450],[311,443],[339,453],[152,449],[66,451],[339,453],[311,443],[311,443],[339,457],[339,453],[66,450]]),
([w0,w1,w326,w2,w3,w147,w164],[[461,441,46],[10],[141,444],[442,46,445,340],[10,448],[10,451],[100],[141,443],[340,453],[10,449],[10,469,514],[141,444],[340,445],[10,448],[100],[340,453],[141,443],[141,443],[340,457],[340,445],[10,449]]),
([w68,w0,w1,w299,w2,w3,w147,w164],[[],[454,46],[],[455,312],[446,474],[446,471],[458,312],[441,460],[],[447,46],[467,46],[447,46],[447,46],[441,46],[452,46],[452,46],[452,46],[469,46],[444,312],[445,89],[46,448,90],[46,10],[443,464],[456,465],[443,451],[457,89],[445,89],[449,90]]),
([w68,w0,w276,w1,w2,w3,w147,w277],[[],[46,66,514],[454,46],[455,66],[446,474],[446,471],[458,66],[447,46],[460,46],[442,46],[442,46],[447,46],[46,66,514],[],[444,450,46],[445,450,46],[46,152],[],[469,46],[469,46],[472,46],[],[443,464],[456,465],[443,451],[457,448,341],[453,341],[449,10]]),
([w68,w300,w0,w1,w2,w3,w147,w164],[[11],[],[454,503],[455,315],[446,474],[446,471],[458,315],[],[468,46,10],[443,315],[453,20,342],[449,152],[66,450],[441,503],[315,444],[342,445],[152,448],[66,450],[469,443,444],[469,445,453],[472,448,449],[469,450,46],[443,464],[456,465],[443,315],[457,342],[445,342],[449,152]]),
([w68,w300,w1,w2,w3,w147,w164],[[11],[315,440],[315,455],[342,445],[315,446],[315,458],[468,460,503],[315,443],[342,445],[152,448],[66,450],[315,443],[342,453],[152,449],[66,469,514],[342,453],[315,443],[315,443],[342,457],[342,445],[66,450]]),
([w165,w0,w1,w215,w2,w67,w147,w164],[[],[452,157,22],[157],[456,90,22],[446,90,22],[],[90,22],[440,441],[442,90],[442,90],[442,90],[109],[447,90],[157],[452,443,444],[454,446,343],[452,448,22],[469,450,451],[464,443,444],[446,445],[457,448,22],[445,507],[444,455],[456,448,22],[443,451],[446,448],[458,450],[109,448]]),
([w0,w1,w188,w2,w3,w167,w147,w164],[[440,503],[86],[442,443,444],[442,445,453],[460,505],[447,448,46],[447,450,451],[],[472,444,443,302],[472,445,453,344],[],[472,448,46],[472,450,451],[456,505],[503,445,514],[446,53],[53,448],[86,450],[443,464],[455,53],[456,448,53],[443,451],[446,474],[457,448,53],[445,450,86],[446,53],[458,53],[53,451,86]]),
([w0,w168,w1,w188,w2,w3,w67,w164],[[447,46],[440,46],[16],[442,46],[442,46],[442,46],[447,46],[],[],[466,448,46],[457,22],[448,46],[46,25,514],[],[452,46],[452,46],[472,46],[472,46],[456,465],[22,503,514],[446,471],[449,503],[443,464],[444,455],[443,451],[446,445],[445,22],[458,450]]),
([w0,w1,w327,w2,w3,w67,w147,w164],[[440,441],[442,46,41],[442,505],[442,445,453],[442,446,302],[447,448,449],[447,450,451],[302],[452,443,302],[452,445,453],[454,505],[452,448,449],[469,450,451],[],[464,1,345],[446,302],[105,449],[451,29,10],[443,464],[455,302],[456,465],[443,451],[446,445],[457,345],[445,345],[446,448],[458,450],[449,105]]),
([w0,w1,w215,w188,w2,w67,w147,w164],[[440,441],[442,90],[109],[442,90],[442,90],[447,90],[447,90],[157],[],[452,443,444],[472,503],[452,503],[472,450,451],[],[464,443,444],[446,445],[457,503],[445,503],[456,505],[446,90,346],[109,90,514],[90,243,514],[444,455],[456,505],[443,451],[446,448],[458,450],[109,448]]),
([w0,w1,w215,w2,w67,w147,w164],[[440,441,503],[442,90,445,507],[442,90,444,505],[442,90,346,514],[109,448],[447,90,450,243],[157],[452,505,443,444],[454,446,346,343,514],[109,452,514],[469,450,451,243,268],[464,443,444,505,347],[446,445,346,343],[109,457,514],[445,450,243,268,514],[444,455,347,346],[109,443,514],[443,451,347,243],[109,448],[458,450,243],[109,448]]),
([w0,w1,w180,w2,w3,w67,w164],[[440,441,46],[16],[442,46,444,504],[22,445],[53,442,514],[25,450],[16],[452,46,444,348],[22,453],[53,446],[25,451],[22,448],[22,457],[22,448],[22,449],[22,453],[53,455],[25,451],[22,445],[22,445],[53,446]]),
([w0,w1,w328,w188,w2,w3,w67,w147],[[440,441],[447,90],[86],[442,90],[442,90],[442,90],[447,90],[472,450,451],[],[452,443,444],[452,445,453],[472,446,86],[452,503],[],[456,451],[445,450,86],[470,450],[90,448],[456,505],[90,349,514],[446,86],[90,448,514],[443,464],[444,455],[456,505],[446,445],[457,349],[446,448]]),
([w0,w1,w188,w227,w2,w3,w67,w164],[[440,441],[16],[447,448,46],[442,443,466],[442,445,453],[442,446,302],[447,450,451],[],[452,448,46],[452,443,466],[452,445,453],[472,446,53],[472,450,451],[22,448],[456,465],[22,505,514],[446,471],[449,505],[],[457,22],[446,448],[451,25],[443,464],[455,466],[443,451],[446,445],[445,22],[458,450]]),
([w0,w1,w329,w2,w3,w67,w147,w164],[[440,441],[442,90],[442,90],[442,90],[442,90],[447,90],[447,90],[302],[452,443,302],[452,445,453],[454,505],[452,448,46],[469,450,451],[456,302],[90,350,514],[446,302],[90,448,22],[90,10],[443,464],[455,302],[456,302],[443,451],[446,445],[457,350],[445,350],[446,448],[458,450],[90,448]]),
([w192,w165,w0,w1,w2,w3,w147,w164],[[10],[],[454,446,441,26],[455,443,444],[446,474],[446,448,10],[458,504],[],[472,505],[456,49,53],[53,176],[],[53,11],[441,504],[504,443,444],[445,453,351],[10],[10,451],[454,441,443,444],[454,445,453],[472,448,46],[454,450,451],[443,464],[456,448,53],[443,451],[457,351],[445,351],[53,451,10]]),
([w192,w165,w1,w2,w3,w147,w164],[[10],[440,454,441,504,507],[442,504,443,444],[351,445],[53,10],[10,447,514],[53,460],[53,475],[351,445],[],[53,460],[454,441,505,443,444],[351,453],[53,448],[10,450],[351,453],[53,448],[10,450],[351,457],[351,445],[53,451,10]]),
([w165,w0,w1,w193,w2,w3,w67,w164],[[],[452,46],[],[456,465],[89,445],[446,471],[449,90],[461,441],[],[447,46],[467,46],[447,46],[447,46],[16],[452,46],[452,46],[454,46],[469,46],[466,504],[457,89],[448,46],[46,448],[443,464],[444,455],[443,451],[446,445],[445,89],[458,450]]),
([w165,w0,w1,w2,w3,w67,w298],[[],[22,452,514],[22,465],[22,445,449],[22,449],[22,449],[440,468,46],[442,46,444,505],[22,445],[53,442,514],[25,448],[452,46,444,352],[22,453],[53,446],[25,451],[22,453],[53,455],[25,451],[22,445],[22,453],[53,446]]),
([w165,w0,w1,w2,w302,w3,w67,w164],[[],[452,46],[456,465],[],[89,445],[446,471],[449,90],[461,441],[447,46],[],[476,46],[447,46],[447,46],[452,46],[468,46],[452,46],[454,46],[469,46],[46,4],[443,464],[455,466],[443,451],[457,89],[448,46],[46,448],[446,445],[445,89],[458,450]]),
([w0,w1,w5,w2,w3,w67,w147,w164],[[440,441],[],[442,46],[442,46],[442,46],[447,46],[447,46],[],[452,46],[452,46],[454,46],[452,46],[469,46],[46,504,514],[46,89,514],[46,2],[46,22],[46,10],[443,464],[444,455],[456,465],[443,451],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w290,w2,w3,w67,w147,w275],[[461,468],[68],[447,46],[467,46],[447,46],[447,46],[],[],[469,46],[469,46],[454,46],[472,46],[46,469,514],[443,451],[453,451,353],[458,10],[449,10],[46,503,514],[443,464],[444,455],[456,465],[444,505],[446,445],[457,353],[445,353],[446,448],[450,46],[46,450]]),
([w0,w1,w330,w2,w3,w67,w147,w164],[[440,468],[442,46,29],[442,505],[442,445,453],[442,446,334],[447,448,449],[447,450,451],[334],[452,443,334],[452,445,453],[454,446,96],[452,448,449],[469,450,451],[],[464,1,354],[458,334],[465,96],[96,450],[443,464],[455,334],[456,465],[443,451],[446,445],[457,354],[445,354],[446,448],[458,450],[449,96]]),
([w274,w0,w291,w1,w2,w3,w67,w147],[[],[46,54,514],[46,54,514],[443,451],[453,451,54],[458,54],[449,54],[54],[440,441],[447,46],[467,46],[447,46],[447,46],[],[444,450,46],[445,450,46],[450,46],[46,10],[46,441],[46,441],[462,46],[46,441],[443,464],[444,455],[456,465],[446,445],[457,448,355],[446,448]]),
([w274,w0,w1,w292,w2,w3,w67,w147],[[],[469,505],[336],[451,88],[453,451,88],[458,336],[449,88],[461,441],[336],[442,444,46],[442,445,453],[442,446,336],[447,448,449],[452,450,46],[452,444,46],[452,445,453],[454,446,88],[452,448,449],[],[445,450,356],[455,450],[465,88],[464,356],[444,455],[465,88],[446,445],[457,356],[446,448]]),
([w0,w1,w331,w2,w3,w67,w147,w164],[[440,468],[442,46,29],[442,505],[442,445,453],[442,446,334],[447,448,449],[447,450,46],[334],[452,443,334],[452,445,453],[454,446,96],[452,448,449],[469,450,46],[96],[453,1,357],[458,334],[449,96],[96,450],[443,464],[455,334],[456,465],[443,334],[446,445],[457,357],[445,357],[446,448],[458,450],[449,96]]),
([w0,w332,w1,w2,w3,w67,w147,w164],[[447,46],[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[445,56],[46,3],[46,4],[46,29],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,171],[449,50]]),
([w0,w16,w291,w2,w3,w67,w147,w164],[[447,441],[461,46],[447,46],[467,46],[447,46],[447,46],[447,46],[29],[],[46,441],[462,46],[46,441],[462,46],[452,46],[452,445],[454,46],[452,46],[469,46],[443,464],[455,171],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,171],[449,50]]),
([w0,w16,w1,w292,w3,w67,w147,w164],[[442,46],[461,46],[129],[442,46],[442,46],[447,46],[447,46],[],[171],[46,444],[444,46],[46,444],[444,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,445],[455,129],[456,465],[129],[446,445],[457,448,358],[445,358],[446,448],[458,129],[449,166]]),
([w4,w0,w1,w2,w3,w67,w147,w164],[[],[],[46,0],[46,1],[46,3],[46,4],[46,29],[440,441],[459,46],[440,46],[460,46],[461,46],[461,46],[46,441],[46,441],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w0,w16,w1,w2,w3,w67,w147,w306],[[442,46],[440,46],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[46,198],[46,11],[46,31],[46,29],[65],[452,46],[454,46],[452,46],[469,46],[443,464],[455,210],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w280,w0,w1,w2,w3,w294,w147,w164],[[],[],[],[46,170],[],[46,10],[46,11],[440,46],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[49],[452,46],[469,46],[443,464],[455,443,359],[456,465],[443,451],[446,474],[457,56],[445,56],[446,471],[458,359],[449,50]]),
([w0,w1,w293,w2,w3,w294,w147,w164],[[440,46],[],[442,46],[442,46],[442,46],[447,46],[447,46],[87],[452,46],[452,46],[87],[452,46],[469,46],[46,87,514],[46,360,514],[87],[46,53],[46,10],[443,464],[455,443,361],[456,465],[443,451],[446,474],[457,360],[445,360],[446,471],[458,361],[449,450,451]]),
([w0,w16,w1,w333,w2,w67,w147,w164],[[442,46],[440,46],[169],[442,46],[442,46],[447,46],[447,46],[],[169],[],[46,244,514],[46,448,90],[46,450,505],[452,46],[107],[454,46],[452,46],[469,46],[443,464],[446,445],[457,506],[445,506],[455,244],[456,465],[443,451],[446,448],[458,450],[449,450,451]]),
([w0,w16,w1,w334,w2,w3,w67,w164],[[442,46],[440,46],[447,46],[442,46],[442,46],[442,46],[447,46],[],[46,448,90],[],[46,22],[46,53],[46,25],[452,46],[113],[452,46],[454,46],[469,46],[456,465],[457,448,362],[446,448],[449,450,451],[443,464],[455,246],[443,451],[446,445],[445,362],[458,450]]),
([w0,w16,w1,w335,w2,w3,w67,w147],[[442,46],[440,46],[447,46],[442,46],[442,46],[442,46],[447,46],[],[46,450,96],[],[46,445,89],[46,10],[46,10],[469,46],[115],[452,46],[454,46],[452,46],[443,451],[445,450,96],[458,450],[449,96],[443,464],[455,248],[456,465],[446,445],[457,448,363],[446,448]]),
([w0,w1,w293,w2,w3,w167,w147,w164],[[440,46],[],[442,46],[442,46],[361,46,514],[447,46],[447,46],[87],[46,87],[454,46],[],[472,46],[454,46],[46,87,514],[46,364,514],[87],[46,53],[46,10],[443,464],[455,361],[456,465],[443,451],[446,474],[457,364],[445,364],[446,471],[458,361],[449,450,451]]),
([w0,w1,w333,w293,w2,w67,w147,w164],[[440,441],[169],[],[442,46],[442,46],[447,46],[447,46],[452,46],[107],[452,46],[454,46],[452,46],[469,46],[],[443,464],[446,445],[457,89],[445,89],[107,46,514],[46,244],[46,90,514],[46,505,514],[455,244],[456,465],[443,451],[446,448],[458,450],[449,90]]),
([w0,w1,w333,w2,w67,w147,w164],[[440,441,46],[169],[107,442,514],[244,446],[447,46,448,90],[447,46,450,505],[452,46,445,89],[107,443],[244,454,514],[452,46,448,90],[469,46,450,505],[107,443],[244,446],[457,89,504,514],[445,89,506,514],[107,455,244],[107,443],[107,443],[244,446],[244,458],[449,90,450,505]]),
([w0,w1,w334,w293,w2,w3,w67,w164],[[440,441],[447,46],[],[442,46],[442,46],[442,46],[447,46],[452,46],[113],[452,46],[452,46],[454,46],[469,46],[],[456,465],[457,362],[446,448],[449,90],[113,46,514],[362,46,514],[46,246],[46,505,514],[443,464],[455,246],[443,451],[446,445],[445,362],[458,450]]),
([w0,w1,w334,w2,w3,w67,w164],[[440,441,46],[22,449],[113,466],[362,445],[246,446],[25,450],[22,448],[113,443],[362,453],[246,53],[25,451],[113,443],[362,457],[246,446],[22,449],[113,443],[113,466],[113,443],[362,445],[362,445],[246,458]]),
([w0,w1,w335,w293,w2,w3,w67,w147],[[440,441],[447,46],[],[442,46],[442,46],[442,46],[447,46],[469,46],[115],[452,46],[452,46],[454,46],[452,46],[],[443,451],[445,363],[458,450],[449,90],[115,46,514],[363,46,514],[46,248],[46,90,514],[443,464],[455,248],[456,465],[446,445],[457,363],[446,448]]),
([w336,w0,w16,w1,w2,w3,w147,w164],[[],[49],[49],[455,509],[446,474],[446,471],[458,509],[442,46],[460,46],[442,46],[442,46],[447,46],[447,46],[],[],[46,445,365],[46,10],[46,11],[49],[452,46],[452,46],[469,46],[443,464],[456,465],[443,451],[457,365],[445,365],[449,450,451]]),
([w0,w16,w1,w2,w3,w67,w147,w337],[[442,46],[440,46],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[46,22],[46,53],[46,31],[46,29],[182],[452,46],[454,46],[452,46],[469,46],[443,464],[455,311],[456,465],[443,451],[446,445],[457,56],[453,56],[446,471],[458,450],[449,50]]),
([w0,w1,w338,w2,w3,w67,w147,w164],[[461,441],[],[447,46],[46,447],[447,46],[447,46],[447,46],[468,46],[452,46],[452,46],[454,46],[452,46],[469,46],[179,466],[457,89],[46,2],[46,22],[46,10],[443,464],[455,466],[456,465],[443,451],[446,445],[457,89],[445,89],[446,471],[458,450],[449,90]]),
([w0,w296,w1,w2,w3,w67,w147,w297],[[447,46],[440,46],[442,46],[442,46],[442,46],[447,46],[442,46],[],[],[445,56],[450,46],[46,31],[],[452,46],[452,46],[454,46],[452,46],[96],[443,464],[444,455],[456,465],[96],[446,445],[457,56],[453,56],[446,448],[458,96],[449,50]]),
([w192,w0,w16,w1,w2,w3,w147,w164],[[],[49],[49],[455,509],[446,474],[446,471],[458,509],[46,460,514],[460,46],[475,46],[46,445,366],[46,448,505],[46,450,96],[],[],[366,453],[46,10],[46,11],[49],[454,46],[472,46],[454,46],[443,464],[456,465],[443,451],[457,366],[445,366],[449,450,451]]),
([w0,w16,w1,w2,w3,w67,w147,w298],[[442,46],[440,46],[442,46],[442,46],[442,46],[447,46],[447,46],[],[],[46,183],[46,53],[46,10],[46,29],[182],[452,46],[454,46],[452,46],[469,46],[443,464],[455,311],[456,465],[443,451],[446,445],[457,56],[453,56],[446,471],[458,450],[449,50]]),
([w339,w192,w0,w1,w2,w3,w147,w164],[[],[],[49],[],[445,176,367],[504,448,10],[504,11,450],[],[49],[49],[474,367],[471,504],[504,455,130,514],[441,460],[475,444,49],[367,445],[504,448,449],[450,451,460,88],[49,454,509],[454,445,453],[472,448,449],[454,450,451],[464,367],[466,465],[444,451],[457,367],[445,367],[449,450,451]]),
([w340,w192,w0,w1,w2,w3,w147,w164],[[],[],[472,7,46],[456,49,53],[474,176,53],[],[53,11],[],[454,446,441,507],[504,446,444],[446,474],[10],[458,504],[441,460],[475,443,444],[445,453,460,368],[53,465],[10,451],[454,441,443,444],[454,445,453],[472,448,465],[454,450,451],[443,464],[456,465],[443,451],[457,368],[445,368],[53,465]]),
([w192,w0,w1,w2,w3,w147,w341],[[],[454,458,508,441,514],[458,444,504,443,514],[458,474,369],[470,471,504],[],[441,460,504],[475,504,443,444],[369,445],[448,449,10,504,514],[11,450],[454,441,509,443,444],[369,453],[472,508,448,449],[11,451],[369,453],[456,465,504],[11,451],[369,457],[369,445],[11,450]]),
([w192,w0,w168,w1,w2,w3,w147,w164],[[],[46,508,514],[46,454],[455,443,444],[446,474],[446,471],[458,508],[460,46],[468,460],[475,46],[46,445,370],[46,53],[46,10],[],[466,46,49],[457,370],[],[46,11],[46,468],[454,46],[10],[454,46],[443,464],[456,465],[443,451],[457,370],[445,370],[449,53]]),
([w192,w0,w1,w227,w2,w3,w147,w164],[[],[49],[446,504],[455,443,466],[446,474],[446,471],[458,504],[441,460],[475,46,53],[475,443,466],[445,453,460,371],[53,449],[10,451],[463,505],[49,443],[454,445,453],[472,449,10],[454,450,451],[],[457,371],[],[451,10],[443,464],[49],[443,451],[457,371],[445,371],[449,53]]),
([w0,w1,w193,w2,w3,w167,w147,w164],[[461,46],[],[447,46],[467,46],[460,46],[447,46],[447,46],[86],[46,463],[454,46],[],[472,46],[454,46],[466,505],[457,34,372],[46,53,514],[46,53],[46,10],[443,464],[455,53],[456,465],[443,451],[446,474],[457,372],[445,372],[446,471],[458,53],[449,53]]),
([w0,w1,w2,w302,w3,w167,w147,w164],[[461,46],[447,46],[],[476,46],[475,46],[447,46],[447,46],[46,462],[463,46],[454,46],[],[472,46],[454,46],[191],[443,464],[455,53],[456,465],[443,451],[457,34,373],[46,53,514],[190],[46,10],[446,474],[457,373],[445,373],[446,471],[458,53],[449,53]]),
([w0,w1,w2,w303,w3,w167,w147,w164],[[440,503],[442,443,444],[440,503],[442,445,453],[460,505],[447,448,449],[447,450,451],[194,443],[],[445,453,462,374],[],[463,448,449],[462,450,451],[195],[443,464],[455,53],[456,465],[443,451],[464,374],[194],[194],[451,195],[446,474],[457,374],[445,374],[446,471],[458,53],[449,53]]),
([w0,w1,w193,w2,w3,w273,w147,w164],[[461,468],[],[447,46],[467,46],[447,46],[447,46],[447,46],[86],[452,46],[452,46],[454,46],[452,46],[469,46],[466,505],[457,22],[46,37],[46,22],[46,10],[443,464],[455,466],[456,465],[443,451],[446,457],[457,22],[445,22],[446,471],[458,450],[449,22]]),
([w0,w1,w193,w2,w3,w67,w147,w298],[[461,468],[],[447,46],[467,46],[447,46],[447,46],[447,46],[102],[452,46],[452,46],[454,46],[452,46],[469,46],[466,505],[457,22],[46,311],[46,22],[46,10],[443,464],[444,455],[456,465],[443,451],[446,445],[457,22],[453,22],[446,471],[458,450],[449,22]]),
([w0,w1,w342,w2,w3,w67,w147,w164],[[461,441],[179],[442,466,179],[442,445,453],[442,446,307],[447,504],[447,450,451],[452,46,504],[452,466,46],[452,445,453],[454,505],[452,449,105],[469,450,451],[],[457,1,375],[455,307],[465,105],[451,29,10],[464,375],[455,466],[466,465],[451,466,242],[446,445],[457,375],[445,375],[446,471],[458,450],[449,105]]),
([w0,w1,w343,w193,w2,w3,w147,w164],[[461,441],[447,46],[],[447,46],[467,46],[447,46],[447,46],[454,46],[468,46],[452,46],[452,46],[452,46],[469,46],[],[444,455],[446,445],[446,471],[458,180],[466,307],[457,89],[46,90,514],[46,450,86],[443,464],[456,465],[443,451],[457,89],[445,89],[449,90]]),
([w344,w0,w168,w1,w2,w3,w147,w164],[[],[46,37,508],[454,46],[455,443,444],[446,474],[446,471],[458,450,149],[447,46],[468,460],[442,46],[442,46],[447,46],[447,46],[],[466,46,376],[457,216],[],[46,11],[452,46],[452,46],[10],[469,46],[443,464],[456,465],[443,451],[457,216],[445,216],[449,216]]),
([w0,w1,w299,w2,w3,w67,w147,w277],[[461,468],[],[447,46],[467,46],[447,46],[447,46],[461,46],[68],[469,46],[469,46],[454,46],[472,46],[],[444,505],[445,450,377],[450,46],[46,450],[46,68,514],[443,464],[444,455],[456,465],[443,451],[446,445],[457,377],[453,377],[446,448],[458,10],[449,10]]),
([w0,w1,w345,w2,w3,w67,w147,w164],[[461,441],[184],[442,444,184],[442,445,453],[442,446,312],[447,448,449],[447,451,88],[452,46,504],[452,444,46],[452,445,453],[454,446,88],[452,448,449],[469,505],[],[445,1,378],[455,312],[465,88],[451,88],[464,378],[444,455],[465,88],[444,451],[446,445],[457,378],[445,378],[446,448],[458,312],[449,88]]),
([w0,w1,w346,w299,w2,w3,w147,w164],[[461,441],[10],[],[447,46],[467,46],[447,46],[447,46],[454,46],[441,46],[452,46],[452,46],[452,46],[469,46],[],[444,455],[446,445],[446,471],[458,312],[444,312],[445,89],[46,448,90],[46,10],[443,464],[456,465],[443,451],[457,89],[445,89],[449,90]]),
([w300,w0,w276,w1,w2,w3,w67,w147],[[],[46,503,514],[54],[443,451],[453,451,379],[458,54],[449,54],[461,46],[440,441],[459,46],[440,46],[46,54,514],[461,46],[],[444,450,46],[445,379],[450,46],[46,31],[469,46],[469,46],[454,46],[472,46],[443,464],[444,455],[456,465],[446,445],[457,379],[446,448]]),
([w300,w0,w1,w278,w2,w3,w67,w147],[[],[54],[29,450],[443,451],[453,451,380],[458,315],[449,54],[440,441],[461,450,46],[459,443,444],[440,445,453],[315,446],[461,448,449],[469,450,46],[469,443,444],[469,445,453],[454,446,54],[472,448,449],[],[445,380],[458,450],[465,54],[443,464],[444,455],[456,465],[446,445],[457,380],[446,448]]),
([w0,w347,w1,w2,w3,w67,w147,w164],[[461,46],[440,468],[447,46],[440,46],[447,46],[447,46],[447,46],[],[46,0],[457,56],[46,3],[46,4],[46,29],[46,468],[46,468],[463,46],[463,46],[46,468],[443,464],[455,466],[456,465],[443,451],[446,445],[457,56],[445,56],[446,471],[458,450],[449,50]]),
([w348,w0,w1,w2,w3,w67,w147,w164],[[],[441,46,22],[41,443],[464,1,381],[446,2,3],[41,448],[451,29,10],[440,441],[459,443,444],[440,445,453],[460,446,382],[461,448,449],[461,450,451],[452,443,444],[452,445,453],[462,503],[452,448,449],[462,450,451],[443,464],[444,455],[456,465],[443,451],[446,445],[457,381],[445,381],[446,448],[458,450],[449,41]]),
([w0,w349,w1,w2,w3,w67,w147,w164],[[54],[440,441],[447,46],[440,46],[447,46],[447,46],[447,46],[],[46,0],[445,56],[46,3],[46,4],[46,29],[46,441],[46,441],[462,46],[46,441],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,54],[449,50]]),
([w350,w0,w1,w2,w3,w67,w147,w164],[[],[54],[315,443],[464,1,383],[458,315],[465,54],[29,450],[440,441],[459,443,444],[440,445,453],[460,446,315],[461,448,449],[461,450,451],[469,443,444],[469,445,453],[462,446,54],[463,448,449],[469,450,451],[443,464],[444,455],[456,465],[443,451],[446,445],[457,383],[445,383],[446,448],[458,450],[449,54]])]
noncomputable def b20_D7 : List StD := [
([w0,w1,w281,w3,w172,w173,w164],[[440,441],[459,46],[440,46],[208],[461,46],[447,46],[46,441],[46,441],[208],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[208],[458,450],[449,50]]),
([w0,w1,w281,w3,w172,w147,w175],[[440,441],[459,46],[440,46],[210],[447,46],[461,46],[46,441],[46,441],[210],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[210],[449,50]]),
([w0,w1,w281,w3,w67,w173,w175],[[440,441],[459,46],[440,46],[447,46],[461,46],[461,46],[217,443],[46,441],[462,46],[463,46],[462,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w0,w1,w281,w3,w167,w173,w164],[[440,46],[459,46],[440,46],[460,46],[461,46],[447,46],[46,462],[46,462],[],[463,46],[462,46],[443,464],[455,204],[456,465],[443,451],[446,474],[457,56],[445,56],[446,471],[458,204],[449,50]]),
([w0,w1,w281,w3,w167,w147,w175],[[440,46],[459,46],[440,46],[460,46],[447,46],[461,46],[46,462],[46,462],[],[463,46],[462,46],[443,464],[455,203],[456,465],[443,451],[446,474],[457,56],[445,56],[446,471],[458,203],[449,50]]),
([w0,w1,w2,w3,w172,w173,w175],[[440,441],[447,46],[467,46],[460,46],[461,46],[54],[46,441],[46,441],[462,46],[463,46],[54],[443,464],[444,455],[456,465],[443,451],[446,445],[457,56],[445,56],[446,448],[458,450],[449,50]]),
([w4,w0,w289,w2,w3,w173,w164],[[],[],[46,208],[46,384],[],[472,46],[441,460],[475,46],[440,46],[461,46],[461,46],[455,503],[446,474],[446,471],[458,450,451],[443,464],[456,465],[443,451],[457,384],[445,384],[449,236]]),
([w4,w0,w289,w2,w3,w147,w175],[[],[],[46,210],[454,46],[472,46],[],[441,460],[475,46],[440,46],[461,46],[461,46],[455,503],[446,474],[446,471],[458,450,451],[443,464],[456,465],[443,451],[457,448,385],[445,385],[449,450,451]]),
([w0,w1,w177,w3,w67,w147,w175],[[440,441],[447,46],[467,46],[447,46],[447,46],[461,46],[469,46],[469,46],[454,46],[472,46],[46,469],[443,464],[444,455],[456,465],[443,451],[446,445],[457,448,386],[445,386],[446,448],[458,450],[449,267]]),
([w0,w1,w178,w2,w67,w147,w175],[[224],[224],[447,46],[447,46],[447,46],[461,46],[224],[469,46],[454,46],[472,46],[46,469],[443,464],[446,445],[457,503],[445,503],[444,455],[456,465],[443,451],[446,448],[458,450],[449,268]]),
([w0,w1,w351,w2,w3,w67,w147],[[440,441],[54],[447,46],[467,46],[447,46],[447,46],[54],[469,46],[469,46],[454,46],[472,46],[443,451],[445,450,387],[458,450],[449,54],[443,464],[444,455],[456,465],[446,445],[457,387],[446,448]]),
([w0,w1,w289,w2,w3,w147,w175],[[440,46],[68],[447,46],[467,46],[447,46],[461,46],[],[46,210],[454,46],[472,46],[46,454],[455,503],[446,474],[446,471],[458,450,451],[443,464],[456,465],[443,451],[457,385],[445,385],[449,321]]),
([w4,w0,w177,w3,w167,w147,w164],[[],[46,87],[454,46],[],[472,46],[454,46],[46,473],[440,46],[441,460],[461,46],[461,46],[443,464],[455,228],[456,465],[443,451],[446,474],[457,448,388],[445,388],[446,471],[458,228],[449,450,451]]),
([w4,w0,w178,w2,w167,w147,w164],[[],[226],[46,244],[],[472,46],[454,46],[226],[46,473],[441,460],[461,46],[461,46],[443,464],[446,474],[457,503],[445,503],[455,231],[456,465],[443,451],[446,471],[458,231],[449,450,451]]),
([w4,w0,w321,w289,w3,w147,w164],[[],[49],[],[454,445,389],[472,503],[454,503],[49,440,443],[460,455,49],[440,445,453],[461,448,449],[461,450,451],[],[443,445,453],[456,448,449],[443,450,451],[474,389],[471,503],[503,455,450],[457,389],[445,389],[449,450,451]]),
([w0,w1,w177,w289,w3,w147,w164],[[440,46],[87],[104],[442,46],[447,46],[447,46],[87],[],[454,46],[472,46],[454,46],[104],[443,464],[456,465],[443,451],[446,474],[446,471],[458,450,451],[457,448,390],[445,390],[449,450,451]]),
([w0,w1,w178,w289,w2,w147,w164],[[440,46],[249],[108],[442,46],[447,46],[447,46],[249],[],[46,244],[472,46],[454,46],[249],[443,464],[457,503],[445,503],[455,503],[446,471],[458,450,451],[456,465],[443,451],[449,450,451]]),
([w0,w1,w289,w180,w2,w3,w164],[[440,46],[114],[447,46],[442,46],[442,46],[447,46],[],[472,46],[46,246],[454,46],[454,46],[114],[455,503],[446,474],[458,450,451],[456,465],[457,448,391],[449,450,451],[443,464],[443,451],[445,391]]),
([w0,w1,w289,w182,w2,w3,w147],[[440,46],[86],[447,46],[442,46],[442,46],[447,46],[],[454,46],[46,248],[454,46],[472,46],[458,450,451],[455,503],[446,474],[446,471],[443,451],[445,450,86],[449,86],[443,464],[456,465],[457,448,392]]),
([w68,w0,w1,w177,w178,w147,w164],[[],[454,46],[455,244],[250],[446,471],[458,244],[441,460],[244],[250],[447,46],[447,46],[244],[250],[452,46],[469,46],[250],[456,465],[443,451],[457,89],[445,89],[449,90]]),
([w68,w0,w1,w177,w180,w3,w164],[[],[454,46],[455,246],[446,471],[446,474],[458,246],[441,460],[246],[447,46],[442,46],[447,46],[246],[452,46],[452,46],[469,46],[246],[443,464],[443,451],[457,89],[449,90],[445,89]]),
([w68,w0,w1,w177,w182,w3,w147],[[],[454,46],[455,248],[458,248],[446,474],[446,471],[441,460],[248],[447,46],[442,46],[447,46],[248],[469,46],[452,46],[452,46],[248],[443,464],[456,465],[445,89],[449,90],[457,89]]),
([w68,w0,w1,w178,w180,w2,w164],[[],[454,46],[251],[446,471],[455,283],[458,283],[441,460],[251],[447,46],[442,46],[447,46],[251],[452,46],[452,46],[469,46],[251],[443,464],[445,89],[456,465],[449,90],[443,451]]),
([w68,w0,w1,w178,w182,w2,w147],[[],[454,46],[252],[458,286],[455,286],[446,471],[441,460],[252],[447,46],[442,46],[447,46],[252],[469,46],[452,46],[452,46],[252],[443,464],[457,89],[443,451],[449,90],[456,465]]),
([w68,w0,w1,w209,w178,w2,w164],[[],[454,503],[446,471],[251],[455,281],[458,281],[441,460],[467,89],[251],[442,89],[447,89],[452,448,449],[251],[452,443,444],[469,450,451],[],[466,465],[449,450,451],[443,457,393],[89,506,514],[443,451]]),
([w68,w0,w1,w211,w178,w2,w147],[[],[454,503],[458,282],[252],[455,282],[446,471],[441,460],[467,89],[252],[442,89],[447,89],[469,450,451],[252],[452,443,444],[452,448,449],[],[443,451],[449,450,451],[443,445,453],[89,504,514],[456,465]]),
([w68,w0,w1,w180,w182,w2,w3],[[],[454,46],[446,471],[458,293],[455,293],[446,474],[441,460],[447,46],[447,46],[442,46],[442,46],[452,46],[469,46],[452,46],[452,46],[449,90],[456,465],[457,89],[443,451],[445,89],[443,464]]),
([w192,w0,w1,w177,w3,w147,w164],[[],[46,454],[455,443,444],[446,474],[446,471],[458,504],[441,460],[46,460],[46,445,394],[46,448,504],[46,450,242],[46,441],[454,46],[472,46],[454,46],[443,464],[456,465],[443,451],[457,394],[445,394],[449,450,451]]),
([w192,w0,w1,w178,w2,w147,w164],[[],[46,454],[258],[455,443,444],[446,471],[458,504],[441,460],[258],[46,460],[46,448,504],[46,450,243],[258],[46,441],[472,46],[454,46],[443,464],[457,504],[445,504],[456,465],[443,451],[449,450,451]]),
([w192,w0,w1,w180,w2,w3,w164],[[],[46,454],[446,471],[455,443,444],[446,474],[458,504],[441,460],[46,53],[46,460],[46,445,395],[46,450,86],[472,46],[46,441],[454,46],[454,46],[456,465],[457,395],[449,53],[443,464],[443,451],[445,395]]),
([w0,w1,w177,w178,w167,w147,w164],[[440,46],[442,46],[259],[460,46],[447,46],[447,46],[46,444,504],[259],[],[472,46],[454,46],[259],[455,271],[456,465],[443,451],[446,474],[457,503],[445,503],[446,471],[458,271],[449,450,451]]),
([w0,w1,w177,w180,w3,w167,w164],[[440,46],[442,46],[447,46],[442,46],[460,46],[447,46],[46,444,504],[472,46],[454,46],[],[454,46],[456,465],[443,464],[455,273],[443,451],[457,448,396],[446,471],[449,450,451],[446,474],[445,396],[458,273]]),
([w0,w1,w177,w182,w3,w167,w147],[[440,46],[442,46],[447,46],[442,46],[460,46],[447,46],[46,444,504],[454,46],[454,46],[],[472,46],[443,451],[443,464],[455,242],[456,465],[445,450,242],[458,242],[449,242],[446,474],[457,448,397],[446,471]]),
([w0,w177,w217,w3,w167,w147,w164],[[87],[87],[442,445,453],[441,460],[447,448,449],[447,450,451],[],[464,444,398],[87],[466,465],[444,451],[454,464],[87],[472,465],[454,451],[452,474],[457,398],[445,398],[452,471],[469,450,451],[449,450,451]]),
([w0,w1,w178,w180,w2,w167,w164],[[440,46],[260],[447,46],[442,46],[460,46],[447,46],[260],[472,46],[46,444,399],[],[454,46],[260],[443,464],[446,474],[445,503],[456,465],[446,471],[449,450,451],[455,285],[443,451],[458,285]]),
([w0,w1,w178,w182,w2,w167,w147],[[440,46],[262],[447,46],[442,46],[460,46],[447,46],[262],[454,46],[46,444,400],[],[472,46],[262],[443,464],[446,474],[457,503],[443,451],[458,243],[449,243],[455,243],[456,465],[446,471]]),
([w0,w1,w209,w178,w2,w167,w164],[[440,503],[467,448,449],[260],[442,443,444],[460,504],[447,450,451],[503,454,448],[260],[454,444,443,393],[],[454,450,451],[],[466,465],[446,471],[449,450,451],[443,457,505],[446,288],[503,450,514],[455,288],[443,451],[458,288]]),
([w0,w1,w211,w178,w2,w167,w147],[[440,503],[467,450,451],[262],[442,443,444],[460,504],[447,448,449],[454,450,451],[262],[454,444,443,401],[],[472,448,449],[],[443,451],[458,243],[449,243],[443,445,453],[446,243],[243,503,514],[455,243],[456,465],[446,471]]),
([w0,w1,w180,w182,w2,w3,w167],[[440,46],[86],[447,46],[442,46],[442,46],[460,46],[86],[454,46],[46,444,402],[454,46],[],[449,450,451],[456,465],[457,448,403],[446,471],[443,451],[445,403],[458,86],[443,464],[455,86],[446,474]]),
([w0,w1,w177,w3,w67,w147,w298],[[440,468],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,449,404],[453,404],[446,471],[458,450],[449,267]]),
([w0,w1,w178,w2,w67,w147,w298],[[440,468],[263],[442,46],[442,46],[447,46],[447,46],[263],[452,46],[454,46],[452,46],[469,46],[443,464],[446,445],[457,503],[453,503],[444,455],[456,465],[443,451],[446,471],[458,450],[449,268]]),
([w0,w1,w177,w178,w284,w147,w164],[[440,441],[244],[272],[442,46],[447,46],[447,46],[244],[272],[454,46],[452,46],[469,46],[272],[444,455],[456,465],[443,451],[272],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w177,w178,w180,w67,w164],[[440,441],[442,46],[269],[447,46],[442,46],[447,46],[452,46],[269],[452,46],[454,46],[469,46],[269],[456,465],[444,455],[443,451],[269],[446,445],[445,89],[446,448],[449,90],[458,450]]),
([w0,w1,w177,w178,w182,w67,w147],[[440,441],[442,46],[270],[447,46],[442,46],[447,46],[452,46],[270],[469,46],[454,46],[452,46],[270],[443,451],[444,455],[456,465],[270],[446,445],[457,89],[458,450],[449,90],[446,448]]),
([w0,w1,w177,w209,w178,w67,w164],[[440,441],[442,89],[467,89],[269],[442,89],[447,89],[452,443,444],[452,448,449],[269],[454,503],[469,450,451],[466,465],[269],[444,455],[443,451],[],[446,448],[449,450,451],[446,457],[89,503,514],[458,450]]),
([w0,w1,w177,w211,w178,w67,w147],[[440,441],[442,89],[467,89],[270],[442,89],[447,89],[452,443,444],[469,450,451],[270],[454,503],[452,448,449],[443,451],[270],[444,455],[456,465],[],[458,450],[449,450,451],[446,445],[89,503,514],[446,448]]),
([w0,w1,w177,w284,w180,w3,w164],[[440,441],[246],[442,46],[447,46],[442,46],[447,46],[246],[454,46],[452,46],[452,46],[469,46],[444,455],[246],[443,464],[443,451],[446,448],[446,445],[458,450],[457,89],[449,90],[445,89]]),
([w0,w1,w177,w284,w182,w3,w147],[[440,441],[248],[442,46],[447,46],[442,46],[447,46],[248],[454,46],[469,46],[452,46],[452,46],[444,455],[248],[443,464],[456,465],[458,450],[446,445],[446,448],[445,89],[449,90],[457,89]]),
([w0,w1,w177,w180,w182,w3,w67],[[440,441],[442,46],[447,46],[447,46],[442,46],[442,46],[452,46],[452,46],[469,46],[452,46],[454,46],[456,465],[443,451],[443,464],[444,455],[449,90],[457,89],[446,448],[445,89],[458,450],[446,445]]),
([w0,w1,w177,w315,w67,w147,w164],[[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w177,w3,w67,w316,w164],[[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w177,w333,w67,w147,w164],[[440,441],[107],[442,46],[442,46],[447,46],[447,46],[107],[452,46],[454,46],[452,46],[469,46],[107],[455,244],[456,465],[443,451],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w177,w334,w3,w67,w164],[[440,441],[113],[447,46],[442,46],[442,46],[447,46],[113],[452,46],[452,46],[454,46],[469,46],[113],[443,464],[455,466],[443,451],[457,89],[446,448],[449,90],[446,445],[445,89],[458,450]]),
([w0,w1,w177,w335,w3,w67,w147],[[440,441],[115],[447,46],[442,46],[442,46],[447,46],[115],[469,46],[452,46],[454,46],[452,46],[115],[443,464],[444,455],[456,465],[445,89],[458,450],[449,90],[446,445],[457,89],[446,448]]),
([w0,w1,w209,w211,w5,w2,w67],[[440,441],[467,89],[467,89],[],[442,89],[442,89],[452,448,449],[469,450,451],[],[452,443,444],[454,503],[449,450,451],[],[466,465],[446,448],[],[443,451],[458,450],[89,504,514],[89,405,514],[444,455]]),
([w0,w1,w209,w178,w284,w2,w164],[[440,441],[467,89],[442,89],[442,89],[442,89],[447,89],[452,448,449],[452,457,406],[454,503],[452,443,444],[469,450,451],[],[446,448],[466,465],[449,450,451],[446,457],[443,393],[89,503,514],[444,455],[458,450],[443,451]]),
([w0,w1,w209,w178,w182,w2,w67],[[440,441],[467,89],[292],[447,89],[442,89],[442,89],[452,448,449],[292],[469,450,451],[452,443,444],[454,503],[],[449,450,451],[466,465],[446,448],[292],[443,504],[446,457],[443,451],[458,450],[444,455]]),
([w0,w1,w211,w178,w284,w2,w147],[[440,441],[467,89],[442,89],[442,89],[442,89],[447,89],[469,450,451],[452,445,453],[454,503],[452,443,444],[452,448,449],[],[458,450],[443,451],[449,450,451],[446,445],[443,401],[89,503,514],[444,455],[446,448],[456,465]]),
([w0,w1,w211,w178,w180,w2,w67],[[440,441],[467,89],[442,89],[447,89],[442,89],[442,89],[469,450,451],[452,445,453],[452,448,449],[452,443,444],[454,503],[],[449,450,451],[443,451],[458,450],[89,407],[443,445,453],[446,445],[456,465],[446,448],[444,455]]),
([w0,w1,w178,w284,w180,w2,w164],[[440,441],[290],[442,46],[447,46],[442,46],[447,46],[290],[454,46],[452,46],[452,46],[469,46],[290],[290],[443,464],[445,89],[446,448],[444,455],[458,450],[456,465],[449,90],[443,451]]),
([w0,w1,w178,w284,w182,w2,w147],[[440,441],[291],[442,46],[447,46],[442,46],[447,46],[291],[454,46],[469,46],[452,46],[452,46],[291],[291],[443,464],[457,89],[458,450],[444,455],[446,448],[443,451],[449,90],[456,465]]),
([w0,w1,w178,w180,w182,w2,w67],[[440,441],[292],[447,46],[447,46],[442,46],[442,46],[292],[452,46],[469,46],[452,46],[454,46],[292],[292],[443,464],[446,445],[449,90],[456,465],[446,448],[443,451],[458,450],[444,455]]),
([w0,w1,w178,w314,w67,w147,w164],[[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[446,445],[457,89],[445,89],[444,455],[456,465],[443,451],[446,448],[458,450],[449,90]]),
([w0,w1,w178,w2,w67,w316,w164],[[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[446,445],[457,89],[445,89],[444,455],[456,465],[443,451],[446,448],[458,450],[449,90]]),
([w0,w1,w312,w209,w2,w67,w164],[[440,441],[442,457,406],[467,448,449],[442,504],[442,446,393],[447,450,451],[452,457,406],[452,448,449],[452,443,393],[454,505],[469,450,451],[393],[],[446,457],[451,457,243],[465,443,393],[446,448],[449,450,451],[455,393],[443,451],[458,450]]),
([w0,w1,w209,w211,w2,w67,w147],[[440,441],[467,445,453],[467,450,451],[442,443,444],[442,504],[447,504],[452,445,453],[469,450,451],[452,443,444],[454,446,243],[452,503],[243,451],[466,445,453],[446,445],[],[443,451],[458,450],[457,243],[444,455],[456,504],[446,243]]),
([w0,w1,w209,w211,w178,w2,w67],[[440,441],[467,89],[467,89],[292],[442,89],[442,89],[452,448,449],[469,450,451],[292],[452,443,444],[454,503],[449,450,451],[],[466,465],[446,448],[],[443,451],[458,450],[443,504],[446,405,89],[444,455]]),
([w0,w1,w209,w211,w2,w67,w164],[[440,441],[467,448,449],[467,457,406],[442,443,444],[442,506],[447,89,243],[452,448,449],[469,457,406],[452,443,444],[454,446,243],[469,503],[449,457,109],[466,465],[446,448],[445,503],[443,457,243],[458,457],[],[444,455],[443,243,408],[458,243]]),
([w0,w1,w209,w211,w2,w67],[[440,441,503],[467,89,448,504],[467,89,450,243],[442,89,444,504],[442,89,405,514],[452,503,448,449],[469,503,450,451],[452,506,443,444],[454,446,405,243,514],[449,503,450,451],[466,465,504],[446,448,405,243],[443,451,408,243],[458,450,243],[444,455,408,405]]),
([w0,w1,w178,w2,w67,w352,w164],[[440,441],[442,89],[442,89],[442,89],[447,89],[447,89],[452,445,453],[452,443,444],[454,446,230],[452,448,449],[469,450,451],[443,464],[446,445],[457,89],[445,89],[444,455],[456,465],[443,451],[446,448],[458,450],[449,268]]),
([w0,w1,w284,w180,w182,w2,w3],[[440,441],[442,46],[447,46],[447,46],[442,46],[442,46],[454,46],[452,46],[469,46],[452,46],[452,46],[446,448],[458,450],[444,455],[446,445],[449,90],[456,465],[457,89],[443,451],[445,89],[443,464]]),
([w0,w1,w215,w180,w2,w67,w164],[[440,441],[442,90],[109],[442,90],[442,90],[447,90],[22],[109],[452,443,444],[454,446,343],[469,450,451],[109],[464,443,444],[446,445],[445,503],[456,448,22],[446,448],[90,448],[444,455],[443,451],[458,450]]),
([w0,w1,w180,w328,w2,w3,w67],[[440,441],[86],[447,90],[442,90],[442,90],[442,90],[86],[25],[452,443,444],[452,445,453],[454,446,86],[90,448],[456,448,449],[457,448,25],[446,448],[456,451],[445,450,86],[470,450],[443,464],[444,455],[446,445]]),
([w0,w1,w182,w314,w3,w67,w147],[[440,441],[68],[442,46],[442,46],[442,46],[447,46],[68],[452,46],[452,46],[454,46],[452,46],[443,451],[445,89],[458,450],[449,90],[443,464],[444,455],[456,465],[446,445],[457,89],[446,448]]),
([w0,w1,w182,w2,w315,w67,w147],[[440,441],[68],[442,46],[442,46],[442,46],[447,46],[68],[452,46],[452,46],[454,46],[452,46],[443,451],[445,89],[458,450],[449,90],[443,464],[444,455],[456,465],[446,445],[457,89],[446,448]]),
([w0,w1,w182,w2,w3,w67,w316],[[440,441],[68],[442,46],[442,46],[442,46],[86],[68],[452,46],[452,46],[454,46],[86],[443,451],[445,89],[458,450],[449,90],[443,464],[444,455],[456,465],[446,445],[457,89],[446,448]]),
([w0,w16,w217,w3,w167,w147,w164],[[442,46],[87],[442,46],[460,46],[447,46],[447,46],[],[46,444],[],[466,46],[444,46],[454,464],[87],[472,465],[454,451],[452,474],[457,448,409],[445,409],[452,471],[469,450,451],[449,450,451]]),
([w0,w1,w177,w3,w167,w147,w164],[[440,46],[87],[442,46],[460,46],[447,46],[447,46],[87],[454,46],[],[472,46],[454,46],[443,464],[87],[456,465],[443,451],[446,474],[457,448,410],[445,410],[446,471],[458,450,451],[449,450,451]]),
([w8,w0,w1,w333,w67,w147,w164],[[],[452,46],[443,464],[455,244],[456,465],[443,451],[441,46],[442,46],[442,46],[447,46],[447,46],[452,46],[454,46],[452,46],[469,46],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w177,w3,w294,w147,w164],[[440,46],[87],[442,46],[442,46],[447,46],[447,46],[87],[452,46],[87],[452,46],[469,46],[443,464],[87],[456,465],[443,451],[446,474],[457,448,411],[445,411],[446,471],[458,450,451],[449,450,451]]),
([w0,w1,w289,w2,w3,w147,w341],[[461,454,67],[68],[447,443,444],[467,445,453],[447,448,449],[66,450],[],[210,443],[454,445,453],[472,448,449],[66,451],[210,508,514],[458,474],[470,471],[66,451],[443,464],[456,465],[444,451],[457,448,412],[445,412],[66,450]]),
([w192,w0,w1,w321,w3,w147,w164],[[],[49],[49],[474,455,413],[471,455,507],[508,455,514],[460,454,49],[509,443,444],[413,445],[448,449,460,507],[450,451,460,242],[49],[454,445,453],[472,448,449],[454,450,451],[443,445,453],[456,448,449],[443,450,451],[457,413],[445,413],[449,450,451]]),
([w0,w291,w289,w2,w3,w147,w164],[[461,46],[68],[447,46],[467,46],[447,46],[447,46],[],[444,454,18],[454,445],[472,46],[454,46],[455,503],[446,474],[446,471],[458,451,66],[443,464],[456,465],[443,451],[457,448,414],[445,414],[449,321]]),
([w0,w1,w289,w2,w3,w147,w298],[[440,46],[68],[442,46],[442,46],[447,46],[447,46],[],[46,311],[454,46],[472,46],[454,46],[455,503],[446,474],[446,471],[458,450,451],[443,464],[456,465],[443,451],[457,449,415],[453,415],[449,321]]),
([w0,w1,w321,w322,w3,w147,w164],[[440,503],[442,446,444],[447,455,507],[442,445,453],[447,465,507],[447,450,451],[139],[326],[452,445,453],[452,465,326],[469,450,451],[326],[446,445,453],[446,465,326],[458,450,451],[457,455,416],[],[503,455,514],[457,416],[445,416],[326,450,503]]),
([w0,w1,w321,w3,w147,w164,w324],[[440,503],[442,458,444],[442,445,453],[447,448,449],[447,450,227],[227,104],[143],[469,445,453],[472,448,449],[469,503],[],[458,445,453],[470,448,449],[458,503],[],[457,448,417],[445,417],[417,227,514],[449,450,227],[227,418,514],[]]),
([w0,w1,w289,w2,w3,w147,w353],[[440,503],[68],[442,443,444],[442,445,453],[447,449,507],[447,450,451],[],[311,443],[454,445,453],[472,449,321],[454,450,451],[311,503,514],[446,474],[446,471],[458,450,451],[443,464],[456,465],[443,451],[457,449,419],[419,66,514],[66,450]]),
([w0,w1,w289,w354,w3,w147,w164],[[440,503],[68],[442,443,444],[442,445,453],[447,448,449],[447,450,451],[],[143],[454,445,453],[472,448,449],[454,450,451],[143],[458,474],[470,471],[458,450,451],[443,464],[456,465],[143],[457,448,420],[445,420],[449,321]]),
([w0,w1,w289,w2,w355,w147,w164],[[440,503],[68],[442,443,444],[442,445,453],[447,448,449],[447,450,66],[],[454,444,443,421],[329],[472,448,449],[454,503],[421,503,514],[329],[446,471],[458,503],[443,464],[456,465],[443,421],[457,503],[329],[449,321]]),
([w0,w1,w289,w2,w3,w356,w164],[[440,503],[68],[442,443,444],[442,445,453],[447,448,449],[447,450,66],[],[454,444,443,422],[454,445,453],[472,448,449],[454,503],[422,503,514],[446,474],[470,471],[458,503],[443,464],[456,465],[443,422],[457,448,423],[445,423],[449,321]]),
([w68,w0,w1,w215,w2,w147,w164],[[],[454,503],[446,474],[455,346],[446,346],[458,346],[441,460],[442,90],[442,90],[447,90],[447,90],[331],[452,443,444],[452,448,406],[469,450,451],[464,443,444],[457,448,511],[445,508],[456,448,424],[443,451],[90,448]]),
([w68,w0,w1,w180,w2,w3,w164],[[],[454,46],[446,471],[455,443,444],[446,474],[458,450,149],[441,460],[447,46],[442,46],[442,46],[447,46],[452,46],[452,46],[452,46],[469,46],[456,465],[457,89],[449,90],[443,464],[443,451],[445,89]]),
([w165,w0,w1,w325,w2,w3,w164],[[],[452,46],[446,471],[456,465],[216,445,449],[449,216],[461,468],[216],[442,46],[442,46],[447,46],[332],[452,46],[452,46],[469,46],[455,466],[446,457],[458,450,149],[443,464],[443,451],[445,216]]),
([w68,w165,w0,w1,w2,w3,w298],[[152],[],[454,46],[455,443,444],[446,474],[458,448,149],[],[452,46],[456,465],[216,445,449],[449,216],[468,46],[442,46],[442,46],[447,46],[452,46],[452,46],[469,46],[443,464],[443,451],[453,216]]),
([w0,w1,w325,w2,w3,w147,w298],[[461,468],[216],[442,46],[442,46],[447,46],[447,46],[311],[452,46],[452,46],[452,46],[469,46],[455,466],[446,457],[311],[311],[443,464],[456,465],[443,451],[457,216],[453,216],[449,216]]),
([w0,w1,w325,w2,w3,w147,w357],[[461,468],[149],[442,443,444],[442,445,453],[447,449,149],[447,450,451],[311],[452,443,444],[452,445,453],[452,449,321],[469,450,451],[466,311],[458,457],[311],[],[443,464],[456,465],[451,149],[457,449,149],[149,425,514],[149,449,450]]),
([w0,w1,w326,w2,w3,w147,w277],[[461,46],[10],[442,46],[442,46],[447,46],[461,46],[66],[469,46],[469,46],[472,46],[],[444,455],[446,445],[446,471],[458,451,66],[443,464],[456,465],[443,451],[457,448,426],[453,426],[449,10]]),
([w68,w300,w276,w1,w2,w3,w147],[[54],[461,66],[454,440],[455,66],[440,474],[446,471],[447,503],[54],[442,443],[442,453],[447,449],[],[444,450,46],[445,450,46],[46,152],[469,46],[469,46],[472,46],[443,464],[456,465],[457,448,427]]),
([w0,w1,w215,w2,w167,w147,w164],[[440,503],[442,445,453],[442,443,444],[460,505],[447,448,406],[447,450,451],[343],[454,444,443,424],[],[472,448,406],[454,450,451],[464,443,444],[446,474],[457,448,343],[445,450,243],[455,343],[456,448,343],[443,451],[446,343],[458,343],[343,451,243]]),
([w0,w1,w188,w2,w3,w67,w298],[[440,46],[102],[442,46],[442,46],[442,46],[447,46],[],[452,46],[452,46],[472,46],[472,46],[456,465],[22,503,514],[446,471],[449,503],[443,464],[444,455],[443,451],[446,445],[453,22],[458,448]]),
([w0,w168,w1,w215,w2,w67,w164],[[447,406],[440,406],[442,406],[442,406],[442,406],[447,406],[],[457,448,406],[466,448,406],[448,406],[406,268,514],[22],[452,406],[454,406],[469,406],[465,443,444],[446,445],[445,503],[444,455],[443,451],[458,450]]),
([w0,w1,w215,w328,w2,w67,w147],[[440,441],[442,90],[447,90],[442,90],[442,90],[447,90],[349],[472,450,451],[452,443,444],[454,446,243],[452,503],[349],[464,443,444],[446,445],[457,503],[456,451],[470,450],[90,448],[444,455],[456,505],[446,448]]),
([w0,w1,w209,w215,w2,w67,w164],[[440,441],[467,448,406],[442,457,406],[442,443,444],[442,511],[447,450,451],[452,448,406],[22],[452,443,444],[454,446,343],[469,450,451],[],[466,448,22],[446,448],[22,451,268],[443,444,457,505],[446,457],[503,450,514],[444,455],[443,451],[458,450]]),
([w0,w1,w222,w215,w2,w67,w147],[[440,441],[467,450,451],[442,445,453],[442,443,444],[442,508],[447,448,243],[243,450],[349],[452,443,444],[454,446,243],[452,503],[],[444,451],[450,243],[243,448,451],[443,445,444,453],[446,445],[243,503,514],[444,455],[456,448,510],[446,448]]),
([w0,w1,w215,w227,w2,w67,w164],[[440,441],[442,445,449],[447,448,406],[442,443,466],[442,446,424],[447,450,451],[22],[452,448,406],[452,443,466],[454,446,343],[469,450,451],[457,448,22],[465,443,466],[446,445],[445,510],[],[446,448],[451,448,268],[455,466],[443,451],[458,450]]),
([w0,w1,w358,w2,w67,w147,w164],[[440,441],[442,90],[442,90],[442,90],[447,90],[447,90],[452,445,453],[452,443,347],[454,505],[452,448,406],[469,450,451],[464,443,347],[446,445],[457,448,514],[445,450,512],[455,424],[456,347],[443,451],[446,448],[458,450],[90,448]]),
([w192,w165,w1,w2,w3,w147,w341],[[10],[461,454,441],[447,443,444],[467,474],[447,448,10],[],[472,460],[456,475],[445,453,460,428],[],[10],[454,441,443,444],[454,445,453],[472,448,428],[462,450,451],[443,464],[456,448,428],[444,451],[457,448,428],[445,450,429],[428,10]]),
([w0,w1,w177,w3,w67,w147,w164],[[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[444,455],[456,465],[443,451],[446,445],[457,89],[445,89],[446,448],[458,450],[449,90]]),
([w0,w1,w178,w2,w67,w147,w164],[[440,441],[442,46],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[454,46],[452,46],[469,46],[443,464],[446,445],[457,89],[445,89],[444,455],[456,465],[443,451],[446,448],[458,450],[449,90]]),
([w0,w291,w290,w2,w3,w67,w147],[[54],[68],[447,46],[467,46],[447,46],[447,46],[],[469,444],[469,445],[454,46],[472,46],[443,451],[453,441,430],[458,462],[449,54],[443,464],[444,455],[456,465],[446,445],[457,430],[446,448]]),
([w0,w1,w333,w2,w294,w147,w164],[[440,46],[360],[442,46],[442,46],[447,46],[447,46],[452,46],[452,46],[244],[452,46],[469,46],[443,464],[446,474],[457,506],[445,506],[455,443,431],[456,465],[443,451],[446,471],[458,431],[449,450,451]]),
([w192,w1,w293,w2,w3,w147,w164],[[440,454,441],[],[442,504],[442,474],[447,471],[447,504],[460,46],[46,441],[454,46],[472,46],[454,46],[475,46],[46,432,514],[46,53],[46,10],[443,464],[456,465],[443,451],[457,432],[445,432],[449,450,451]]),
([w0,w1,w333,w2,w167,w147,w164],[[440,46],[364],[442,46],[431,46,514],[447,46],[447,46],[454,46],[46,244],[],[472,46],[454,46],[443,464],[446,474],[457,506],[445,506],[455,431],[456,465],[443,451],[446,471],[458,431],[449,450,451]]),
([w0,w1,w333,w334,w2,w67,w164],[[440,441],[362],[447,46],[442,46],[442,46],[447,46],[452,46],[452,46],[452,46],[454,46],[469,46],[362],[443,464],[446,445],[445,89],[456,465],[446,448],[449,90],[455,399],[443,451],[458,450]]),
([w0,w1,w333,w335,w2,w67,w147],[[440,441],[363],[447,46],[442,46],[442,46],[447,46],[452,46],[469,46],[452,46],[454,46],[452,46],[363],[443,464],[446,445],[457,89],[443,451],[458,450],[449,90],[455,400],[456,465],[446,448]]),
([w0,w1,w359,w333,w2,w67,w164],[[440,441],[89,442],[362],[442,89],[442,89],[447,89],[452,448,449],[452,457,406],[452,443,393],[454,506],[469,450,451],[],[465,443,393],[446,448],[449,450,451],[443,393],[446,457],[89,506,514],[455,393],[443,451],[458,450]]),
([w0,w1,w360,w333,w2,w67,w147],[[440,441],[89,442],[363],[442,89],[442,89],[447,89],[469,450,451],[452,445,453],[452,443,289],[454,506],[452,448,449],[],[443,451],[458,450],[449,450,451],[443,289],[446,445],[89,504,514],[455,401],[456,465],[446,448]]),
([w0,w1,w334,w335,w2,w3,w67],[[440,441],[447,46],[447,46],[442,46],[442,46],[442,46],[452,46],[469,46],[452,46],[452,46],[454,46],[449,90],[456,465],[457,89],[446,448],[443,451],[445,89],[458,450],[443,464],[455,402],[446,445]]),
([w339,w0,w1,w2,w3,w147,w341],[[],[210],[],[458,445,433],[470,504],[],[441,473],[447,444,210],[467,445,453],[447,448,449],[130,450],[469,509],[469,445,453],[472,448,449],[462,455,450],[464,433],[466,465],[444,455],[457,433],[445,433],[130,450]]),
([w0,w1,w361,w2,w3,w147,w164],[[461,468],[53],[447,46],[467,46],[447,46],[447,46],[59],[46,468],[454,46],[472,46],[454,46],[455,466],[446,457],[446,471],[458,508],[443,464],[456,465],[443,451],[457,449,53],[445,450,86],[449,59]]),
([w0,w1,w2,w362,w3,w147,w164],[[461,468],[447,46],[53],[476,46],[447,46],[447,46],[46,462],[463,46],[454,46],[472,46],[454,46],[191],[443,464],[456,465],[443,451],[446,457],[446,471],[458,450,513],[457,449,53],[445,450,191],[449,53]]),
([w0,w1,w343,w180,w2,w3,w164],[[461,441],[216],[447,46],[442,46],[442,46],[447,46],[454,46],[452,46],[452,46],[452,46],[469,46],[446,471],[444,455],[446,445],[458,450,149],[456,465],[457,89],[449,90],[443,464],[443,451],[445,89]])]
noncomputable def b20_D6 : List StD := [
([w68,w0,w1,w209,w211,w2],[[],[454,503],[446,471],[458,405],[455,405],[441,460],[467,89],[467,89],[442,89],[452,448,449],[469,450,451],[452,443,444],[449,450,451],[466,465],[443,451]]),
([w0,w1,w209,w211,w2,w167],[[440,503],[467,448,449],[467,450,451],[442,443,444],[460,504],[503,454,448],[454,450,451],[454,444,443,434],[],[449,450,451],[466,465],[446,471],[443,451],[458,243],[455,243]]),
([w0,w1,w177,w209,w211,w67],[[440,441],[442,89],[467,89],[467,89],[442,89],[452,443,444],[452,448,449],[469,450,451],[454,503],[466,465],[443,451],[444,455],[449,450,451],[446,448],[458,450]]),
([w0,w1,w209,w211,w284,w2],[[440,441],[467,89],[467,89],[442,89],[442,89],[452,448,449],[469,450,451],[454,503],[452,443,444],[449,450,451],[446,448],[466,465],[458,450],[443,451],[444,455]]),
([w0,w1,w321,w3,w147,w341],[[461,469,210],[447,458,444],[467,445,453],[447,448,449],[227,450],[210],[469,445,453],[472,448,449],[227,455],[458,445,453],[470,448,449],[444,455,450],[457,448,435],[445,435],[227,450]]),
([w0,w1,w321,w3,w147,w353],[[440,503],[442,446,444],[442,445,453],[447,449,507],[447,455,450],[311],[452,445,453],[452,449,418],[469,455,450],[446,445,453],[446,449,418],[458,455,450],[457,449,436],[436,227,514],[227,450]]),
([w0,w1,w321,w355,w147,w164],[[440,503],[442,446,444],[442,445,455],[447,448,449],[447,450,227],[421],[417],[452,448,449],[469,503],[417],[446,448,449],[458,503],[457,503],[417],[449,418]]),
([w0,w1,w321,w3,w356,w164],[[440,503],[442,446,444],[442,445,453],[447,448,455],[447,450,227],[422],[452,445,453],[472,448,455],[469,503],[446,445,453],[470,448,455],[458,503],[457,448,437],[445,437],[449,418]]),
([w0,w1,w289,w2,w363,w147],[[440,503],[68],[442,443,444],[467,445,453],[447,449,507],[],[454,444,443,438],[454,445,453],[472,449,321],[503,446,439,514],[458,474],[446,471],[443,451],[456,465],[457,503]]),
([w0,w1,w325,w2,w364,w147],[[461,468],[149],[442,443,444],[467,445,453],[447,449,149],[439],[452,443,444],[469,445,453],[452,449,321],[466,439],[425],[439],[443,451],[456,465],[457,449,149]]),
([w0,w1,w215,w2,w67,w298],[[440,406],[442,406],[442,406],[442,406],[447,406],[22],[452,406],[454,406],[469,406],[465,443,444],[446,445],[449,503],[444,455],[443,451],[458,448]]),
([w0,w1,w209,w222,w2,w67],[[440,441],[467,448,449],[467,450,451],[442,443,444],[442,508],[452,448,449],[243,450],[452,443,444],[454,446,243],[243,451],[466,448,449],[446,448],[444,451],[450,243],[444,455]]),
([w0,w1,w359,w358,w2,w67,w164],[[440],[442,406],[442],[442],[442],[447],[452],[452],[452],[454],[469],[],[443,448],[446],[448,451],[443,457],[446],[512],[455],[443],[458]]),
([w192,w1,w333,w2,w147,w164],[[440,454,441],[432],[442,504],[447,471],[447,504],[454,460],[46,441],[472,46],[454,46],[443,464],[457,504],[445,504],[456,465],[443,451],[449,450,451]]),
([w0,w1,w359,w360,w2,w67],[[440,441],[89,442],[89,442],[442,89],[442,89],[452,448,449],[469,450,451],[452,443,408],[454,506],[449,450,451],[465,443,408],[446,448],[443,451],[458,450],[455,434]])]
noncomputable def b20_D5 : List StD := [
([w0,w1,w321,w363,w147],[[440,503],[442,446,444],[467,445,455],[447,449,507],[439],[469,445,455],[452,449,418],[458,445,455],[446,449,418],[457,503]])]
def b20_D4 : List StD := []
theorem b20_I4 : LevelN false b20_T 4 b20_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C5x0 : levelOK false b20_T b20_t 4 (b20_D4.map Prod.fst) ((b20_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I5 : LevelN false b20_T 5 b20_D5 := levelStep b20_B b20_W b20_I4 (chunks 16 b20_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C5x0
  ))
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
set_option maxHeartbeats 0 in
theorem b20_C7x6 : levelOK false b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x7 : levelOK false b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I7 : LevelN false b20_T 7 b20_D7 := levelStep b20_B b20_W b20_I6 (chunks 16 b20_D7 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C7x0
  · exact b20_C7x1
  · exact b20_C7x2
  · exact b20_C7x3
  · exact b20_C7x4
  · exact b20_C7x5
  · exact b20_C7x6
  · exact b20_C7x7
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
theorem b20_I8 : LevelN false b20_T 8 b20_D8 := levelStep b20_B b20_W b20_I7 (chunks 16 b20_D8 17 (by omega) (by decide +kernel) (by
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
theorem b20_I9 : LevelN false b20_T 9 b20_D9 := levelStep b20_B b20_W b20_I8 (chunks 16 b20_D9 8 (by omega) (by decide +kernel) (by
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
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C10x0 : levelOK false b20_T b20_t 9 (b20_D9.map Prod.fst) ((b20_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I10 : LevelN false b20_T 10 b20_D10 := levelStep b20_B b20_W b20_I9 (chunks 16 b20_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C10x0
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
def ffun (x : Fin 7 → Bool) : Bool := (28365953104152372916251448674805577591 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.not, [18]⟩]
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
    exact excludes b14_L k (lt_of_le_of_lt hk small) run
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

end PEqualNP.Outside.V_meta_95763__k13

theorem PEqualNP.Outside.V_meta_95763__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28365953104152372916251448674805577591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28365953104152372916251448674805577591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_95763__k13.wg, 19⟩, PEqualNP.Outside.V_meta_95763__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_95763__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_95763__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
