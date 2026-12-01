import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96844__k13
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
def cvr (u : Bool) (s v : Nat) : Nat :=
  bif u then Nat.xor v (Nat.shiftLeft v s) else Nat.xor v (Nat.land v (Nat.shiftLeft v s))
def covr (u : Bool) (s : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.lor (cvr u s v) (covr u s l)
def autoKill (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (q : Nat × Nat) : Bool :=
  !(Nat.beq (Nat.land q.2 (Nat.lor (covr u q.1 rest) (Nat.lor (cvr u q.1 z)
    (Nat.lor (bif ka then cvr u q.1 a else 0) (bif kb then cvr u q.1 b else 0))))) q.2)
def autoOK (T : Nat) (q : Nat × Nat) : Bool :=
  Nat.beq (Nat.land q.2 (Nat.xor T (Nat.land T (Nat.shiftLeft T q.1)))) q.2 && Nat.beq (Nat.mod q.2 (2^q.1)) 0
theorem cvr_bit (u : Bool) (s v x : Nat) (h : s ≤ x) : (cvr u s v).testBit x = !(same u (x,x-s) v) := by
  have e : (Nat.shiftLeft v s).testBit x = v.testBit (x-s) := by
    change (v <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [h]
  cases u
  · change (Nat.xor v (Nat.land v (Nat.shiftLeft v s))).testBit x = _
    rw [tb_xor,tb_land,e]
    simp only [same,cond_false]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
  · change (Nat.xor v (Nat.shiftLeft v s)).testBit x = _
    rw [tb_xor,e]
    simp only [same,cond_true]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
theorem covr_bit (u : Bool) (s x : Nat) (h : s ≤ x) (l : List Nat) (hc : (covr u s l).testBit x = false) :
    l.all (same u (x,x-s)) = true := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change (Nat.lor (cvr u s v) (covr u s l)).testBit x = false at hc
    rw [tb_lor,Bool.or_eq_false_iff,cvr_bit u s v x h] at hc
    simp only [List.all_cons,Bool.and_eq_true]
    exact ⟨by simpa using hc.1,ih hc.2⟩
theorem auto_sound {u T k rest a b o ka kb q} (lt : T < 2^128) (hT : autoOK T q = true)
    (h : autoKill u rest a b (nb o a b) ka kb q = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨s,m⟩ := q
  simp only [autoOK,Bool.and_eq_true] at hT
  have hm := Nat.eq_of_beq_eq_true hT.1
  have hz := Nat.eq_of_beq_eq_true hT.2
  simp only [autoKill,Bool.not_eq_true'] at h
  have ex : ∃ x, m.testBit x = true ∧ (Nat.lor (covr u s rest) (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0)))).testBit x = false := by
    by_contra hne
    push Not at hne
    have eq : Nat.land m (Nat.lor (covr u s rest) (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0)))) = m := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [tb_land]
      cases hx : m.testBit x
      · rfl
      · have := hne x hx
        rw [Bool.ne_false_iff] at this
        rw [this]
        rfl
    rw [eq,Nat.beq_refl] at h
    exact Bool.noConfusion h
  obtain ⟨x,hx,hc⟩ := ex
  have sx : s ≤ x := by
    by_contra! hlt
    have e : (m % 2^s).testBit x = true := by
      rw [Nat.testBit_mod_two_pow]
      simp [hlt,hx]
    have hz' : m % 2^s = 0 := hz
    rw [hz',Nat.zero_testBit] at e
    exact Bool.noConfusion e
  have hb : (Nat.land m (Nat.xor T (Nat.land T (Nat.shiftLeft T s)))).testBit x = true := by rw [hm]; exact hx
  rw [tb_land,tb_xor,tb_land,hx] at hb
  have es : (Nat.shiftLeft T s).testBit x = T.testBit (x-s) := by
    change (T <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [sx]
  rw [es] at hb
  have t1 : T.testBit x = true := by
    cases h1 : T.testBit x
    · rw [h1] at hb; simp at hb
    · rfl
  have t2 : T.testBit (x-s) = false := by
    cases h2 : T.testBit (x-s)
    · rfl
    · rw [t1,h2] at hb; simp at hb
  have x1 : x < 128 := by
    by_contra! hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) hge))
    rw [this] at t1
    exact Bool.noConfusion t1
  rw [tb_lor,tb_lor,tb_lor,Bool.or_eq_false_iff,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at hc
  obtain ⟨c1,c2,c3,c4⟩ := hc
  apply sep_sound (p:=(x,x-s))
  · simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true']
    exact ⟨⟨⟨x1,by omega⟩,t1⟩,t2⟩
  · rw [cvr_bit u s _ x sx] at c2
    have r := covr_bit u s x sx rest c1
    simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
    refine ⟨⟨⟨by simpa using c2,?_⟩,?_⟩,r⟩
    · cases ka
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c3
        exact Or.inr (by simpa using c3)
    · cases kb
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c4
        exact Or.inr (by simpa using c4)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (Nat × Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (Nat × Nat) := t.2.2.2
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 348 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 377 then (match t.seps[i-348]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 405 then (match t.kws[i-377]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else next.any (beqL (kidN rest a b z ka kb))
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  t.perms.any (autoKill u rest a b z kk.1 kk.2) ||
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
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (autoOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (autoOK T) = true := h.2.2.2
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
    rcases hk with (hk | hk) | hk
    rotate_left
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      exact auto_sound b.lt (List.all_eq_true.mp ht.p q hq) ha
    rotate_left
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
      cases h1 : Nat.blt i 348
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 377
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 405
          · rw [h3,cond_false] at hi
            obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
            rw [←kid_fin,beqL_ok e]
            exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-377]? with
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
          cases hg : t.seps[i-348]? with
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
def w17 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w18 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w19 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w20 : Nat := 0x30303030303030303030303030303030
def w21 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w22 : Nat := 0xffccffccffccffccffccffccffccffcc
def w23 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w24 : Nat := 0x33003300330033003300330033003300
def w25 : Nat := 0xf000f000f000f000f000f000f000f000
def w26 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w27 : Nat := 0xf000f000f000f000f000f000f000f0
def w28 : Nat := 0xf000f000f000f000f000f000f000f00
def w29 : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w30 : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w31 : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w32 : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w33 : Nat := 0xcececececececececececececececece
def w34 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w35 : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w36 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w37 : Nat := 0xeecceecceecceecceecceecceecceecc
def w38 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w39 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w40 : Nat := 0x50f050f050f050f050f050f050f050f0
def w41 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w42 : Nat := 0x33223322332233223322332233223322
def w43 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w44 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w45 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w46 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w47 : Nat := 0xbabababababababababababababababa
def w48 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w49 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w50 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w51 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w52 : Nat := 0x30f030f030f030f030f030f030f030f0
def w53 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w54 : Nat := 0x55445544554455445544554455445544
def w55 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w56 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w57 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w58 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w59 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w60 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w61 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w62 : Nat := 0x55505550555055505550555055505550
def w63 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w64 : Nat := 0x33303330333033303330333033303330
def w65 : Nat := 0x66666666666666666666666666666666
def w66 : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w67 : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w68 : Nat := 0xffffffff00000000ffffffff00000000
def w69 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w70 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w71 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w72 : Nat := 0xaaaaaaaa00000000aaaaaaaa
def w73 : Nat := 0xff000000ff000000ff000000ff000000
def w74 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w75 : Nat := 0xff000000ff000000ff000000ff00
def w76 : Nat := 0xff000000ff000000ff000000ff0000
def w77 : Nat := 0xff00ff0000000000ff00ff0000000000
def w78 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w79 : Nat := 0xff00ff0000000000ff00ff00
def w80 : Nat := 0xff00ff0000000000ff00ff00000000
def w81 : Nat := 0xffff000000000000ffff000000000000
def w82 : Nat := 0xffffffffffff0000ffffffffffff0000
def w83 : Nat := 0xffff000000000000ffff0000
def w84 : Nat := 0xffff000000000000ffff00000000
def w85 : Nat := 0xaa000000aa000000aa000000aa000000
def w86 : Nat := 0xaa00aa0000000000aa00aa0000000000
def w87 : Nat := 0xff550000ff550000ff550000ff550000
def w88 : Nat := 0xff55ff5500000000ff55ff5500000000
def w89 : Nat := 0xaaaa000000000000aaaa000000000000
def w90 : Nat := 0xff005500ff005500ff005500ff005500
def w91 : Nat := 0xffff555500000000ffff555500000000
def w92 : Nat := 0xff00ff0055005500ff00ff0055005500
def w93 : Nat := 0xffff000055550000ffff000055550000
def w94 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w95 : Nat := 0xff00000000000000ff00000000000000
def w96 : Nat := 0xffffff0000000000ffffff00000000
def w97 : Nat := 0xffffff0000000000ffffff0000000000
def w98 : Nat := 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w99 : Nat := 0xcccc00cccccc00cccccc00cccccc00cc
def w100 : Nat := 0xffff00ff00000000ffff00ff00000000
def w101 : Nat := 0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w102 : Nat := 0xf000f0f0f000f0f0f000f0f0f000f0f0
def w103 : Nat := 0xff00ffff00000000ff00ffff00000000
def w104 : Nat := 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w105 : Nat := 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa
def w106 : Nat := 0xff0000ffff000000ff0000ffff0000
def w107 : Nat := 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w108 : Nat := 0xcccccccccc00cc00cccccccccc00cc00
def w109 : Nat := 0xf0f0f0f0f000f000f0f0f0f0f000f000
def w110 : Nat := 0xffff0000ff000000ffff0000ff000000
def w111 : Nat := 0xffff0000ff000000ffff0000ff00
def w112 : Nat := 0xffff000000ff0000ffff000000ff0000
def w113 : Nat := 0xff000000ffff0000ff000000ffff0000
def w114 : Nat := 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w115 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w116 : Nat := 0xff00ff00ff000000ff00ff00ff00
def w117 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w118 : Nat := 0xcccccccccccc0000cccccccccccc0000
def w119 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w120 : Nat := 0xff00ff00ff000000ff00ff00ff000000
def w121 : Nat := 0xff00ff00ff000000ff00ff00ff0000
def w122 : Nat := 0xff00ff000000ff00ff00ff000000ff00
def w123 : Nat := 0xff000000ff00ff00ff000000ff00ff00
def w124 : Nat := 0x55ffffff0000000055ffffff00000000
def w125 : Nat := 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa
def w126 : Nat := 0xffff0000ffff0000ffff0000ffff00
def w127 : Nat := 0xaaaaaaaaaa000000aaaaaaaaaa
def w128 : Nat := 0xaaaaaa00aaaa0000aaaaaa00aaaa
def w129 : Nat := 0xaa00aaaaaa00aa00aa00aaaaaa00aa
def w130 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w131 : Nat := 0x33330000333300003333000033330000
def w132 : Nat := 0xcccccccc00000000cccccccc00000000
def w133 : Nat := 0x33333333000000003333333300000000
def w134 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def w135 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w136 : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000
def w137 : Nat := 0xffcc0000ffcc0000ffcc0000ffcc0000
def w138 : Nat := 0x3333ffff000000003333ffff00000000
def w139 : Nat := 0x33330000ffff000033330000ffff0000
def w140 : Nat := 0xf0f0ffff00000000f0f0ffff00000000
def w141 : Nat := 0xffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8
def w142 : Nat := 0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w143 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w144 : Nat := 0x55550000555500005555000055550000
def w145 : Nat := 0xffffccccffffccccffffccccffffcccc
def w146 : Nat := 0xcccc0000cccc0000cccc0000cccc
def w147 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w148 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w149 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w150 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w151 : Nat := 0x70707070707070707070707070707070
def w152 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w153 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w154 : Nat := 0xecececececececececececececececec
def w155 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w156 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w157 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def w158 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def w159 : Nat := 0x55ff000055ff000055ff000055ff0000
def w160 : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def w161 : Nat := 0x5500ff005500ff005500ff005500ff00
def w162 : Nat := 0xcccc8888cccc8888cccc8888cccc8888
def w163 : Nat := 0x33332222333322223333222233332222
def w164 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w165 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w166 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w167 : Nat := 0x54545454545454545454545454545454
def w168 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w169 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w170 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w171 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w172 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w173 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w174 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w175 : Nat := 0xf030f030f030f030f030f030f030f030
def w176 : Nat := 0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w177 : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w178 : Nat := 0xffff3300ffff3300ffff3300ffff3300
def w179 : Nat := 0xccff0000ccff0000ccff0000ccff0000
def w180 : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w181 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w182 : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w183 : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w184 : Nat := 0xffccff00ffccff00ffccff00ffccff00
def w185 : Nat := 0x3300ff003300ff003300ff003300ff00
def w186 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w187 : Nat := 0x55554444555544445555444455554444
def w188 : Nat := 0xfffff000fffff000fffff000fffff000
def w189 : Nat := 0xfff00000fff00000fff00000fff0000
def w190 : Nat := 0xaaaafafaaaaafafaaaaafafaaaaafafa
def w191 : Nat := 0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w192 : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def w193 : Nat := 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w194 : Nat := 0xafafaaaaafafaaaaafafaaaaafafaaaa
def w195 : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w196 : Nat := 0xff0fff00ff0fff00ff0fff00ff0fff00
def w197 : Nat := 0xf000ff00f000ff00f000ff00f000ff00
def w198 : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w199 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w200 : Nat := 0x55555500555555005555550055555500
def w201 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w202 : Nat := 0x33333300333333003333330033333300
def w203 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w204 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w205 : Nat := 0x55aa55aa55aa55aa55aa55aa55aa55aa
def w206 : Nat := 0x5555aaaa5555aaaa5555aaaa5555aaaa
def w207 : Nat := 0x33cc33cc33cc33cc33cc33cc33cc33cc
def w208 : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w209 : Nat := 0x5050f0f05050f0f05050f0f05050f0f0
def w210 : Nat := 0xffffffffffffffff0000000000000000
def w211 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w212 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w213 : Nat := 0xf0f0f0f000000000f0f0f0f0
def w214 : Nat := 0xf0f0f0f000000000f0f0f0f00000000
def w215 : Nat := 0xa0a00000a0a00000a0a00000a0a00000
def w216 : Nat := 0x5f5f00005f5f00005f5f00005f5f0000
def w217 : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def w218 : Nat := 0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w219 : Nat := 0xa0a0a0a000000000a0a0a0a0
def w220 : Nat := 0x5f5f5f5f000000005f5f5f5f00000000
def w221 : Nat := 0xf500f500f500f500f500f500f500f500
def w222 : Nat := 0xa0a00000a0a00000a0a00000a0a0000
def w223 : Nat := 0xf5f50000f5f50000f5f50000f5f50000
def w224 : Nat := 0xa0a0a0a000000000a0a0a0a00000000
def w225 : Nat := 0xffffffff0a0a0a0affffffff0a0a0a0a
def w226 : Nat := 0xa0a0a0a000000000a0a0a0a
def w227 : Nat := 0xf5f5f5f500000000f5f5f5f500000000
def w228 : Nat := 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w229 : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w230 : Nat := 0xaaaa000000000000aaaa0000
def w231 : Nat := 0x5555ffff000000005555ffff00000000
def w232 : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w233 : Nat := 0x50505050f0f0f0f050505050f0f0f0f0
def w234 : Nat := 0x55005500ff00ff0055005500ff00ff00
def w235 : Nat := 0x55550000ffff000055550000ffff0000
def w236 : Nat := 0xf0f0f0f0fafafafaf0f0f0f0fafafafa
def w237 : Nat := 0xf0f0f0f050505050f0f0f0f050505050
def w238 : Nat := 0xf0000000f0000000f0000000f0000000
def w239 : Nat := 0xf000f00000000000f000f00000000000
def w240 : Nat := 0xfffffffff000f000fffffffff000f000
def w241 : Nat := 0xf000f00000000000f000f000
def w242 : Nat := 0xfff0fff000000000fff0fff00000000
def w243 : Nat := 0xf0000000f0000000f0000000f000000
def w244 : Nat := 0xf0ff0000f0ff0000f0ff0000f0ff0000
def w245 : Nat := 0xf000f00000000000f000f0000000000
def w246 : Nat := 0xffffffff0f000f00ffffffff0f000f00
def w247 : Nat := 0xf000f00000000000f000f00
def w248 : Nat := 0xf0fff0ff00000000f0fff0ff00000000
def w249 : Nat := 0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w250 : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def w251 : Nat := 0xf0f0000000000000f0f0000000000000
def w252 : Nat := 0xfffffffff0f00000fffffffff0f00000
def w253 : Nat := 0xf0f0000000000000f0f00000
def w254 : Nat := 0xf0fffff000000000f0fffff00000000
def w255 : Nat := 0xfffffffffffffffff0f00000f0f00000
def w256 : Nat := 0xf0fffff0f0fffff0000000000000000
def w257 : Nat := 0xf0f0000000000000f0f000000000000
def w258 : Nat := 0xffffffff0f0f0000ffffffff0f0f0000
def w259 : Nat := 0xf0f0000000000000f0f0000
def w260 : Nat := 0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa
def w261 : Nat := 0xfcfcfcfcccccccccfcfcfcfccccccccc
def w262 : Nat := 0xf000f00ff00ff000f000f00ff00ff00
def w263 : Nat := 0xf0f0000ffff00000f0f0000ffff0000
def w264 : Nat := 0xfffffffffffffffff0f0f0f000000000
def w265 : Nat := 0xf0f0f0fffffffff0000000000000000
def w266 : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w267 : Nat := 0xff00ff00f000f000ff00ff00f000f000
def w268 : Nat := 0xff00ff00f000f000ff00ff00f000f0
def w269 : Nat := 0xffff0000f0f00000ffff0000f0f00000
def w270 : Nat := 0xffff0000f0f00000ffff0000f0f0
def w271 : Nat := 0xfffffffff0f0f0f00000000000000000
def w272 : Nat := 0xfffffffff0f0f0f0
def w273 : Nat := 0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a
def w274 : Nat := 0xff00ff000f000f00ff00ff000f000f00
def w275 : Nat := 0xffff00000f0f0000ffff00000f0f0000
def w276 : Nat := 0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
def w277 : Nat := 0xf000f000ff00ff00f000f000ff00ff00
def w278 : Nat := 0xf0f00000ffff0000f0f00000ffff0000
def w279 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w280 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def w281 : Nat := 0xffffffffff000000ffffffffff000000
def w282 : Nat := 0xff00000000000000ff000000
def w283 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w284 : Nat := 0xf000f0f0f0f0f000f000f0f0f0f0f0
def w285 : Nat := 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0
def w286 : Nat := 0xf0f0f0f000f000f0f0f0f0f000f000f0
def w287 : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w288 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f0
def w289 : Nat := 0xaaaaaaaa0000aaaaaaaaaaaa0000aaaa
def w290 : Nat := 0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0
def w291 : Nat := 0xf0f0f0f00000f0f0f0f0f0f00000f0f0
def w292 : Nat := 0xffffffffffffffff00000000ffff0000
def w293 : Nat := 0xffffffff0000ffff0000000000000000
def w294 : Nat := 0xececececccccccccececececcccccccc
def w295 : Nat := 0x5f005f00ff00ff005f005f00ff00ff00
def w296 : Nat := 0x5f5f0000ffff00005f5f0000ffff0000
def w297 : Nat := 0xffff0000a0a00000ffff0000a0a00000
def w298 : Nat := 0xffffa0a0a0a0a0a0ffffa0a0a0a0a0a0
def w299 : Nat := 0xf5000000f5000000f5000000f5000000
def w300 : Nat := 0xaff00000aff00000aff00000aff0000
def w301 : Nat := 0xfffffffff500f500fffffffff500f500
def w302 : Nat := 0xf500f50000000000f500f500
def w303 : Nat := 0xf500ff00f500ff00f500ff00f500ff00
def w304 : Nat := 0xf500f500ff00ff00f500f500ff00ff00
def w305 : Nat := 0xf5f50000ffff0000f5f50000ffff0000
def w306 : Nat := 0xff00ff00f500f500ff00ff00f500f500
def w307 : Nat := 0xffff0000f5f50000ffff0000f5f50000
def w308 : Nat := 0xa0a0000ffff00000a0a0000ffff0000
def w309 : Nat := 0xa0a0a0affff0a0a0a0a0a0affff0a0a
def w310 : Nat := 0x5500ff00ff00ff005500ff00ff00ff00
def w311 : Nat := 0xa0a0000aaaa00000a0a0000aaaa0000
def w312 : Nat := 0xaaaa0000a0a00000aaaa0000a0a00000
def w313 : Nat := 0xfafa0000f0f00000fafa0000f0f00000
def w314 : Nat := 0x50005000f000f00050005000f000f000
def w315 : Nat := 0x55000000ff00000055000000ff000000
def w316 : Nat := 0xfafaaaaaf0f00000fafaaaaaf0f00000
def w317 : Nat := 0xfcfcfcfcdcdcdcdcfcfcfcfcdcdcdcdc
def w318 : Nat := 0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa
def w319 : Nat := 0xfcccccccfcccccccfcccccccfccccccc
def w320 : Nat := 0xfffffffff0000000fffffffff0000000
def w321 : Nat := 0xfffffff000000000fffffff00000000
def w322 : Nat := 0xfcccfcccccccccccfcccfccccccccccc
def w323 : Nat := 0xffff0000f0000000ffff0000f0000000
def w324 : Nat := 0xfffff000f000f000fffff000f000f000
def w325 : Nat := 0xf0ff0000ffff0000f0ff0000ffff0000
def w326 : Nat := 0xffff0000f0ff0000ffff0000f0ff0000
def w327 : Nat := 0xf000000ffff00000f000000ffff0000
def w328 : Nat := 0xf000f00ffff0f000f000f00ffff0f00
def w329 : Nat := 0xa0aaaaaaaaaaaaa0a0aaaaaaaaaaaaa
def w330 : Nat := 0xfcfcccccccccccccfcfccccccccccccc
def w331 : Nat := 0xaaaaaaaaa0a00000aaaaaaaaa0a00000
def w332 : Nat := 0xaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaaa
def w333 : Nat := 0xa0a0aaaaaaaaaaaaa0a0aaaaaaaaaaaa
def w334 : Nat := 0xaaaaaaaaa0a0aaaaaaaaaaaaa0a0aaaa
def w335 : Nat := 0xff00ff00f000ff00ff00ff00f000ff00
def w336 : Nat := 0xa0a0000aaaaaaaa0a0a0000aaaaaaaa
def w337 : Nat := 0xf5f5000055550000f5f5000055550000
def w338 : Nat := 0xfffffffffffffffffcfcfcfccccccccc
def w339 : Nat := 0x3030303333333330000000000000000
def w340 : Nat := 0xa8a8a8a888888888a8a8a8a888888888
def w341 : Nat := 0x2020202222222220202020222222222
def w342 : Nat := 0xfc00fc00cc00cc00fc00fc00cc00cc00
def w343 : Nat := 0x3000300330033000300030033003300
def w344 : Nat := 0xfcfc0000cccc0000fcfc0000cccc0000
def w345 : Nat := 0x3030000333300000303000033330000
def w346 : Nat := 0xf000000ff0000000f000000ff000000
def w347 : Nat := 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
def w348 : Nat := 0x555500005f5f0000555500005f5f0000
def w349 : Nat := 0xff000000f0000000ff000000f0000000
def w350 : Nat := 0xaa00aa00a000a000aa00aa00a000a000
def w351 : Nat := 0xaaaa0a0aaaaa0000aaaa0a0aaaaa
def w352 : Nat := 0xff000f00ff000000ff000f00ff00
def w353 : Nat := 0x55005500f500f50055005500f500f500
def w354 : Nat := 0x55550000f5f5000055550000f5f50000
def w355 : Nat := 0x5f5f0000555500005f5f000055550000
def w356 : Nat := 0xa0aaaaa0000aaaa0a0aaaaa0000aaaa
def w357 : Nat := 0xf00ff000000ff000f00ff000000ff00
def w358 : Nat := 0xfff00000f0f00000fff00000f0f00000
def w359 : Nat := 0xaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
def w360 : Nat := 0xff00f000f000f000ff00f000f000f000
def w361 : Nat := 0xa0a0a0aaaaa0a0a0a0a0a0aaaaa0a0a
def w362 : Nat := 0xf000f00ff000f000f000f00ff000f00
def w363 : Nat := 0xffffffffffffffffececececcccccccc
def w364 : Nat := 0x13131313333333330000000000000000
def w365 : Nat := 0xffff0000f5000000ffff0000f5000000
def w366 : Nat := 0xfffffffffffffffffcfcfcfcdcdcdcdc
def w367 : Nat := 0x3030303232323230000000000000000
def w368 : Nat := 0xfffffffffffffffffcccccccfccccccc
def w369 : Nat := 0x3333333033333330000000000000000
def w370 : Nat := 0xfffffffffffffffffcccfccccccccccc
def w371 : Nat := 0x3330333333333330000000000000000
def w372 : Nat := 0xfffffffffffffffffcfccccccccccccc
def w373 : Nat := 0x3033333333333330000000000000000
def w374 : Nat := 0xf0f0f0fffffffff0c0c0c0ccccccccc
def w375 : Nat := 0x57005700770077005700570077007700
def w376 : Nat := 0x57570000777700005757000077770000
def w377 : Nat := 0xaaaaaa0aaaaaaa00aaaaaa0aaaaaaa
def w378 : Nat := 0xfffffffff0f0f0f0fcfcfcfcc0c0c0c0
def w379 : Nat := 0xffffffff0000fffffcfcfcfc0000cccc
def w380 : Nat := 0xffcc0000ffcc0000ffcc0000ffcc
def w381 : Nat := 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w382 : Nat := 0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w383 : Nat := 0xffccccccffccccccffccccccffcccccc
def w384 : Nat := 0xcccccc00cccccc00cccccc00cccccc
def w385 : Nat := 0x33ffff000000000033ffff00000000
def w386 : Nat := 0x3333cccc3333cccc3333cccc3333cccc
def w387 : Nat := 0xfffafafafffafafafffafafafffafafa
def w388 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w389 : Nat := 0xffffffffccccccccffffffffcccccccc
def w390 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def w391 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w392 : Nat := 0xeeeecccceeeecccceeeecccceeeecccc
def w393 : Nat := 0xffaaffaaff00ff00ffaaffaaff00ff00
def w394 : Nat := 0xff00cc00ff00cc00ff00cc00ff00cc00
def w395 : Nat := 0xffffccccffff0000ffffccccffff0000
def w396 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w397 : Nat := 0xffffffffffffffffcccccccccccccccc
def w398 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def w399 : Nat := 0xff00ff00ff00ff000000000000000000
def w400 : Nat := 0xffff0000ffff00000000000000000000
def w401 : Nat := 0xffffffff000000000000000000000000
def w402 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w403 : Nat := 0xeeeeeeee00000000eeeeeeee00000000
def w404 : Nat := 0xa000a000a000a000a000a000a000a000
def w405 : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w406 : Nat := 0xa0a0a0a0a0a0a0a00000000000000000
def w407 : Nat := 0xfafa0000fafa0000fafa0000fafa0000
def w408 : Nat := 0xfafafafa00000000fafafafa00000000
def w409 : Nat := 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w410 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w411 : Nat := 0xffffaaaa00000000ffffaaaa00000000
def w412 : Nat := 0xffffaaaaffffaaaa0000000000000000
def w413 : Nat := 0xeeeeeeeecccccccceeeeeeeecccccccc
def w414 : Nat := 0xffffaaaaffff0000ffffaaaaffff0000
def w415 : Nat := 0xaaaaaaaa000000000000000000000000
def w416 : Nat := 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w417 : Nat := 0xffff0000aaaa0000ffff0000aaaa0000
def w418 : Nat := 0xffffffffaaaaaaaa0000000000000000
def w419 : Nat := 0xeeeeeeeeeeeeeeeecccccccccccccccc
def w420 : Nat := 0xfafafafafafafafaf0f0f0f0f0f0f0f0
def w421 : Nat := 0xffffffffaaaaaaaaffffffff00000000
def w422 : Nat := 0xfffffcfcfffffcfcfffffcfcfffffcfc
def w423 : Nat := 0xfffffffffcfcfcfcfffffffffcfcfcfc
def w424 : Nat := 0xfcfcfcfcfcfcfcfc0000000000000000
def w425 : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w426 : Nat := 0xffffcccc00000000ffffcccc00000000
def w427 : Nat := 0xaaaaaaaa88888888aaaaaaaa88888888
def w428 : Nat := 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w429 : Nat := 0xff00ff00cc00cc00ff00ff00cc00cc00
def w430 : Nat := 0xffff0000cccc0000ffff0000cccc0000
def w431 : Nat := 0xffffffffffffccccffffffffffffcccc
def w432 : Nat := 0xffffffffcccccccc0000000000000000
def w433 : Nat := 0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w434 : Nat := 0xfcfcccccfcfcccccfcfcccccfcfccccc
def w435 : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w436 : Nat := 0xff00f000ff00f000ff00f000ff00f000
def w437 : Nat := 0xfffff0f000000000fffff0f000000000
def w438 : Nat := 0xfffff0f0fffff0f00000000000000000
def w439 : Nat := 0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w440 : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def w441 : Nat := 0xf0f0f0f0000000000000000000000000
def w442 : Nat := 0xfffffffffafafafafffffffffafafafa
def w443 : Nat := 0xfffffffffffff0f0fffffffffffff0f0
def w444 : Nat := 0xfcfcfcfcfcfcfcfccccccccccccccccc
def w445 : Nat := 0xfffffffff0f0f0f0ffffffff00000000
def w446 : Nat := 0xffccffccccccccccffccffcccccccccc
def w447 : Nat := 0xffffff00ffff0000ffffff00ffff0000
def w448 : Nat := 0xffccffccffccffcccccccccccccccccc
def w449 : Nat := 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0
def w450 : Nat := 0xffffffffff00ff00ffffffff00000000
def w451 : Nat := 0xffffccccccccccccffffcccccccccccc
def w452 : Nat := 0xffffccccffffcccccccccccccccccccc
def w453 : Nat := 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0
def w454 : Nat := 0xffffffffffff0000ffffffff00000000
def w455 : Nat := 0xffffffffcccccccccccccccccccccccc
def w456 : Nat := 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0
def w457 : Nat := 0xe0e00000e0e00000e0e00000e0e00000
def w458 : Nat := 0xe0e0e0e000000000e0e0e0e000000000
def w459 : Nat := 0xffffffffe0e0e0e0ffffffffe0e0e0e0
def w460 : Nat := 0xfefef0f0fefef0f0fefef0f0fefef0f0
def w461 : Nat := 0xeeee000000000000eeee000000000000
def w462 : Nat := 0xffffffffeeee0000ffffffffeeee0000
def w463 : Nat := 0xfefefefef0f0f0f0fefefefef0f0f0f0
def w464 : Nat := 0xeeeee0e0eeeee0e0eeeee0e0eeeee0e0
def w465 : Nat := 0xeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0
def w466 : Nat := 0xeeeeeeeeeeee0000eeeeeeeeeeee0000
def w467 : Nat := 0xec00ec00ec00ec00ec00ec00ec00ec00
def w468 : Nat := 0xecec0000ecec0000ecec0000ecec0000
def w469 : Nat := 0xecececec00000000ecececec00000000
def w470 : Nat := 0xffffffffececececffffffffecececec
def w471 : Nat := 0xeccceccceccceccceccceccceccceccc
def w472 : Nat := 0xa0000000a0000000a0000000a0000000
def w473 : Nat := 0xa000a00000000000a000a00000000000
def w474 : Nat := 0xffffffffa000a000ffffffffa000a000
def w475 : Nat := 0xececccccececccccececccccececcccc
def w476 : Nat := 0xa0a0000000000000a0a0000000000000
def w477 : Nat := 0xffffffffa0a00000ffffffffa0a00000
def w478 : Nat := 0xffffffffffffffffa0a00000a0a00000
def w479 : Nat := 0xff00a000ff00a000ff00a000ff00a000
def w480 : Nat := 0xffffa0a000000000ffffa0a000000000
def w481 : Nat := 0xffffa0a0ffffa0a00000000000000000
def w482 : Nat := 0xffffa0a0ffff0000ffffa0a0ffff0000
def w483 : Nat := 0xffa0ffa0ff00ff00ffa0ffa0ff00ff00
def w484 : Nat := 0xffffffffffffffffa0a0a0a000000000
def w485 : Nat := 0xffffffffa0a0a0a00000000000000000
def w486 : Nat := 0xff00ff00a000a000ff00ff00a000a000
def w487 : Nat := 0xffffa0a0ffffa0a0ffff0000ffff0000
def w488 : Nat := 0xa0a08080a0a08080a0a08080a0a08080
def w489 : Nat := 0xa0a0a0a080808080a0a0a0a080808080
def w490 : Nat := 0xffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
def w491 : Nat := 0xffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0
def w492 : Nat := 0xffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0
def w493 : Nat := 0xa0a0a0a0a0a00000a0a0a0a0a0a00000
def w494 : Nat := 0xffffa0a0ffffa0a0a0a0a0a0a0a0a0a0
def w495 : Nat := 0xffffffffa0a0a0a0a0a0a0a0a0a0a0a0
def w496 : Nat := 0xfafa000000000000fafa000000000000
def w497 : Nat := 0xfffffffffafa0000fffffffffafa0000
def w498 : Nat := 0xfafafafafafa0000fafafafafafa0000
def w499 : Nat := 0xeecccccceecccccceecccccceecccccc
def w500 : Nat := 0xfaf0f0f0faf0f0f0faf0f0f0faf0f0f0
def w501 : Nat := 0xaa00000000000000aa00000000000000
def w502 : Nat := 0xffffffffaa000000ffffffffaa000000
def w503 : Nat := 0xeecceecccccccccceecceecccccccccc
def w504 : Nat := 0xfaf0faf0f0f0f0f0faf0faf0f0f0f0f0
def w505 : Nat := 0xa800a800a800a800a800a800a800a800
def w506 : Nat := 0xaa008800aa008800aa008800aa008800
def w507 : Nat := 0xaa00aa0088008800aa00aa0088008800
def w508 : Nat := 0xaa00a000aa00a000aa00a000aa00a000
def w509 : Nat := 0xaa00aa00aa000000aa00aa00aa000000
def w510 : Nat := 0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0
def w511 : Nat := 0xfefefcfcfefefcfcfefefcfcfefefcfc
def w512 : Nat := 0xee00cc00ee00cc00ee00cc00ee00cc00
def w513 : Nat := 0xeeeecccc00000000eeeecccc00000000
def w514 : Nat := 0xffffffffeeeeccccffffffffeeeecccc
def w515 : Nat := 0xfa00f000fa00f000fa00f000fa00f000
def w516 : Nat := 0xfafaf0f000000000fafaf0f000000000
def w517 : Nat := 0xfffffffffafaf0f0fffffffffafaf0f0
def w518 : Nat := 0xeeeecccccccccccceeeecccccccccccc
def w519 : Nat := 0xfafaf0f0f0f0f0f0fafaf0f0f0f0f0f0
def w520 : Nat := 0xffaaff00ff00ff00ffaaff00ff00ff00
def w521 : Nat := 0xf0f0f0f0a0a00000f0f0f0f0a0a00000
def w522 : Nat := 0xff00ff00aa000000ff00ff00aa000000
def w523 : Nat := 0xa8a80000a8a80000a8a80000a8a80000
def w524 : Nat := 0xaaaa000088880000aaaa000088880000
def w525 : Nat := 0xfaaaf000faaaf000faaaf000faaaf000
def w526 : Nat := 0xfafaf0f0aaaa0000fafaf0f0aaaa0000
def w527 : Nat := 0xffaaff00aaaa0000ffaaff00aaaa0000
def w528 : Nat := 0xf0f0a0a000000000f0f0a0a000000000
def w529 : Nat := 0xfffffffff0f0a0a0fffffffff0f0a0a0
def w530 : Nat := 0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
def w531 : Nat := 0xfffffafaf0f0f0f0fffffafaf0f0f0f0
def w532 : Nat := 0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0
def w533 : Nat := 0xfefefefefcfcfcfcfefefefefcfcfcfc
def w534 : Nat := 0xee00ee00cc00cc00ee00ee00cc00cc00
def w535 : Nat := 0xeeee0000cccc0000eeee0000cccc0000
def w536 : Nat := 0xfa00fa00f000f000fa00fa00f000f000
def w537 : Nat := 0xa8a8a8a800000000a8a8a8a800000000
def w538 : Nat := 0xaaaa888800000000aaaa888800000000
def w539 : Nat := 0xfaaafaaaf000f000faaafaaaf000f000
def w540 : Nat := 0xaaaaa0a000000000aaaaa0a000000000
def w541 : Nat := 0xfafafafaf0f0f0f0aaaaaaaa00000000
def w542 : Nat := 0xffaaaaaaff000000ffaaaaaaff000000
def w543 : Nat := 0xffaaffaaff00ff00aaaaaaaa00000000
def w544 : Nat := 0xffffaaaaffff0000aaaaaaaa00000000
def w545 : Nat := 0xf0f00000a0a00000f0f00000a0a00000
def w546 : Nat := 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a0
def w547 : Nat := 0xfffff0f0fafaf0f0fffff0f0fafaf0f0
def w548 : Nat := 0xe0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0
def w549 : Nat := 0xfefefefefefefefefcfcfcfcfcfcfcfc
def w550 : Nat := 0xeeeeeeee00000000cccccccc00000000
def w551 : Nat := 0xffffffffeeeeeeeeffffffffcccccccc
def w552 : Nat := 0xfafafafa00000000f0f0f0f000000000
def w553 : Nat := 0xfffffffffafafafafffffffff0f0f0f0
def w554 : Nat := 0xf0f0f0f0a0a0a0a0f0f0f0f000000000
def w555 : Nat := 0xfafafafaaaaaaaaaf0f0f0f000000000
def w556 : Nat := 0xffffffffa8a8a8a8ffffffffa8a8a8a8
def w557 : Nat := 0xfc000000fc000000fc000000fc000000
def w558 : Nat := 0xfc00fc0000000000fc00fc0000000000
def w559 : Nat := 0xfffffffffc00fc00fffffffffc00fc00
def w560 : Nat := 0xfcfc000000000000fcfc000000000000
def w561 : Nat := 0xfffffffffcfc0000fffffffffcfc0000
def w562 : Nat := 0xfffffffffffffffffcfc0000fcfc0000
def w563 : Nat := 0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
def w564 : Nat := 0xff00fc00ff00fc00ff00fc00ff00fc00
def w565 : Nat := 0xfffffcfc00000000fffffcfc00000000
def w566 : Nat := 0xfffffcfcfffffcfc0000000000000000
def w567 : Nat := 0xfffffffffffffffffcfcfcfc00000000
def w568 : Nat := 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8
def w569 : Nat := 0xff00ff00fc00fc00ff00ff00fc00fc00
def w570 : Nat := 0xffff0000fcfc0000ffff0000fcfc0000
def w571 : Nat := 0xfffffffffcfcfcfc0000000000000000
def w572 : Nat := 0xfffcfcfcfffcfcfcfffcfcfcfffcfcfc
def w573 : Nat := 0xfffcfffcfcfcfcfcfffcfffcfcfcfcfc
def w574 : Nat := 0xfffcfffcfffcfffcfcfcfcfcfcfcfcfc
def w575 : Nat := 0xfffffcfcfcfcfcfcfffffcfcfcfcfcfc
def w576 : Nat := 0xfcfcfcfcfcfc0000fcfcfcfcfcfc0000
def w577 : Nat := 0xfffffcfcfffffcfcfcfcfcfcfcfcfcfc
def w578 : Nat := 0xfffffffffcfcfcfcfcfcfcfcfcfcfcfc
def w579 : Nat := 0xfafaf8f8fafaf8f8fafaf8f8fafaf8f8
def w580 : Nat := 0xffffffffaaaa8888ffffffffaaaa8888
def w581 : Nat := 0xf000c000f000c000f000c000f000c000
def w582 : Nat := 0xf0f0c0c000000000f0f0c0c000000000
def w583 : Nat := 0xfffffffff0f0c0c0fffffffff0f0c0c0
def w584 : Nat := 0xfffffffffffffffff0f0c0c0f0f0c0c0
def w585 : Nat := 0xffffccccf0f0c0c0ffffccccf0f0c0c0
def w586 : Nat := 0xfff0fcf0fff0fcf0fff0fcf0fff0fcf0
def w587 : Nat := 0xff00cc0000000000ff00cc0000000000
def w588 : Nat := 0xffffffffff00cc00ffffffffff00cc00
def w589 : Nat := 0xfffffcfcf0f0f0f0fffffcfcf0f0f0f0
def w590 : Nat := 0xfafafafaf8f8f8f8fafafafaf8f8f8f8
def w591 : Nat := 0xffaaffaaff88ff88ffaaffaaff88ff88
def w592 : Nat := 0xf000f000c000c000f000f000c000c000
def w593 : Nat := 0xfffffffffcccfcccfffffffffcccfccc
def w594 : Nat := 0xf0f00000c0c00000f0f00000c0c00000
def w595 : Nat := 0xfffffffffcfcccccfffffffffcfccccc
def w596 : Nat := 0xfffff0f0ccccc0c0fffff0f0ccccc0c0
def w597 : Nat := 0xfffffffffffffffff0f0f0f0c0c0c0c0
def w598 : Nat := 0xfffffffffcfcfcfcffffffffcccccccc
def w599 : Nat := 0xff000000cc000000ff000000cc000000
def w600 : Nat := 0xffffffffffccccccffffffffffcccccc
def w601 : Nat := 0xfff0fff0fcf0fcf0fff0fff0fcf0fcf0
def w602 : Nat := 0xffffffffffccffccffffffffcccccccc
def w603 : Nat := 0xfffff0f0fcfcf0f0fffff0f0fcfcf0f0
def w604 : Nat := 0xffffffffffffccccffffffffcccccccc
def w605 : Nat := 0xfffff0f0fffff0f0ccccc0c0ccccc0c0
def w606 : Nat := 0xfffffffff0f0f0f0ccccccccc0c0c0c0
def w607 : Nat := 0xa888a888a888a888a888a888a888a888
def w608 : Nat := 0xfccc0000fccc0000fccc0000fccc0000
def w609 : Nat := 0xfcccfccc00000000fcccfccc00000000
def w610 : Nat := 0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa
def w611 : Nat := 0xf000000000000000f000000000000000
def w612 : Nat := 0xfffffffffffffffff0000000f0000000
def w613 : Nat := 0xfffffffffffffffff000f00000000000
def w614 : Nat := 0xaaaaaaaaa000a000aaaaaaaaa000a000
def w615 : Nat := 0xfffffffff000f0000000000000000000
def w616 : Nat := 0xf000f000f0000000f000f000f0000000
def w617 : Nat := 0xa8a88888a8a88888a8a88888a8a88888
def w618 : Nat := 0xfc00cc00fc00cc00fc00cc00fc00cc00
def w619 : Nat := 0xfcfccccc00000000fcfccccc00000000
def w620 : Nat := 0xfffffffffffffffffcfcccccfcfccccc
def w621 : Nat := 0xfffffffffffffffff0f0000000000000
def w622 : Nat := 0xff00ff00f0000000ff00ff00f0000000
def w623 : Nat := 0xfff0ff00f0f00000fff0ff00f0f00000
def w624 : Nat := 0xeeeeececeeeeececeeeeececeeeeecec
def w625 : Nat := 0xffffffffaaaaa0a0ffffffffaaaaa0a0
def w626 : Nat := 0xffccfcccffccfcccffccfcccffccfccc
def w627 : Nat := 0xff00f00000000000ff00f00000000000
def w628 : Nat := 0xffffffffff00f000ffffffffff00f000
def w629 : Nat := 0xffaafaaaffaafaaaffaafaaaffaafaaa
def w630 : Nat := 0xfffffcfcccccccccfffffcfccccccccc
def w631 : Nat := 0xfffffafaaaaaaaaafffffafaaaaaaaaa
def w632 : Nat := 0xfffffcfcfffffcfccccccccccccccccc
def w633 : Nat := 0xfefefefeeeeeeeeefefefefeeeeeeeee
def w634 : Nat := 0xfffffcfcffffccccfffffcfcffffcccc
def w635 : Nat := 0xfcfcfcfccccccccc0000000000000000
def w636 : Nat := 0xfcfcfcfccccccccccccccccccccccccc
def w637 : Nat := 0xfff0f0f0ff000000fff0f0f0ff000000
def w638 : Nat := 0xfff0fff0ff00ff00f0f0f0f000000000
def w639 : Nat := 0xfffff0f0ffff0000f0f0f0f000000000
def w640 : Nat := 0xeeeeeeeeececececeeeeeeeeecececec
def w641 : Nat := 0xff00ff00fa00fa00ff00ff00fa00fa00
def w642 : Nat := 0xffff0000fafa0000ffff0000fafa0000
def w643 : Nat := 0xfffffffffafafafa0000000000000000
def w644 : Nat := 0xfffffffffff0f0f0fffffffffff0f0f0
def w645 : Nat := 0xffccffccfcccfcccffccffccfcccfccc
def w646 : Nat := 0xffaaffaafaaafaaaffaaffaafaaafaaa
def w647 : Nat := 0xffffff00fffff000ffffff00fffff000
def w648 : Nat := 0xff00ff00f000f0000000000000000000
def w649 : Nat := 0xfffffffffff0fff0fffffffff0f0f0f0
def w650 : Nat := 0xffffccccfcfcccccffffccccfcfccccc
def w651 : Nat := 0xffffaaaafafaaaaaffffaaaafafaaaaa
def w652 : Nat := 0xffff0000f0f000000000000000000000
def w653 : Nat := 0xff00ff00ff00f000ff00ff00ff00f000
def w654 : Nat := 0xfffffffffffff0f00000000000000000
def w655 : Nat := 0xfffffffffffff0f0fffffffff0f0f0f0
def w656 : Nat := 0xfffffffffcfcfcfccccccccccccccccc
def w657 : Nat := 0xa8a8a8a8a8a8a8a88888888888888888
def w658 : Nat := 0xfcfcfcfc00000000cccccccc00000000
def w659 : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaa00000000
def w660 : Nat := 0xaa888888aa888888aa888888aa888888
def w661 : Nat := 0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
def w662 : Nat := 0xffcccccc00000000ffcccccc00000000
def w663 : Nat := 0xaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0
def w664 : Nat := 0xfff0f0f000000000fff0f0f000000000
def w665 : Nat := 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
def w666 : Nat := 0xffccccccccccccccffcccccccccccccc
def w667 : Nat := 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
def w668 : Nat := 0xaaaaaaaaaa000000aaaaaaaaaa000000
def w669 : Nat := 0xf0f0f0f0f0000000f0f0f0f0f0000000
def w670 : Nat := 0xaa88aa8888888888aa88aa8888888888
def w671 : Nat := 0xf0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0
def w672 : Nat := 0xffcc0000cccc0000ffcc0000cccc0000
def w673 : Nat := 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0
def w674 : Nat := 0xaa88aa88aa88aa888888888888888888
def w675 : Nat := 0xf0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0
def w676 : Nat := 0xffccffcc00000000cccccccc00000000
def w677 : Nat := 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0
def w678 : Nat := 0xfff0fff000000000f0f0f0f000000000
def w679 : Nat := 0xaaaaaaaaaa00aa00aaaaaaaa00000000
def w680 : Nat := 0xf0f0f0f0f000f000f0f0f0f000000000
def w681 : Nat := 0xaaaa888888888888aaaa888888888888
def w682 : Nat := 0xf0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0
def w683 : Nat := 0xff00cc00cc00cc00ff00cc00cc00cc00
def w684 : Nat := 0xfffff0f0f0f0f0f00000000000000000
def w685 : Nat := 0xeeeeeeeeeeeecccceeeeeeeeeeeecccc
def w686 : Nat := 0xfafafafafafaf0f0fafafafafafaf0f0
def w687 : Nat := 0xfcfcfcfcfcfcccccfcfcfcfcfcfccccc
def w688 : Nat := 0xfffffffffffffffff0f0f0f0f0f00000
def w689 : Nat := 0xffccffccffccccccffccffccffcccccc
def w690 : Nat := 0xfff0fff0fff0f0f0fff0fff0fff0f0f0
def w691 : Nat := 0xaaaa8888aaaa88888888888888888888
def w692 : Nat := 0xf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0
def w693 : Nat := 0xffffcccc00000000cccccccc00000000
def w694 : Nat := 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0
def w695 : Nat := 0xfffff0f000000000f0f0f0f000000000
def w696 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaa00000000
def w697 : Nat := 0xf0f0f0f0f0f00000f0f0f0f000000000
def w698 : Nat := 0xaaaaaaaa888888888888888888888888
def w699 : Nat := 0xf0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0
def w700 : Nat := 0xaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
def w701 : Nat := 0xeccccccceccccccceccccccceccccccc
def w702 : Nat := 0xffffffffa0000000ffffffffa0000000
def w703 : Nat := 0xeccceccccccccccceccceccccccccccc
def w704 : Nat := 0xececccccccccccccececcccccccccccc
def w705 : Nat := 0xffffffffa0a0a0a0cccccccc80808080
def w706 : Nat := 0xff00ff00fa00f000ff00ff00fa00f000
def w707 : Nat := 0xfcfcececccccccccfcfcececcccccccc
def w708 : Nat := 0xff00ff00f000a000ff00ff00f000a000
def w709 : Nat := 0xfcfca8a8cccc8888fcfca8a8cccc8888
def w710 : Nat := 0xfffffafaffffaaaaf0f0f0f000000000
def w711 : Nat := 0xff00aa00f000a000ff00aa00f000a000
def w712 : Nat := 0xff00fa00f000f000ff00fa00f000f000
def w713 : Nat := 0xffaaffaaf000f000ffaaffaaf000f000
def w714 : Nat := 0xffaafaaaff00f000ffaafaaaff00f000
def w715 : Nat := 0xff00f000fa00f000ff00f000fa00f000
def w716 : Nat := 0xff00ff00fa00fa00ff00ff00f000f000
def w717 : Nat := 0xffff0000fafa0000ffff0000f0f00000
def w718 : Nat := 0xffff0000fc000000ffff0000fc000000
def w719 : Nat := 0xaaaaa8a8a8a8a8a8aaaaa8a8a8a8a8a8
def w720 : Nat := 0xff00fc00fc00fc00ff00fc00fc00fc00
def w721 : Nat := 0xaaaaa8a8aaaaa8a8a8a8a8a8a8a8a8a8
def w722 : Nat := 0xff00fc00ff00fc00fc00fc00fc00fc00
def w723 : Nat := 0xfffffcfc00000000fcfcfcfc00000000
def w724 : Nat := 0xaaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8
def w725 : Nat := 0xff00ff00fc00fc00fc00fc00fc00fc00
def w726 : Nat := 0xffff0000fcfc0000fcfc0000fcfc0000
def w727 : Nat := 0xfffffffff000c000fffffffff000c000
def w728 : Nat := 0xff00fc00f000f000ff00fc00f000f000
def w729 : Nat := 0xaaaaaaaaa888a888aaaaaaaaa888a888
def w730 : Nat := 0xffff0000fccc0000ffff0000fccc0000
def w731 : Nat := 0xfffff0f0c0c0c0c0fffff0f0c0c0c0c0
def w732 : Nat := 0xaaaaaaaaa8a8a8a8aaaaaaaa88888888
def w733 : Nat := 0xaaaaaaaaaa88aa88aaaaaaaa88888888
def w734 : Nat := 0xff00f000fc00f000ff00f000fc00f000
def w735 : Nat := 0xfffffffff000f000ccccccccc000c000
def w736 : Nat := 0xfffff0f0f0f0f0f0ccccc0c0c0c0c0c0
def w737 : Nat := 0xfcccccccccccccccfccccccccccccccc
def w738 : Nat := 0xfcccfcccfcccccccfcccfcccfccccccc
def w739 : Nat := 0xffaafaaa00000000ffaafaaa00000000
def w740 : Nat := 0xffffa8a8ffff8888ffffa8a8ffff8888
def w741 : Nat := 0xffaa0000faaa0000ffaa0000faaa0000
def w742 : Nat := 0xffaaffaafaaafaaa0000000000000000
def w743 : Nat := 0xffaaaaaafaaaaaaaffaaaaaafaaaaaaa
def w744 : Nat := 0xffffff00fffff0000000000000000000
def w745 : Nat := 0xfffffffff000f000ffffffff00000000
def w746 : Nat := 0xffff0000fff00000ffff0000f0f00000
def w747 : Nat := 0xff00aa00fa00aa00ff00aa00fa00aa00
def w748 : Nat := 0xffffaaaafafaaaaa0000000000000000
def w749 : Nat := 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w750 : Nat := 0xff00ff00ff00f000ff00ff00f000f000
def w751 : Nat := 0xfffffffff0c0c0c0fffffffff0c0c0c0
def w752 : Nat := 0xfcfcfcfcfcccccccfcfcfcfcfccccccc
def w753 : Nat := 0xfffffffff0c0f0c0ffffffffc0c0c0c0
def w754 : Nat := 0xfcfcfcfcfcccfcccfcfcfcfccccccccc
def w755 : Nat := 0xfffffcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w756 : Nat := 0xfffffcfcccccccccfcfcfcfccccccccc
def b0_T : Nat := 0xeac8e000eac8e000eac8e000eac8e000
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],[(1,0x2a0820002a0820002a0820002a082000),(2,0x40c8400040c8400040c8400040c84000),(4,0x4040e0004040e0004040e0004040e000),(8,0x2200e0002200e0002200e0002200e000),(16,0xac800000ac800000ac800000ac80000)])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_P : List Nat := []
noncomputable def b0_D5 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
def b0_D4 : List StD := []
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := by intro s h; cases h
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
def b1_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[(10,3),(9,3),(9,5)],[],[(1,0x2800280028002800280028002800280),(2,0x4800480048004800480048004800480),(4,0x10801080108010801080108010801080),(8,0x7e007e007e007e007e007e007e007e00)])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_P : List Nat := [405,348,349,350]
noncomputable def b1_D5 : List StD := ([
([w0,w1,w2,w3],0x1010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
noncomputable def b1_D4 : List StD := ([
([w5,w0,w1,w2,w3],0x100000010000),
([w0,w1,w6,w2,w3],0x100000000001),
([w7,w0,w1,w2,w3],0x1000000100100),
([w8,w0,w1,w2,w3],0x1000000100100),
([w9,w0,w1,w2,w3],0x100000100000),
([w0,w1,w2,w10,w3],0x100000000010),
([w11,w0,w1,w2,w3],0x1000001000010),
([w12,w0,w1,w2,w3],0x1000001000010),
([w13,w0,w1,w2,w3],0x10000200001010),
([w0,w1,w2,w3,w14],0x10010010000200),
([w15,w0,w1,w2,w3],0x100001000000),
([w16,w0,w1,w2,w3],0x100001000000),
([w0,w17,w1,w2,w3],0x100010000000),
([w0,w1,w2,w18,w3],0x100000010000),
([w19,w0,w1,w2,w3],0x1000100000001),
([w20,w0,w1,w2,w3],0x1000100000001),
([w0,w21,w1,w2,w3],0x10030001000001),
([w0,w1,w2,w3,w22],0x10010003001000),
([w23,w0,w1,w2,w3],0x100100000000),
([w24,w0,w1,w2,w3],0x100100000000),
([w0,w1,w25,w2,w3],0x10400000100010),
([w0,w1,w2,w3,w26],0x10004010001000),
([w27,w0,w1,w2,w3],0x101000000000),
([w28,w0,w1,w2,w3],0x101000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
noncomputable def b1_D3 : List StD := ([
([w5,w6,w2,w3],0x10000001),
([w0,w1,w29,w3],0x1000000),
([w0,w1,w30,w3],0x1000000),
([w7,w8,w2,w3],0x10000001),
([w0,w1,w31,w3],0x1000000),
([w0,w32,w1,w3],0x1000000),
([w9,w1,w10,w3],0x10000010),
([w0,w33,w2,w3],0x1000000),
([w0,w34,w2,w3],0x1000000),
([w11,w12,w1,w3],0x10000001),
([w0,w35,w2,w3],0x1000000),
([w36,w0,w2,w3],0x1000000),
([w0,w37,w2,w3],0x1000000),
([w38,w0,w2,w3],0x1000000),
([w0,w1,w39,w3],0x1000000),
([w40,w0,w1,w3],0x1000000),
([w0,w41,w2,w3],0x1000000),
([w42,w0,w2,w3],0x1000000),
([w0,w1,w43,w3],0x1000000),
([w44,w0,w1,w3],0x1000000),
([w15,w16,w1,w2],0x10000002),
([w0,w17,w18,w3],0x10001000),
([w45,w1,w2,w3],0x1000000),
([w46,w1,w2,w3],0x1000000),
([w19,w20,w0,w3],0x10000001),
([w47,w1,w2,w3],0x1000000),
([w48,w1,w2,w3],0x1000000),
([w1,w49,w2,w3],0x1000000),
([w50,w1,w2,w3],0x1000000),
([w0,w1,w51,w3],0x1000000),
([w52,w0,w1,w3],0x1000000),
([w53,w1,w2,w3],0x1000000),
([w54,w1,w2,w3],0x1000000),
([w0,w1,w55,w3],0x1000000),
([w56,w0,w1,w3],0x1000000),
([w23,w24,w0,w2],0x10000003),
([w1,w2,w57,w3],0x1000000),
([w58,w1,w2,w3],0x1000000),
([w0,w2,w59,w3],0x1000000),
([w60,w0,w2,w3],0x1000000),
([w61,w1,w2,w3],0x1000000),
([w62,w1,w2,w3],0x1000000),
([w0,w63,w2,w3],0x1000000),
([w64,w0,w2,w3],0x1000000),
([w27,w28,w0,w1],0x10000004)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
noncomputable def b1_D2 : List StD := ([
([w65,w2,w3],0x1000),
([w66,w1,w3],0x1000),
([w67,w0,w3],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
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
def b2_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],[(1,0xa8000000a8000000a8000000a80000),(2,0x8c0000008c0000008c0000008c000),(4,0x20c0000020c0000020c0000020c000),(8,0x5700c0005700c0005700c0005700c000),(16,0x3fa800003fa800003fa800003fa80000)])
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
def b3_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
def b3_Z : List SliceD := []
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  intro s h; cases h
def b3_C : List (Nat × List (Nat × Nat × Nat)) := []
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],[(1,0xa000a000a000a000a000a000a000a00),(2,0xc000c000c000c000c000c000c000c0),(4,0x50c050c050c050c050c050c050c050c0),(8,0x3a003a003a003a003a003a003a003a00)])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_P : List Nat := []
noncomputable def b3_D3 : List StD := ([
([w0,w1,w2,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P 900 p.2 [])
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
def b4_T : Nat := 0xfcccf080a8000000fcccf080a8000000
def b4_R : List Nat := [0, 1, 2, 3, 4, 5]
def b4_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,25,29),(3,19,27),(4,11,27),(5,7,39)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xaaaaaaaaaaaaaaaa,6,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b4_B b0_B b0_L (by decide +kernel)
theorem b4_S1 : SliceN true b4_R b4_T (0xcccccccccccccccc,7,[2, 0, 3, 4, 5]) := mkSlice (w:=2) b4_B b2_B b2_L (by decide +kernel)
theorem b4_S2 : SliceN true b4_R b4_T (0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]) := mkSlice (w:=4) b4_B b2_B b2_L (by decide +kernel)
theorem b4_S3 : SliceN true b4_R b4_T (0xaa00aa00aa00aa00,4,[1, 5, 2, 4]) := mkSlice (w:=9) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S4 : SliceN true b4_R b4_T (0xaaaa0000aaaa0000,4,[2, 5, 1, 3]) := mkSlice (w:=17) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S5 : SliceN true b4_R b4_T (0xaaaaaaaa00000000,4,[3, 4, 1, 2]) := mkSlice (w:=33) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S6 : SliceN true b4_R b4_T (0xcc00cc00cc00cc00,4,[0, 2, 5, 4]) := mkSlice (w:=10) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S7 : SliceN true b4_R b4_T (0xf0f00000f0f00000,4,[0, 1, 5, 3]) := mkSlice (w:=20) b4_B b3_B b3_L (by decide +kernel)
def b4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,7,[2, 0, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]),(0xaa00aa00aa00aa00,4,[1, 5, 2, 4]),(0xaaaa0000aaaa0000,4,[2, 5, 1, 3]),(0xaaaaaaaa00000000,4,[3, 4, 1, 2]),(0xcc00cc00cc00cc00,4,[0, 2, 5, 4]),(0xf0f00000f0f00000,4,[0, 1, 5, 3])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,b4_S1,b4_S2,b4_S3,b4_S4,b4_S5,b4_S6,b4_S7,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(1,[(0,1,2)]),(2,[(0,1,3)]),(4,[]),(5,[]),(6,[]),(2,[(2,1,3)]),(1,[(0,1,3)]),(2,[(0,1,2)]),(1,[(2,1,3)]),(7,[]),(1,[(0,1,4)]),(2,[(0,1,4)]),(1,[(2,1,4)]),(2,[(2,1,4)]),(1,[(0,2,3)]),(2,[(0,2,3)]),(1,[(2,2,3)]),(2,[(2,2,3)]),(1,[(0,2,4)]),(2,[(0,3,4)]),(2,[(1,3,4)]),(1,[(2,2,4)]),(2,[(2,3,4)]),(2,[(3,3,4)]),(1,[(0,3,4)]),(2,[(0,2,4)]),(1,[(1,3,4)]),(1,[(2,3,4)]),(2,[(2,2,4)]),(1,[(3,3,4)]),(1,[(2,2,3),(2,1,5)]),(2,[(2,2,3),(2,1,5)]),(2,[(1,3,4),(0,1,5)]),(2,[(1,3,4),(0,0,5)]),(2,[(1,3,4),(0,2,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(0,0,5)]),(1,[(1,3,4),(0,2,5)])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[(29,53),(27,43),(44,53)],[],[(1,0x80a800000000000080a8000000),(2,0xccc0080080000000ccc008008000000),(4,0x3000f080200000003000f08020000000),(8,0x30007000a800000030007000a8000000),(16,0xc4c0000a80000000c4c0000a8000000),(32,0x54ccf0800000000054ccf08000000000)])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_P : List Nat := [405,3,6,7,2,0,1,348,349,8,13,5,10,4,9,11,12,16,17,18,19,20,21,22,24,25,26,29,30,31,32,350,34,35,36,37,38,39,40,41,14,15,23,27,28,33]
noncomputable def b4_D8 : List StD := ([
([w0,w1,w2,w3,w4,w68],0x1010101070707060606060510510510706)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
noncomputable def b4_D7 : List StD := ([
([w13,w0,w1,w2,w3,w4,w68],0x1002100001c000005105105201c01e02410231050721c0621e052),
([w15,w0,w1,w2,w3,w4,w68],0x1002100001f00000510510520002410231050721f0621a02),
([w69,w0,w1,w2,w3,w4,w68],0x103100000001d0005105305102801d0341050231073280631d03),
([w70,w0,w1,w2,w3,w4,w68],0x1031000000029000510530510003410502310731b0632903),
([w71,w0,w1,w2,w3,w4,w68],0x100000000000540510510005034102410745a0645904),
([w72,w0,w1,w2,w3,w4,w68],0x1000000000005405105102b02a05034102410742b0642a04),
([w0,w1,w2,w73,w3,w4,w68],0x10101023104102030002d072d002c0062c000005100),
([w0,w1,w2,w3,w4,w74,w68],0x102410030020231001b00001a0000020000),
([w75,w0,w1,w2,w3,w4,w68],0x103100321000002e000000003410203101b0362e10351),
([w76,w0,w1,w2,w3,w4,w68],0x1002102310002f0000000000241021020272f101a0251),
([w0,w1,w2,w77,w3,w4,w68],0x1002418010203104000075b0380006380000105100),
([w0,w1,w2,w3,w4,w68,w78],0x10402310020218400392100023901a610000025100000),
([w79,w0,w1,w2,w3,w4,w68],0x10042100003b03a000000000203410410743b0643a04),
([w80,w0,w1,w2,w3,w4,w68],0x10024102100000000002000210231020725c01a02),
([w0,w1,w2,w3,w81,w4,w68],0x103419030400102103c0073c000065d00001051000),
([w0,w1,w2,w3,w4,w68,w82],0x104030319403210001b7100003d310033d00035100000),
([w83,w0,w1,w2,w3,w4,w68],0x104310003f00003e00000000304102410743f0643e04),
([w84,w0,w1,w2,w3,w4,w68],0x103410031000000000300003103023101b0635e03)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
noncomputable def b4_D6 : List StD := ([
([w85,w0,w1,w2,w3,w4,w68],0x100000000000000004100000),
([w86,w0,w1,w2,w3,w4,w68],0x10000000000000000000001),
([w70,w13,w1,w2,w3,w4,w68],0x1000000000000200000020002),
([w13,w71,w1,w2,w3,w4,w68],0x1000000000000020002000002),
([w13,w0,w1,w2,w77,w4,w68],0x10000000000000500018005000),
([w0,w1,w2,w3,w87,w4,w68],0x1000000000000000000000),
([w0,w1,w2,w3,w88,w4,w68],0x100000000000000001001000),
([w15,w69,w1,w2,w3,w4,w68],0x1000000000000030000300003),
([w72,w15,w1,w2,w3,w4,w68],0x1000000000001000000010001),
([w15,w0,w1,w2,w77,w4,w68],0x10000000000000500000000),
([w89,w0,w1,w2,w3,w4,w68],0x10000000000000000000001),
([w69,w71,w1,w2,w3,w4,w68],0x1000000000000300003000003),
([w69,w0,w1,w2,w3,w81,w68],0x10000000000005000019050000),
([w0,w1,w2,w90,w3,w4,w68],0x1000000000000000000000),
([w0,w1,w2,w3,w4,w91,w68],0x100000000000000001010000),
([w72,w70,w1,w2,w3,w4,w68],0x1000000000001000000100001),
([w70,w0,w1,w2,w3,w81,w68],0x10000000000005000000000),
([w0,w1,w2,w92,w3,w4,w68],0x100000000000000000010100),
([w0,w1,w2,w3,w93,w4,w68],0x100000000000000000101000),
([w94,w0,w1,w2,w3,w4,w68],0x1000000000000000000000),
([w0,w1,w2,w95,w3,w4,w68],0x100000000000000000005100),
([w96,w0,w1,w2,w3,w4,w68],0x1000000000000000000000),
([w0,w1,w2,w73,w74,w68],0x10210021000000000000),
([w0,w1,w2,w73,w77,w4,w68],0x10003018003000000000000000),
([w80,w0,w1,w2,w73,w4,w68],0x10000000000000000020000),
([w0,w1,w2,w73,w3,w81,w68],0x10002019020000000000000000),
([w84,w0,w1,w2,w73,w3,w68],0x10000000000000000020000),
([w0,w1,w2,w3,w4,w97,w68],0x1000000100000000000510000),
([w98,w1,w2,w3,w4,w68],0x103100000003490000000),
([w0,w99,w2,w3,w4,w68],0x1000000000000000),
([w0,w1,w2,w73,w3,w4,w68],0x10002000000000000000000),
([w0,w1,w2,w3,w4,w100,w68],0x1000000000000000000000),
([w75,w76,w0,w1,w2,w68],0x10000000020020003030231),
([w75,w0,w1,w2,w3,w81,w68],0x10000000000000000000001),
([w101,w1,w2,w3,w4,w68],0x10021000024a000000000),
([w0,w1,w102,w3,w4,w68],0x1000000000000000),
([w0,w1,w2,w3,w103,w4,w68],0x1000000000000000000000),
([w76,w0,w1,w2,w77,w4,w68],0x10000000000000000000001),
([w1,w2,w77,w3,w104,w4,w68],0x1000018000001000000000000),
([w105,w0,w1,w2,w3,w4,w68],0x1000000000000000000000),
([w105,w1,w2,w77,w3,w4,w68],0x1001800000000000000000500),
([w105,w1,w2,w3,w4,w68],0x1000000000000000),
([w106,w0,w1,w2,w3,w4,w68],0x1000000000000000000000),
([w107,w1,w2,w3,w4,w68],0x1004000024b000000000),
([w0,w108,w2,w3,w4,w68],0x1002000024c000000000),
([w0,w1,w109,w3,w4,w68],0x1000000000000000),
([w0,w1,w2,w3,w110,w4,w68],0x1000000000000000000000),
([w0,w1,w2,w3,w110,w68],0x1004000024d000000000),
([w111,w0,w1,w2,w3,w68],0x1000000000000000),
([w0,w1,w2,w77,w3,w4,w68],0x10018000000000000000005100),
([w0,w1,w2,w3,w112,w4,w68],0x100000000000000000051000),
([w79,w80,w0,w1,w2,w4],0x10000000000000001824),
([w0,w1,w2,w113,w3,w4,w68],0x1000000000000000000000),
([w1,w2,w3,w81,w4,w114,w68],0x1001900010000000000000000),
([w115,w0,w1,w2,w3,w4,w68],0x1000000000000000000000),
([w115,w1,w2,w3,w81,w4,w68],0x1019000000000000000005000),
([w115,w1,w2,w3,w4,w68],0x1000000000000000),
([w116,w0,w1,w2,w3,w4,w68],0x1000000000000000000000),
([w117,w1,w2,w3,w4,w68],0x104000000034e0000000),
([w0,w118,w2,w3,w4,w68],0x1000000000000000),
([w0,w1,w119,w3,w4,w68],0x103000000034f0000000),
([w0,w1,w2,w120,w3,w4,w68],0x1000000000000000000000),
([w0,w1,w2,w120,w4,w68],0x10400000003580000000),
([w121,w0,w1,w2,w4,w68],0x1000000000000000),
([w0,w1,w2,w122,w3,w4,w68],0x100000000000000000005100),
([w0,w1,w2,w3,w81,w4,w68],0x10190000000000000000051000),
([w83,w84,w0,w1,w2,w3],0x10000000000000001934),
([w0,w1,w2,w123,w3,w4,w68],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
noncomputable def b4_D5 : List StD := ([
([w124,w0,w1,w2,w3,w4],0x1000000000000000),
([w105,w1,w2,w3,w4,w68],0x1000000000000000),
([w72,w1,w2,w3,w88,w4],0x1000000000000000),
([w15,w1,w2,w92,w4,w68],0x1000000000000000),
([w115,w1,w2,w3,w4,w68],0x1000000000000000),
([w72,w1,w2,w3,w4,w91],0x1000000000000000),
([w70,w1,w2,w3,w93,w68],0x1000000000000000),
([w125,w1,w2,w3,w4,w68],0x1000000000000000),
([w126,w0,w1,w2,w73,w68],0x1000000000000000),
([w126,w0,w1,w2,w68],0x1000000000048),
([w0,w1,w2,w73,w97,w68],0x1000000000000000),
([w127,w1,w2,w3,w4,w68],0x1000000000000000),
([w98,w1,w2,w3,w81,w68],0x1000000000000000),
([w101,w1,w2,w77,w4,w68],0x1000000000000000),
([w128,w1,w2,w3,w4,w68],0x1000000000000000),
([w129,w1,w2,w3,w4,w68],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
def b4_D4 : List StD := []
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := by intro s h; cases h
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
set_option maxHeartbeats 0 in
theorem b4_C6x1 : levelOK true b4_T b4_t 5 (b4_D5.map Prod.fst) ((b4_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C6x2 : levelOK true b4_T b4_t 5 (b4_D5.map Prod.fst) ((b4_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C6x3 : levelOK true b4_T b4_t 5 (b4_D5.map Prod.fst) ((b4_D6.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C6x4 : levelOK true b4_T b4_t 5 (b4_D5.map Prod.fst) ((b4_D6.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 16 b4_D6 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  · exact b4_C6x1
  · exact b4_C6x2
  · exact b4_C6x3
  · exact b4_C6x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C7x0 : levelOK true b4_T b4_t 6 (b4_D6.map Prod.fst) ((b4_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C7x1 : levelOK true b4_T b4_t 6 (b4_D6.map Prod.fst) ((b4_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I7 : LevelN true b4_T 7 b4_D7 := levelStep b4_B b4_W b4_I6 (chunks 16 b4_D7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C7x0
  · exact b4_C7x1
  ))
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
def b5_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
def b5_Z : List SliceD := []
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  intro s h; cases h
def b5_C : List (Nat × List (Nat × Nat × Nat)) := []
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],[(1,0x200800002008000020080000200800),(2,0xc4c08000c4c08000c4c08000c4c0800),(4,0x30207000302070003020700030207000),(8,0x1000f8001000f8001000f8001000f800),(16,0x4ec000004ec000004ec000004ec0000)])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_P : List Nat := []
noncomputable def b5_D5 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
def b5_D4 : List StD := []
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := by intro s h; cases h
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
def b6_T : Nat := 0xfff8fcf8ffc80000fff8fcf8ffc80000
def b6_R : List Nat := [0, 1, 2, 3, 4, 5]
def b6_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,18,22),(3,16,24),(4,3,19),(5,3,35)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0x5555555555555555,6,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b6_B b5_B b5_L (by decide +kernel)
theorem b6_S1 : SliceN true b6_R b6_T (0xa0a0a0a0a0a0a0a,4,[3, 5, 1, 4]) := mkSlice (w:=1) b6_B b3_B b3_L (by decide +kernel)
theorem b6_S2 : SliceN true b6_R b6_T (0xaa00aa00aa00aa,4,[2, 4, 1, 5]) := mkSlice (w:=1) b6_B b3_B b3_L (by decide +kernel)
theorem b6_S3 : SliceN true b6_R b6_T (0xf0f0f0f00000000,4,[0, 4, 3, 1]) := mkSlice (w:=32) b6_B b3_B b3_L (by decide +kernel)
theorem b6_S4 : SliceN true b6_R b6_T (0xff000000ff0000,4,[0, 5, 2, 1]) := mkSlice (w:=16) b6_B b3_B b3_L (by decide +kernel)
def b6_Z : List SliceD := [(0x5555555555555555,6,[1, 2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,4,[3, 5, 1, 4]),(0xaa00aa00aa00aa,4,[2, 4, 1, 5]),(0xf0f0f0f00000000,4,[0, 4, 3, 1]),(0xff000000ff0000,4,[0, 5, 2, 1])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,b6_S1,b6_S2,b6_S3,b6_S4,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(4,[]),(3,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],[(1,0x80008000800000008000800080000),(2,0x80c0800c8000000080c0800c80000),(4,0x703070004000000070307000400000),(8,0x7000400370000000700040037000000),(16,0x3000000ffc8000003000000ffc80000),(32,0x30fcf8000000000030fcf800000000)])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_P : List Nat := [405,0,1,4,3,2]
noncomputable def b6_D7 : List StD := ([
([w0,w1,w2,w3,w4,w68],0x1045106410504035103610410510610310202021021021)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D6 : List StD := ([
([w8,w1,w2,w3,w4,w68],0x1000000000000060302),
([w1,w2,w10,w3,w4,w68],0x10000006040002000031031),
([w1,w2,w3,w14,w4,w68],0x10000050200030000310610),
([w0,w1,w2,w18,w3,w4,w68],0x1000041000000000003000023010),
([w19,w0,w1,w2,w3,w4,w68],0x1000000000030000000000023),
([w0,w1,w2,w3,w22,w4,w68],0x1000510000000000060000230100),
([w23,w0,w1,w2,w3,w4,w68],0x1000000000600000000000023),
([w0,w130,w1,w2,w3,w4,w68],0x1000000005000410000000000),
([w131,w0,w1,w2,w3,w4,w68],0x1000000005000000000000023),
([w0,w132,w1,w2,w3,w4,w68],0x1000000040000051000000000),
([w133,w0,w1,w2,w3,w4,w68],0x1000000040000000000000023),
([w0,w1,w2,w3,w26,w4,w68],0x1000000000030000000023000),
([w134,w0,w1,w2,w3,w4,w68],0x1000003000000000004100000),
([w80,w0,w1,w2,w3,w4,w68],0x1006000000000000000510000),
([w0,w1,w2,w3,w81,w4,w68],0x10400000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D5 : List StD := ([
([w1,w10,w18,w3,w4,w68],0x1000010000002000001),
([w135,w1,w2,w3,w4,w68],0x1000000000010001020),
([w1,w2,w14,w22,w4,w68],0x1000100020000000010),
([w41,w1,w2,w3,w4,w68],0x1000000000100002010),
([w0,w1,w2,w136,w3,w4],0x10000000000000010),
([w0,w1,w2,w3,w137,w68],0x10000000000000100),
([w138,w0,w1,w2,w3,w4],0x1000000000000000),
([w139,w0,w1,w2,w3,w68],0x1000000000000000),
([w0,w1,w2,w140,w3,w4],0x1000000000000000),
([w0,w1,w2,w113,w3,w68],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D4 : List StD := ([
([w135,w18,w3,w4,w68],0x1000010000010),
([w1,w10,w136,w3,w4],0x100000000001),
([w1,w2,w141,w4,w68],0x100000000001),
([w41,w2,w22,w4,w68],0x1000100000001),
([w1,w2,w14,w137,w68],0x100000000010),
([w1,w142,w3,w4,w68],0x100000000010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D3 : List StD := ([
([w18,w141,w4,w68],0x10000100),
([w135,w136,w3,w4],0x10000010),
([w142,w22,w4,w68],0x10001000),
([w41,w2,w137,w68],0x10000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
noncomputable def b6_D2 : List StD := ([
([w136,w141,w4],0x1000),
([w142,w137,w68],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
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
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 16 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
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
theorem b6_L : LowN true b6_R b6_T 8 := lowSearch b6_B b6_I7 (by decide +kernel)
def b7_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
def b7_Z : List SliceD := []
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  intro s h; cases h
def b7_C : List (Nat × List (Nat × Nat × Nat)) := []
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[(12,10),(11,25),(11,7),(12,20)],[],[(1,0x200800002008000020080000200800),(2,0xc4c08000c4c08000c4c08000c4c0800),(4,0x30207000302070003020700030207000),(8,0x1000f8001000f8001000f8001000f800),(16,0x4ec000004ec000004ec000004ec0000)])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_P : List Nat := [405,348,349,350,351]
noncomputable def b7_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
noncomputable def b7_D5 : List StD := ([
([w5,w0,w1,w2,w3,w4],0x100000000001000100),
([w0,w1,w6,w2,w3,w4],0x100001000000000001),
([w7,w0,w1,w2,w3,w4],0x10000000000100000),
([w8,w0,w1,w2,w3,w4],0x10000000000100000),
([w9,w0,w1,w2,w3,w4],0x100000000010000010),
([w0,w1,w2,w10,w3,w4],0x100010000000000010),
([w11,w0,w1,w2,w3,w4],0x10000000001000000),
([w12,w0,w1,w2,w3,w4],0x10000000001000000),
([w13,w0,w1,w2,w3,w4],0x100000000100010000),
([w0,w1,w2,w3,w14,w4],0x100000100000000100),
([w15,w0,w1,w2,w3,w4],0x10000000010000000),
([w16,w0,w1,w2,w3,w4],0x10000000010000000),
([w69,w0,w1,w2,w3,w4],0x100000001000001000),
([w0,w1,w2,w3,w4,w143],0x100000001000001000),
([w70,w0,w1,w2,w3,w4],0x10000000100000000),
([w144,w0,w1,w2,w3,w4],0x10000000100000000),
([w0,w17,w1,w2,w3,w4],0x100000020000000001),
([w0,w1,w2,w18,w3,w4],0x10010100000002000100),
([w19,w0,w1,w2,w3,w4],0x10000001000000000),
([w20,w0,w1,w2,w3,w4],0x10000001000000000),
([w0,w21,w1,w2,w3,w4],0x10000010000000000),
([w0,w1,w2,w3,w22,w4],0x10000000001000000),
([w23,w0,w1,w2,w3,w4],0x1000001000000001001),
([w24,w0,w1,w2,w3,w4],0x1000001000000100001),
([w0,w130,w1,w2,w3,w4],0x10000300001010000001),
([w0,w1,w2,w3,w4,w145],0x100000000300010000),
([w146,w0,w1,w2,w3,w4],0x10000100000000000),
([w131,w0,w1,w2,w3,w4],0x10000100000000000),
([w0,w1,w25,w2,w3,w4],0x10004010000001000010),
([w0,w1,w2,w3,w26,w4],0x100000040000001000),
([w27,w0,w1,w2,w3,w4],0x10001000000000000),
([w28,w0,w1,w2,w3,w4],0x10001000000000000),
([w0,w1,w147,w2,w3,w4],0x10010000000000000),
([w0,w1,w2,w3,w4,w148],0x10000010000000000),
([w149,w0,w1,w2,w3,w4],0x1001000000000000101),
([w134,w0,w1,w2,w3,w4],0x1001000000000010001),
([w0,w1,w2,w73,w3,w4],0x105000000000000100),
([w0,w1,w2,w3,w4,w74],0x10005010001000010000),
([w75,w0,w1,w2,w3,w4],0x10100000000000000),
([w76,w0,w1,w2,w3,w4],0x10100000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
noncomputable def b7_D4 : List StD := ([
([w0,w1,w150,w3,w4],0x100000000001),
([w151,w0,w1,w3,w4],0x10000000000),
([w5,w6,w2,w3,w4],0x10000100000101),
([w0,w1,w152,w2,w3],0x100000000001),
([w153,w0,w1,w2,w3],0x10000000000),
([w7,w8,w2,w3,w4],0x100000000001),
([w0,w154,w2,w3,w4],0x100000000010),
([w155,w0,w2,w3,w4],0x10000000000),
([w9,w1,w10,w3,w4],0x10001000000101),
([w0,w1,w2,w156,w4],0x100000000010),
([w157,w0,w1,w2,w4],0x10000000000),
([w11,w12,w1,w3,w4],0x100000000001),
([w0,w1,w2,w3,w158],0x100000000100),
([w159,w0,w1,w2,w3],0x10000000000),
([w13,w1,w2,w14,w4],0x10001000010100),
([w0,w1,w43,w3,w4],0x100000000100),
([w44,w0,w1,w3,w4],0x10000000000),
([w15,w16,w1,w2,w4],0x100000000001),
([w0,w1,w2,w160,w4],0x100000001000),
([w161,w0,w1,w2,w4],0x10000000000),
([w69,w1,w2,w3,w143],0x10000100010100),
([w0,w162,w2,w3,w4],0x100000001000),
([w163,w0,w2,w3,w4],0x10000000000),
([w70,w144,w1,w2,w3],0x100000000001),
([w1,w164,w2,w3,w4],0x100000000020),
([w165,w1,w2,w3,w4],0x10000000000),
([w166,w1,w2,w3,w4],0x10000000000),
([w167,w1,w2,w3,w4],0x10000000000),
([w0,w1,w2,w168,w4],0x10000000000),
([w169,w0,w1,w2,w4],0x10000000000),
([w0,w1,w2,w170,w3],0x10000000000),
([w171,w0,w1,w2,w3],0x10000000000),
([w19,w20,w0,w3,w4],0x100000000002),
([w0,w21,w2,w22,w4],0x100000100000),
([w172,w1,w2,w3,w4],0x10000000000),
([w173,w1,w2,w3,w4],0x10000000000),
([w0,w1,w174,w3,w4],0x10000000000),
([w0,w1,w175,w3,w4],0x10000000000),
([w23,w24,w0,w2,w4],0x100000000001),
([w176,w1,w2,w3,w4],0x10000000000),
([w177,w1,w2,w3,w4],0x10000000000),
([w0,w1,w2,w3,w178],0x10000000000),
([w0,w1,w179,w2,w3],0x10000000000),
([w1,w180,w2,w3,w4],0x10000000000),
([w181,w1,w2,w3,w4],0x10000000000),
([w0,w1,w182,w3,w4],0x10000000000),
([w183,w0,w1,w3,w4],0x10000000000),
([w0,w1,w2,w184,w4],0x10000000000),
([w185,w0,w1,w2,w4],0x10000000000),
([w186,w1,w2,w3,w4],0x100003000000),
([w187,w1,w2,w3,w4],0x10000000000),
([w146,w131,w0,w2,w3],0x100000000003),
([w1,w2,w57,w3,w4],0x10000000000),
([w58,w1,w2,w3,w4],0x10000000000),
([w0,w2,w59,w3,w4],0x10000000000),
([w60,w0,w2,w3,w4],0x10000000000),
([w0,w1,w2,w3,w188],0x10000000000),
([w189,w0,w1,w2,w3],0x10000000000),
([w61,w1,w2,w3,w4],0x100040000000),
([w62,w1,w2,w3,w4],0x10000000000),
([w27,w28,w0,w1,w4],0x100000000004),
([w0,w1,w147,w3,w148],0x100100000000),
([w190,w1,w2,w3,w4],0x10000000000),
([w191,w1,w2,w3,w4],0x10000000000),
([w0,w192,w2,w3,w4],0x10000000000),
([w0,w193,w2,w3,w4],0x10000000000),
([w149,w134,w0,w1,w3],0x100000000001),
([w194,w1,w2,w3,w4],0x10000000000),
([w195,w1,w2,w3,w4],0x10000000000),
([w0,w1,w2,w196,w4],0x10000000000),
([w0,w1,w197,w2,w4],0x10000000000),
([w1,w2,w3,w198,w4],0x100500000000),
([w94,w1,w2,w3,w4],0x10000000000),
([w199,w1,w2,w3,w4],0x10000000000),
([w200,w1,w2,w3,w4],0x10000000000),
([w0,w201,w2,w3,w4],0x10000000000),
([w202,w0,w2,w3,w4],0x10000000000),
([w0,w1,w203,w3,w4],0x10000000000),
([w204,w0,w1,w3,w4],0x10000000000),
([w75,w76,w0,w1,w2],0x100000000005)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
noncomputable def b7_D3 : List StD := ([
([w6,w150,w3,w4],0x10000100),
([w65,w2,w3,w4],0x1000000),
([w5,w152,w2,w3],0x10000010),
([w154,w10,w3,w4],0x10001000),
([w66,w1,w3,w4],0x1000000),
([w9,w1,w156,w4],0x10000001),
([w1,w2,w14,w158],0x10001000),
([w205,w1,w2,w4],0x1000000),
([w13,w1,w43,w4],0x10000100),
([w1,w2,w160,w143],0x10000100),
([w206,w1,w2,w3],0x1000000),
([w69,w162,w2,w3],0x10000100),
([w207,w0,w2,w4],0x1000000),
([w208,w0,w1,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
noncomputable def b7_D2 : List StD := ([
([w152,w150,w3],0x1000),
([w154,w156,w4],0x1000),
([w1,w43,w158],0x1000),
([w162,w2,w160],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
def b7_D1 : List StD := []
theorem b7_I1 : LevelN true b7_T 1 b7_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C2x0 : levelOK true b7_T b7_t 1 (b7_D1.map Prod.fst) ((b7_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I2 : LevelN true b7_T 2 b7_D2 := levelStep b7_B b7_W b7_I1 (chunks 16 b7_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C3x0 : levelOK true b7_T b7_t 2 (b7_D2.map Prod.fst) ((b7_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := levelStep b7_B b7_W b7_I2 (chunks 16 b7_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C3x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C4x0 : levelOK true b7_T b7_t 3 (b7_D3.map Prod.fst) ((b7_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C4x1 : levelOK true b7_T b7_t 3 (b7_D3.map Prod.fst) ((b7_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C4x2 : levelOK true b7_T b7_t 3 (b7_D3.map Prod.fst) ((b7_D4.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C4x3 : levelOK true b7_T b7_t 3 (b7_D3.map Prod.fst) ((b7_D4.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C4x4 : levelOK true b7_T b7_t 3 (b7_D3.map Prod.fst) ((b7_D4.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 16 b7_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  · exact b7_C4x1
  · exact b7_C4x2
  · exact b7_C4x3
  · exact b7_C4x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C5x0 : levelOK true b7_T b7_t 4 (b7_D4.map Prod.fst) ((b7_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C5x1 : levelOK true b7_T b7_t 4 (b7_D4.map Prod.fst) ((b7_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C5x2 : levelOK true b7_T b7_t 4 (b7_D4.map Prod.fst) ((b7_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 16 b7_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  · exact b7_C5x1
  · exact b7_C5x2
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
def b8_T : Nat := 0xffffea00c080c000ffffea00c080c000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,22,23),(1,12,14),(2,10,14),(3,6,14),(4,7,23),(5,9,41)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xcccccccccccccccc,7,[0, 2, 5, 4, 3]) := mkSlice (w:=2) b8_B b7_B b7_L (by decide +kernel)
def b8_Z : List SliceD := [(0xcccccccccccccccc,7,[0, 2, 5, 4, 3])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],[(1,0x2a000080000000002a0000800000),(2,0x4000c080c00000004000c080c000),(4,0x4000c080c00000004000c080c000),(8,0xea004000c0000000ea004000c000),(16,0x15ff00000080000015ff000000800000),(32,0x3f7f2a00000000003f7f2a0000000000)])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_P : List Nat := [0]
noncomputable def b8_D7 : List StD := ([
([w0,w1,w2,w3,w4,w68],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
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
theorem b8_L : LowN true b8_R b8_T 8 := lowSearch b8_B b8_I7 (by decide +kernel)
def b9_T : Nat := 0xfffffe80fffffe80fffffe80fffffe80
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) b9_B b1_B b1_L (by decide +kernel)
def b9_Z : List SliceD := [(0xffff,6,[0, 1, 2, 3])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[(1,0x280000002800000028000000280),(2,0x480000004800000048000000480),(4,0x1080000010800000108000001080),(8,0x7e0000007e0000007e0000007e00),(16,0x17f0000017f0000017f0000017f0000)])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_P : List Nat := [0]
noncomputable def b9_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P 900 p.2 [])
def b9_D5 : List StD := []
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_C6x0 : levelOK true b9_T b9_t 5 (b9_D5.map Prod.fst) ((b9_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN true b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 16 b9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  ))
theorem b9_L : LowN true b9_R b9_T 7 := lowSearch b9_B b9_I6 (by decide +kernel)
def b10_T : Nat := 0xfffffac0fffffac0fffffac0fffffac0
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
def b10_Z : List SliceD := []
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  intro s h; cases h
def b10_C : List (Nat × List (Nat × Nat × Nat)) := []
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],[(1,0xa0000000a0000000a0000000a00),(2,0xc0000000c0000000c0000000c0),(4,0x50c0000050c0000050c0000050c0),(8,0x3a0000003a0000003a0000003a00),(16,0x53f0000053f0000053f0000053f0000)])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_P : List Nat := []
noncomputable def b10_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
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
def b11_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
def b11_Z : List SliceD := []
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  intro s h; cases h
def b11_C : List (Nat × List (Nat × Nat × Nat)) := []
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],[(1,0x2000000020000000200000002000000),(2,0x4cc000004cc000004cc000004cc0000),(4,0x1000f0001000f0001000f0001000f000),(8,0x3200f0003200f0003200f0003200f000),(16,0xecc00000ecc00000ecc00000ecc0000)])
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_P : List Nat := []
noncomputable def b11_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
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
def b12_T : Nat := 0xffa0c080ffa0c080ffa0c080ffa0c080
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,5,21)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
def b12_Z : List SliceD := []
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  intro s h; cases h
def b12_C : List (Nat × List (Nat × Nat × Nat)) := []
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],[(1,0xa0008000a0008000a0008000a00080),(2,0xc0800000c0800000c0800000c080),(4,0xa0c08000a0c08000a0c08000a0c080),(8,0x5f0040005f0040005f0040005f004000),(16,0x3f2000003f2000003f2000003f200000)])
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_P : List Nat := []
noncomputable def b12_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
def b12_D3 : List StD := []
theorem b12_I3 : LevelN true b12_T 3 b12_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C4x0 : levelOK true b12_T b12_t 3 (b12_D3.map Prod.fst) ((b12_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I4 : LevelN true b12_T 4 b12_D4 := levelStep b12_B b12_W b12_I3 (chunks 16 b12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C4x0
  ))
theorem b12_L : LowN true b12_R b12_T 5 := lowSearch b12_B b12_I4 (by decide +kernel)
def b13_T : Nat := 0xeac8e000eac8e000eac8e000eac8e000
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0xaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) b13_B b3_B b3_L (by decide +kernel)
theorem b13_S1 : SliceN true b13_R b13_T (0xcccccccc,4,[0, 3, 2, 4]) := mkSlice (w:=2) b13_B b3_B b3_L (by decide +kernel)
theorem b13_S2 : SliceN true b13_R b13_T (0xf0f0f0f0,4,[0, 4, 1, 3]) := mkSlice (w:=4) b13_B b3_B b3_L (by decide +kernel)
theorem b13_S3 : SliceN true b13_R b13_T (0xff00ff00,4,[1, 4, 0, 2]) := mkSlice (w:=8) b13_B b3_B b3_L (by decide +kernel)
theorem b13_S4 : SliceN true b13_R b13_T (0xffff0000,4,[2, 3, 0, 1]) := mkSlice (w:=16) b13_B b3_B b3_L (by decide +kernel)
def b13_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 3, 4]),(0xcccccccc,4,[0, 3, 2, 4]),(0xf0f0f0f0,4,[0, 4, 1, 3]),(0xff00ff00,4,[1, 4, 0, 2]),(0xffff0000,4,[2, 3, 0, 1])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,b13_S3,b13_S4,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],[(1,0x2a0820002a0820002a0820002a082000),(2,0x40c8400040c8400040c8400040c84000),(4,0x4040e0004040e0004040e0004040e000),(8,0x2200e0002200e0002200e0002200e000),(16,0xac800000ac800000ac800000ac80000)])
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_P : List Nat := [405,0,1,2,3,4]
noncomputable def b13_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x10561046104510361035103410261025102410231)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
noncomputable def b13_D5 : List StD := ([
([w5,w0,w1,w2,w3,w4],0x10000000000200000),
([w9,w0,w1,w2,w3,w4],0x10000000002000000),
([w13,w0,w1,w2,w3,w4],0x1000000002000000310),
([w69,w0,w1,w2,w3,w4],0x1000000020000004100),
([w0,w17,w1,w2,w3,w4],0x1000000300000000021),
([w0,w21,w1,w2,w3,w4],0x10000030000000000),
([w0,w130,w1,w2,w3,w4],0x1000030000510000000),
([w0,w1,w25,w2,w3,w4],0x1000406100000000000),
([w0,w1,w147,w2,w3,w4],0x10040000000000000),
([w0,w1,w2,w73,w3,w4],0x10500000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
noncomputable def b13_D4 : List StD := ([
([w38,w0,w2,w3,w4],0x10000000000),
([w209,w0,w1,w3,w4],0x10000000000),
([w165,w1,w2,w3,w4],0x10000000000),
([w185,w0,w1,w2,w4],0x10000000000),
([w189,w0,w1,w2,w3],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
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
def b14_T : Nat := 0xfefefc00fefefc00fefefc00fefefc00
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0x33333333,4,[0, 3, 2, 4]) := mkSlice (w:=0) b14_B b3_B b3_L (by decide +kernel)
def b14_Z : List SliceD := [(0x33333333,4,[0, 3, 2, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],[(1,0x2020000020200000202000002020000),(2,0x4040c0004040c0004040c0004040c00),(4,0x10103000101030001010300010103000),(8,0xfc000000fc000000fc000000fc00),(16,0x2fe000002fe000002fe000002fe0000)])
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_P : List Nat := [0]
noncomputable def b14_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x100000010000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
def b14_D3 : List StD := []
theorem b14_I3 : LevelN true b14_T 3 b14_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C4x0 : levelOK true b14_T b14_t 3 (b14_D3.map Prod.fst) ((b14_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := levelStep b14_B b14_W b14_I3 (chunks 16 b14_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C4x0
  ))
theorem b14_L : LowN true b14_R b14_T 5 := lowSearch b14_B b14_I4 (by decide +kernel)
def b15_T : Nat := 0xfefafc00fefafc00fefafc00fefafc00
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
def b15_Z : List SliceD := []
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  intro s h; cases h
def b15_C : List (Nat × List (Nat × Nat × Nat)) := []
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],[(1,0x20a0000020a0000020a0000020a0000),(2,0x4000c0004000c0004000c0004000c00),(4,0x10503000105030001050300010503000),(8,0x400fc000400fc000400fc000400fc00),(16,0x2fa000002fa000002fa000002fa0000)])
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_P : List Nat := []
noncomputable def b15_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P 900 p.2 [])
def b15_D3 : List StD := []
theorem b15_I3 : LevelN true b15_T 3 b15_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C4x0 : levelOK true b15_T b15_t 3 (b15_D3.map Prod.fst) ((b15_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := levelStep b15_B b15_W b15_I3 (chunks 16 b15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C4x0
  ))
theorem b15_L : LowN true b15_R b15_T 5 := lowSearch b15_B b15_I4 (by decide +kernel)
def b16_T : Nat := 0xffaaa8a8f888a888fca8a8a8f8888888
def b16_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,5,37),(6,13,77)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0x33333333333333333333333333333333,9,[6, 0, 3, 4, 5, 2]) := mkSlice (w:=0) b16_B b4_B b4_L (by decide +kernel)
theorem b16_S1 : SliceN true b16_R b16_T (0xffff0000ffff0000ffff0000ffff0000,8,[6, 5, 1, 2, 3, 0]) := mkSlice (w:=16) b16_B b6_B b6_L (by decide +kernel)
theorem b16_S2 : SliceN true b16_R b16_T (0xffffffffffffffff,8,[5, 3, 4, 2, 1, 0]) := mkSlice (w:=0) b16_B b8_B b8_L (by decide +kernel)
theorem b16_S3 : SliceN true b16_R b16_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[4, 5, 6, 2, 1]) := mkSlice (w:=9) b16_B b9_B b9_L (by decide +kernel)
theorem b16_S4 : SliceN true b16_R b16_T (0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[3, 6, 5, 2, 1]) := mkSlice (w:=17) b16_B b10_B b10_L (by decide +kernel)
theorem b16_S5 : SliceN true b16_R b16_T (0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 4, 5, 2, 1]) := mkSlice (w:=65) b16_B b10_B b10_L (by decide +kernel)
theorem b16_S6 : SliceN true b16_R b16_T (0x30303030303030303030303030303030,5,[6, 4, 5, 0, 3]) := mkSlice (w:=4) b16_B b11_B b11_L (by decide +kernel)
theorem b16_S7 : SliceN true b16_R b16_T (0x33333333000000003333333300000000,5,[3, 6, 4, 0, 2]) := mkSlice (w:=32) b16_B b12_B b12_L (by decide +kernel)
theorem b16_S8 : SliceN true b16_R b16_T (0x33333333333333330000000000000000,7,[0, 3, 4, 5, 2]) := mkSlice (w:=64) b16_B b13_B b13_L (by decide +kernel)
theorem b16_S9 : SliceN true b16_R b16_T (0xf0f00000f0f00000f0f00000f0f0000,5,[3, 6, 5, 0, 1]) := mkSlice (w:=16) b16_B b12_B b12_L (by decide +kernel)
theorem b16_S10 : SliceN true b16_R b16_T (0xf0f0f0f000000000f0f0f0f00000000,5,[3, 6, 4, 0, 1]) := mkSlice (w:=32) b16_B b12_B b12_L (by decide +kernel)
theorem b16_S11 : SliceN true b16_R b16_T (0xf0f0f0f000000000f0f0f0f0,5,[6, 1, 4, 3, 0]) := mkSlice (w:=4) b16_B b11_B b11_L (by decide +kernel)
theorem b16_S12 : SliceN true b16_R b16_T (0xff000000ff000000ff000000ff000000,5,[0, 6, 5, 1, 2]) := mkSlice (w:=24) b16_B b10_B b10_L (by decide +kernel)
theorem b16_S13 : SliceN true b16_R b16_T (0xff00ff0000000000ff00ff00,5,[6, 1, 4, 2, 0]) := mkSlice (w:=8) b16_B b11_B b11_L (by decide +kernel)
theorem b16_S14 : SliceN true b16_R b16_T (0xff00ff0000000000ff00ff0000000000,5,[6, 1, 2, 0, 4]) := mkSlice (w:=40) b16_B b14_B b14_L (by decide +kernel)
theorem b16_S15 : SliceN true b16_R b16_T (0xff00ff00ff00ff000000000000000000,5,[1, 5, 2, 4, 0]) := mkSlice (w:=72) b16_B b15_B b15_L (by decide +kernel)
theorem b16_S16 : SliceN true b16_R b16_T (0xffff0000ffff00000000000000000000,5,[1, 2, 5, 3, 0]) := mkSlice (w:=80) b16_B b15_B b15_L (by decide +kernel)
def b16_Z : List SliceD := [(0x33333333333333333333333333333333,9,[6, 0, 3, 4, 5, 2]),(0xffff0000ffff0000ffff0000ffff0000,8,[6, 5, 1, 2, 3, 0]),(0xffffffffffffffff,8,[5, 3, 4, 2, 1, 0]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[4, 5, 6, 2, 1]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[3, 6, 5, 2, 1]),(0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 4, 5, 2, 1]),(0x30303030303030303030303030303030,5,[6, 4, 5, 0, 3]),(0x33333333000000003333333300000000,5,[3, 6, 4, 0, 2]),(0x33333333333333330000000000000000,7,[0, 3, 4, 5, 2]),(0xf0f00000f0f00000f0f00000f0f0000,5,[3, 6, 5, 0, 1]),(0xf0f0f0f000000000f0f0f0f00000000,5,[3, 6, 4, 0, 1]),(0xf0f0f0f000000000f0f0f0f0,5,[6, 1, 4, 3, 0]),(0xff000000ff000000ff000000ff000000,5,[0, 6, 5, 1, 2]),(0xff00ff0000000000ff00ff00,5,[6, 1, 4, 2, 0]),(0xff00ff0000000000ff00ff0000000000,5,[6, 1, 2, 0, 4]),(0xff00ff00ff00ff000000000000000000,5,[1, 5, 2, 4, 0]),(0xffff0000ffff00000000000000000000,5,[1, 2, 5, 3, 0])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,b16_S1,b16_S2,b16_S3,b16_S4,b16_S5,b16_S6,b16_S7,b16_S8,b16_S9,b16_S10,b16_S11,b16_S12,b16_S13,b16_S14,b16_S15,b16_S16,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(8,[]),(0,[(0,1,5)]),(9,[]),(10,[]),(2,[(0,3,5)]),(8,[(0,0,4)]),(0,[(2,1,5)]),(6,[]),(1,[(3,3,5)]),(11,[]),(2,[(3,3,5)]),(8,[(2,0,4)]),(0,[(0,1,3)]),(4,[]),(2,[(0,2,5)]),(8,[(0,0,2)]),(0,[(0,1,4)]),(1,[(0,1,5)]),(2,[(0,0,5)]),(8,[(0,0,3)]),(0,[(2,1,4)]),(1,[(3,1,5)]),(2,[(3,0,5)]),(8,[(2,0,3)]),(0,[(0,2,5)]),(2,[(0,1,3)]),(8,[(0,1,4)]),(0,[(2,2,5)]),(1,[(3,3,4)]),(2,[(2,1,3)]),(8,[(2,1,4)]),(0,[(0,3,5)]),(3,[(0,0,3)]),(2,[(0,2,3)]),(8,[(0,2,4)]),(0,[(2,3,5)]),(3,[(2,0,3)]),(2,[(2,2,3)]),(8,[(2,2,4)]),(0,[(0,4,5)]),(3,[(0,1,3)]),(2,[(0,0,3)]),(8,[(0,3,4)]),(13,[]),(0,[(1,4,5)]),(3,[(1,1,3)]),(1,[(1,1,3)]),(2,[(1,0,3)]),(8,[(1,3,4)]),(14,[]),(0,[(3,4,5)]),(3,[(3,1,3)]),(2,[(3,0,3)]),(8,[(3,3,4)]),(0,[(2,4,5)]),(3,[(2,1,3)]),(1,[(2,1,3)]),(2,[(2,0,3)]),(8,[(2,3,4)]),(0,[(0,2,3)]),(12,[]),(2,[(0,1,2)]),(8,[(0,1,2)]),(0,[(0,2,4)]),(1,[(0,1,4)]),(2,[(0,0,1)]),(8,[(0,1,3)]),(0,[(2,2,4)]),(1,[(3,1,4)]),(2,[(3,0,1)]),(8,[(2,1,3)]),(0,[(0,3,4)]),(3,[(0,0,1)]),(2,[(0,0,2)]),(8,[(0,2,3)]),(3,[(2,0,1)]),(0,[(2,3,4)]),(2,[(3,0,2)]),(8,[(2,2,3)]),(0,[(0,1,5),(0,3,6)]),(0,[(0,1,5),(2,3,6)]),(8,[(0,0,4),(2,2,5)]),(0,[(0,1,5),(0,4,6)]),(7,[]),(0,[(0,1,5),(2,4,6)]),(0,[(0,1,5),(0,3,5)]),(0,[(0,1,5),(2,3,5)]),(1,[(3,3,5),(2,4,6)]),(2,[(3,3,5),(2,1,6)]),(8,[(2,0,4),(2,1,5)]),(0,[(2,1,5),(2,2,6)]),(0,[(2,1,5),(2,3,6)]),(2,[(3,3,5),(2,2,6)]),(0,[(2,1,5),(2,4,6)]),(2,[(3,3,5),(2,0,6)]),(0,[(2,1,5),(0,3,5)]),(3,[(1,0,3)]),(0,[(0,1,3),(2,5,6)]),(3,[(3,0,3)]),(0,[(0,1,3),(0,4,6)]),(0,[(0,1,3),(2,4,6)]),(0,[(0,1,4),(2,5,6)]),(0,[(0,1,4),(2,2,6)]),(1,[(0,1,5),(2,4,6)]),(2,[(0,0,5),(2,1,6)]),(8,[(0,0,3),(2,1,5)]),(0,[(0,1,4),(2,3,6)]),(2,[(0,0,5),(2,2,6)]),(0,[(0,1,4),(1,4,5)]),(0,[(0,1,4),(2,4,5)]),(0,[(0,1,4),(0,3,4)]),(0,[(0,1,4),(2,3,4)]),(0,[(2,1,4),(2,5,6)]),(0,[(2,1,4),(2,3,6)]),(8,[(2,0,3),(2,2,5)]),(0,[(2,1,4),(2,4,5)]),(0,[(2,1,4),(0,3,4)]),(0,[(0,2,5),(0,3,6)]),(0,[(0,2,5),(2,3,6)]),(0,[(0,2,5),(0,4,6)]),(8,[(0,1,4),(1,3,5)]),(0,[(0,2,5),(2,4,6)]),(0,[(0,2,5),(0,4,5)]),(0,[(0,2,5),(2,4,5)]),(0,[(0,2,5),(0,2,3)]),(2,[(0,1,3),(0,1,2)]),(0,[(0,2,5),(0,2,4)]),(0,[(2,2,5),(2,3,6)]),(0,[(2,2,5),(2,4,6)]),(0,[(2,2,5),(0,4,5)]),(0,[(0,3,5),(2,1,6)]),(0,[(0,3,5),(2,2,6)]),(0,[(0,3,5),(0,4,6)]),(0,[(0,3,5),(2,4,6)]),(5,[]),(15,[]),(0,[(0,3,5),(2,0,6)]),(3,[(0,0,3),(2,2,5)]),(0,[(0,3,5),(0,3,4)]),(0,[(2,3,5),(2,1,6)]),(0,[(2,3,5),(2,2,6)]),(0,[(2,3,5),(2,4,6)]),(0,[(2,3,5),(0,2,3)]),(2,[(2,2,3),(0,1,2)]),(0,[(0,4,5),(2,1,6)]),(3,[(0,1,3),(1,4,5)]),(2,[(0,0,3),(1,4,6)]),(0,[(0,4,5),(2,2,6)]),(0,[(0,4,5),(2,3,6)]),(3,[(0,1,3),(2,0,5)]),(0,[(0,4,5),(2,0,6)]),(3,[(0,1,3),(2,2,5)]),(0,[(0,4,5),(0,3,4)]),(0,[(0,4,5),(2,3,4)]),(0,[(1,4,5),(0,1,6)]),(0,[(1,4,5),(0,2,6)]),(1,[(1,1,3),(0,4,6)]),(2,[(1,0,3),(0,1,6)]),(8,[(1,3,4),(0,1,5)]),(2,[(1,0,3),(3,1,6)]),(3,[(1,1,3),(0,0,5)]),(0,[(1,4,5),(0,3,6)]),(2,[(1,0,3),(0,2,6)]),(8,[(1,3,4),(0,2,5)]),(16,[]),(2,[(1,0,3),(3,2,6)]),(3,[(1,1,3),(0,2,5)]),(1,[(1,1,3),(0,0,6)]),(0,[(3,4,5),(2,1,6)]),(0,[(3,4,5),(2,5,6)]),(0,[(3,4,5),(2,2,6)]),(0,[(3,4,5),(2,3,6)]),(0,[(3,4,5),(2,4,5)]),(3,[(3,1,3),(2,1,3)]),(2,[(3,0,3),(2,0,3)]),(8,[(3,3,4),(2,3,4)]),(0,[(3,4,5),(0,3,4)]),(0,[(2,4,5),(2,1,6)]),(0,[(2,4,5),(2,2,6)]),(0,[(2,4,5),(2,3,6)]),(0,[(0,2,3),(2,5,6)]),(0,[(0,2,3),(0,4,6)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(0,[(0,2,3),(2,4,6)]),(0,[(0,2,3),(2,2,4)]),(2,[(0,1,2),(3,0,1)]),(0,[(0,2,3),(0,3,4)]),(2,[(0,1,2),(0,0,2)]),(0,[(0,2,4),(2,5,6)]),(0,[(0,2,4),(2,3,6)]),(0,[(2,2,4),(2,5,6)]),(0,[(2,2,4),(2,3,6)]),(0,[(0,3,4),(2,1,6)]),(8,[(0,2,3),(1,4,5)]),(0,[(0,3,4),(2,5,6)]),(0,[(0,3,4),(2,2,6)]),(0,[(2,3,4),(2,1,6)]),(0,[(2,3,4),(2,5,6)]),(0,[(2,3,4),(2,2,6)]),(1,[(3,0,1)]),(3,[(2,0,1),(2,2,5)]),(1,[(0,0,1)]),(0,[(0,1,5),(0,4,6),(2,2,7)]),(0,[(0,1,5),(0,4,6),(2,3,7)]),(0,[(0,1,3),(0,4,6),(2,2,7)]),(0,[(0,1,4),(2,5,6),(2,4,5)]),(0,[(0,1,4),(1,4,5),(0,2,7)]),(0,[(0,1,4),(1,4,5),(0,3,7)]),(0,[(0,2,5),(0,3,6),(2,1,7)]),(0,[(0,2,5),(0,3,6),(2,4,7)]),(0,[(2,3,5),(0,2,3),(2,5,7)]),(0,[(3,4,5),(2,1,6),(2,2,7)]),(0,[(0,2,3),(0,4,6),(2,1,7)]),(0,[(0,2,3),(2,4,6),(2,2,4)])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[(77,105),(37,13),(77,89),(113,85)],[],[(1,0xaaa8a80888a88800a8a8a808888888),(2,0x808088808880c08080808888888),(4,0x2020700020003020202070000000),(8,0x55000000700020005400000070000000),(16,0x57020000500000005400000070000000),(32,0x7220020000000000420202000000000),(64,0x3020000000020000000000000000000)])
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_P : List Nat := [405,11,6,13,87,1,7,2,348,3,47,4,0,49,53,17,59,76,44,36,138,40,79,46,55,50,164,64,149,351,12,21,25,65,32,159,165,43,150,91,60,72,160,38,48,92,93,107,16,106,45,63,54,58,350,108,109,18,19,37,66,161,162,166,167,52,51,68,5,10,20,24,31,35,39,71,75,80,177,14,15,22,23,33,34,81,82,28,67,102,69,70,56,57,61,62,77,78,349,154,94,100,128,146,176,189,191,8,9,26,27,29,30,41,42,211,212,84,95,97,101,104,110,112,116,117,121,122,131,135,140,144,148,158,173,174,178,179,183,185,186,194,196,200,201,203,204,206,73,74,98,83,86,89,90,99,103,113,114,115,119,120,123,126,132,133,134,136,139,141,143,145,151,152,156,157,168,172,181,184,188,195,197,202,207,208,209,210,213,214,215,216,217,218,85,88,96,105,111,118,124,125,127,129,130,137,142,147,153,155,163,169,170,171,175,180,182,187,190,192,193,198,199,205]
noncomputable def b16_D10 : List StD := ([
([w0,w1,w2,w3,w4,w68,w210],0x101a1c0181a1c018101a1c0610186101a1c01018106101d01d01d01d01d061a1c061061810606101d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P 900 p.2 [])
noncomputable def b16_D9 : List StD := ([
([w9,w0,w1,w2,w3,w4,w68,w210],0x101dc1dd01dc1dd037106060601dc1dd0703106018d018d018d018d018d06060606061018d01a1c31dc1dd0371018310606018d061),
([w11,w0,w1,w2,w3,w4,w68,w210],0x101a81a903f1a81a903f4106060601a81a90403f2106018e018e018e018e018e06060606061018e01a21c1a81a9024101823f106106018e061),
([w69,w0,w1,w2,w3,w4,w68,w210],0x107a7b01801806060607a7b010180606906906906906906060186060606901a281c7a7b028106060281069018),
([w71,w0,w1,w2,w3,w4,w68,w210],0x101aa1ab0481aa1ab0484106060601aa1ab0410484106018f018f018f018f018f06061060606018f01a1c41aa1ab060184481061041018f061),
([w72,w0,w1,w2,w3,w4,w68,w210],0x101de1df0491de1df0497106060601de1df07104971060198019801980198019806061060606019801a1c71de1df060187491060710198061),
([w0,w1,w25,w2,w3,w4,w68,w210],0x101e81e901e81e903710606106101e81e90710306101a1c31e81e9071031810610601b801b801b801b801b801b806060606060606),
([w28,w0,w1,w2,w3,w4,w68,w210],0x101ac1ad04b1ac1ad04b4106060601ac1ad04104b21061019901990199019901990606060606019901a21c1ac1ad04101824b106106021d19906),
([w0,w1,w147,w2,w3,w4,w68,w210],0x107c5c018018107c5c02c7101807c5c07018102c3107c5c1a1c1071018102c31018019a019a019a019a019a019a02c7c5c02c7101802c02c310632c1019a),
([w134,w0,w1,w2,w3,w4,w68,w210],0x101ea1eb01801801ea1eb02e41018101ea1eb04018102e23019b019b019b019b019b02e1ea1eb02e4101802e0231019b01a21c3041018106231018021d19b06231),
([w0,w1,w211,w2,w3,w4,w68,w210],0x106b3806b380374106b3801b02b3106b38071910302b34106b381a1c10710318102b31b103104e04e04e04e04e04e102b6b3802b7402b3102b02b340632b104e),
([w0,w1,w2,w3,w4,w68,w212,w210],0x1018b18a1a1c1018b18a07103a18b18a03a182103a74018b18a01e621f101e7403a1e1018b18a0210719103a2701e2705d05d05d05d05d05d01e18b18a01e2101e74101e3a101e027025d),
([w213,w0,w1,w2,w3,w4,w68,w210],0x101bd1be01bd1be0374101bd1be01f0393101bd1be071030393406d06d06d06d06d0391bd1be039740393101f3903406d01a1c340710318101f6103106d06341),
([w214,w0,w1,w2,w3,w4,w68,w210],0x101bf1c80591bf1c80597401bf1c801b05929101bf1c80710592702927106e06e06e06e06e0291bf1c802974102959101b2902706e01a21c707101827101b61021021d6e06271),
([w0,w1,w2,w73,w3,w4,w68,w210],0x104a7d0184a0181064a061018604a7d03c10601804a7d01018106103c106c06c06c06c06c06c06060606060606),
([w0,w1,w2,w77,w3,w4,w68,w210],0x101bb1bc018c1bb1bc018c41f060610601bb1bc06018c41f1061041bb1bc040418c106104101b901b901b901b901b9041b906060606060606),
([w79,w0,w1,w2,w3,w4,w68,w210],0x102ad2ae05a2ad2ae05a71b06061061072ad2ae07075a106019c019c019c019c019c0606060606019c01a1c71b0601871b1061071019c06),
([w0,w1,w2,w3,w81,w4,w68,w210],0x101c91ca018018101c91ca018018101c91ca01b018102a1b101c91ca041018104102a41019d019d019d019d019d019d02a1c91ca02a4101802a4102a042a1019d),
([w83,w0,w1,w2,w3,w4,w68,w210],0x101ae1af018018101ae1af01f01801ae1af07101802f71019e019e019e019e019e01ae1af02f7101802f02f71019e01a1c71ae1af1018018102f1f1071019e0672f1)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P 900 p.2 [])
noncomputable def b16_D8 : List StD := ([
([w11,w9,w1,w2,w3,w4,w68,w210],0x100000000030602000000000600000206006),
([w215,w0,w1,w2,w3,w4,w68,w210],0x1000000000002b80000000000031a1c070302c02801d32b802c3),
([w216,w0,w1,w2,w3,w4,w68,w210],0x100338b070002e0003001ee001ee000002e00001a1c03740302e0301d31ee02e),
([w217,w0,w1,w2,w3,w4,w68,w210],0x10003000003002b02b90000000000031a1c070318102b3103031d2b9102b3),
([w0,w1,w2,w3,w4,w68,w218,w210],0x1051a1c0050018510001e000070300050505000001e01e0000),
([w219,w0,w1,w2,w3,w4,w68,w210],0x100030000030005000000000001a1c0503039030504),
([w220,w0,w1,w2,w3,w4,w68,w210],0x10000000030029038c0740000029000001a1c03018740290701d74029),
([w9,w0,w1,w147,w3,w4,w68,w210],0x100070000300302c02ba0000000002c30000318002c18032ba02c3),
([w134,w9,w0,w1,w3,w4,w68,w210],0x10000002e02bb00000000000180032bb02000302e006028),
([w9,w0,w1,w2,w3,w81,w4,w68,w210],0x1000300000000007000000000000002a0003003410000),
([w11,w0,w1,w2,w221,w4,w68,w210],0x1000000000210602000000000620025e5f0402581060602062),
([w0,w1,w2,w221,w4,w68,w210],0x105e5f0585e5f0584105e5f041058105e5f04058210601cd01cd01cd021cd02060606060606),
([w222,w0,w1,w2,w3,w4,w68,w210],0x10000002e000002000000000001a1c0403f202e210280203),
([w11,w0,w1,w2,w223,w3,w4,w68,w210],0x100000000000002002c0000000000002c0000202c1018000),
([w0,w1,w2,w223,w3,w4,w68,w210],0x1003f38d0400001a1c0540202c0002003f601ef001ef001d1ef00002c002c00),
([w224,w0,w1,w2,w3,w4,w68,w210],0x100000000002902000000000001a1c040182102921020207),
([w0,w1,w2,w3,w4,w68,w225,w210],0x101a1c05402001854054003900007020005050500000390390000),
([w226,w0,w1,w2,w3,w4,w68,w210],0x10000000000020000000000021a1c050218101e21020201e2),
([w0,w1,w2,w227,w3,w4,w68,w210],0x1042af004100001a1c020184102b002002b0401f801f80001d41f80002b0002b00),
([w11,w0,w1,w147,w2,w3,w4,w68,w210],0x10000000002001a81a900000000000000030000002c1002800),
([w11,w0,w1,w147,w3,w4,w68,w210],0x100040000100202c02bc000000000600001802c102802bc03),
([w11,w134,w0,w1,w3,w4,w68,w210],0x10000002e02000000000003f202e002e20003f202020303f6),
([w83,w11,w0,w1,w2,w3,w4,w68,w210],0x10003f000000000000000002f00051002f100001a81a90000000251),
([w215,w69,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000002c00000000280007a7b0010000102),
([w0,w1,w2,w228,w3,w4,w68,w210],0x10000001ce01a1c0402806281ce0002800202000020200000280280),
([w222,w69,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000003f0000000028000001061000303),
([w209,w0,w1,w2,w3,w4,w68,w210],0x100000000028001f900001f9000001ba001a1c0702806281ba0301d281f9028),
([w89,w69,w0,w1,w2,w3,w4,w68,w210],0x1000000000000000000480000028000000001061000105),
([w89,w0,w1,w2,w3,w4,w68,w210],0x10000002a000002bd000000000001a1c028048402a410401d42bd02a4),
([w0,w1,w2,w3,w4,w68,w229,w210],0x101a1c0050028028001f0000700005050500000280280000),
([w230,w69,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000004900000280000007a7b0010000104),
([w230,w0,w1,w2,w3,w4,w68,w210],0x10000000000050000000000051a1c028049502f070502f5),
([w231,w0,w1,w2,w3,w4,w68,w210],0x1000280001b000001fa01fa0000028000001a1c0402801b0401d281fa028),
([w69,w0,w1,w211,w2,w3,w4,w68,w210],0x100000000190007a7b00000000006910002b0000000000283100),
([w69,w0,w1,w2,w3,w4,w68,w212,w210],0x107a7b00001810006100000190000000000003a000002821000000),
([w213,w69,w0,w1,w2,w3,w4,w68,w210],0x10000000010000000000390000000000000000002854),
([w214,w69,w0,w1,w2,w3,w4,w68,w210],0x10000000010000000000590000000000000000002827),
([w72,w71,w1,w2,w3,w4,w68,w210],0x10005400600070005000000600400006000006),
([w0,w1,w2,w232,w3,w4,w68,w210],0x100000001a1c040182101e0040002020000202000001e01e0),
([w233,w0,w1,w2,w3,w4,w68,w210],0x10003000007100038e0000340000039001a1c076030390301d34039),
([w234,w71,w0,w1,w2,w4,w68,w210],0x100041004006a0000064000047879060468104046a064006000006),
([w234,w0,w1,w2,w4,w68,w210],0x10787906878790684107879040684106a06a06a06a0606060606a07879060681b1041b106a06),
([w235,w71,w0,w1,w2,w3,w4,w68,w210],0x10004000000000000002f0000000402f1000002f00000018),
([w235,w0,w1,w2,w3,w4,w68,w210],0x1004838f040000004001fb001fb000002f00001a1c04860402f02301d1fb02f),
([w71,w0,w1,w147,w2,w3,w4,w68,w210],0x1000400000048001aa1ab041000000000002c0000000002c10034100),
([w71,w0,w1,w2,w3,w4,w212,w210],0x1040041001e4100040001fc00001fc006000000400403041fc05),
([w214,w71,w0,w1,w2,w3,w4,w210],0x10000002902be000000000004041042be07004102904002970293),
([w71,w0,w1,w2,w3,w81,w4,w210],0x1000484002a02a00404002bf00000002a40000048404860403042bf02a4),
([w83,w71,w0,w1,w2,w3,w4,w68,w210],0x10004000000000000005000000002f100001aa1ab000000028),
([w83,w71,w0,w1,w2,w3,w4,w210],0x100000002c800000000001802f10302c805010402f04006028),
([w0,w1,w2,w236,w3,w4,w68,w210],0x100000001a1c070182702900500290202000020200000290290),
([w0,w1,w237,w2,w3,w4,w68,w210],0x1000300000719002b031a1c0760302b0501fd00001fd031d1fd1000002b02b0),
([w72,w0,w1,w2,w3,w93,w4,w68,w210],0x10005002a0000000000000000002a0000000050180000),
([w0,w1,w2,w3,w93,w4,w68,w210],0x100493980501a1c0496050002a02a0007023001fe001fe01d1fe000002a02a000),
([w72,w134,w0,w1,w2,w3,w4,w68,w210],0x100000000049000000002e00000051000000000000023),
([w72,w0,w1,w2,w3,w4,w212,w210],0x1050051001f10007000500005001e50000001e50007190504),
([w72,w214,w0,w1,w2,w3,w4,w210],0x10000002902c90000000000710290500600003072c90407),
([w72,w0,w1,w2,w3,w81,w4,w68,w210],0x10005000000000000000000004000000000280000),
([w72,w0,w1,w2,w3,w81,w4,w210],0x10005002a02a00701002ca00000006000001802800302ca04),
([w72,w83,w0,w1,w2,w3,w4,w210],0x1000000050000000005049502f07002f5004950030502f50496),
([w28,w0,w1,w25,w2,w4,w68,w210],0x100000700000602000200000600007030606006),
([w0,w1,w238,w2,w3,w4,w68,w210],0x1000700000030031a1c0710302c30301ff00001ff031d1ff1000002c02c310),
([w189,w0,w1,w2,w3,w4,w68,w210],0x10000002e0003002880000288000002e001a1c0540302e0301d328802e),
([w0,w1,w239,w2,w3,w4,w68,w210],0x10000000000031a1c070301b0302cb0000031d2cb10000002b0),
([w0,w1,w2,w3,w4,w68,w240,w210],0x1051a1c053990500518103001f101f1cb01e100760719000505050005001e01e001e00),
([w241,w0,w1,w2,w3,w4,w68,w210],0x1000005030050005000050000390001a1c0503040305039),
([w242,w0,w1,w2,w3,w4,w68,w210],0x10740030029000300039a0740000029000001a1c03018740290701d74029),
([w0,w1,w25,w211,w3,w4,w68,w210],0x10003007030307002b30071900402b502cc000032cc1000002b02b00),
([w214,w0,w1,w25,w3,w4,w68,w210],0x10000070291005002039b071b00000290029000030029207071b029),
([w0,w1,w25,w2,w73,w4,w68,w210],0x100339c03100406003103033c104a031031801830601cf001cf001cf031cf00060606060),
([w0,w1,w25,w2,w77,w4,w68,w210],0x100000604100700410071cb0074106039d0740007400060060600),
([w0,w1,w25,w2,w3,w81,w4,w68,w210],0x100030000001040030002a0007034100000000000000000),
([w243,w0,w1,w2,w3,w4,w68,w210],0x1000000000020200002000002e001a1c0404b203020202e),
([w28,w0,w1,w2,w244,w3,w4,w68,w210],0x1000000000000002c00000000000000000203018000),
([w0,w1,w2,w244,w3,w4,w68,w210],0x100040002c01a1c0540202c00020304b6028900002890289000002c02c0),
([w245,w0,w1,w2,w3,w4,w68,w210],0x10000000000202020000029000001a1c0401821070202029),
([w0,w1,w2,w3,w4,w68,w246,w210],0x101a1c00200185405400390390007607100050500005003900000),
([w247,w0,w1,w2,w3,w4,w68,w210],0x10000000050002020002001e0000021a1c050218101f1020201e),
([w0,w1,w2,w248,w3,w4,w68,w210],0x100041002b001a1c020184102b0020070402cd00001d42cd0000002b00),
([w28,w0,w1,w147,w2,w3,w4,w68,w210],0x10000000004b02c01ac1ad000000000000000000000003c00),
([w28,w0,w1,w211,w3,w4,w68,w210],0x100041000040200602ce000042ce1000002b00050030400),
([w28,w214,w0,w1,w3,w4,w68,w210],0x1000000020200002900000400292020290041007000292),
([w83,w28,w0,w1,w2,w3,w4,w68,w210],0x10004b000001002f0000000000000510000001ac1ad000021000251),
([w249,w0,w1,w147,w2,w3,w4,w68,w210],0x10000000003f0010000000000000003030000003f0600),
([w249,w0,w1,w2,w3,w4,w68,w210],0x1000000000002cf00000003f02c03001a1c05403f02c03f601d2cf03),
([w250,w0,w1,w147,w2,w3,w4,w68,w210],0x10000000004b0010010300000000000000000000600),
([w250,w0,w1,w2,w3,w4,w68,w210],0x10004b10004b0004b103028a000028a000002c001a1c05404b0304b601d28a02c),
([w134,w0,w1,w147,w2,w3,w68,w210],0x1000000030031018020002000002300007001801800),
([w0,w1,w251,w2,w3,w4,w68,w210],0x10000000000031a1c070301b0302d80000031d2d810000006310),
([w0,w1,w2,w3,w4,w68,w252,w210],0x101a1c005003a5103a51001f01f000703000505050005006510510000),
([w253,w0,w1,w2,w3,w4,w68,w210],0x1000500000000500005000000051a1c050301f03050651),
([w254,w0,w1,w2,w3,w4,w68,w210],0x100059001b000300039e0740000074000001a1c0305901b0701d740674),
([w0,w1,w147,w2,w3,w4,w68,w255],0x1000700000036f007c0703032d910305c00005c05c0000031032d10),
([w256,w0,w1,w147,w2,w3,w4,w68],0x107000036f0070302da3103000028b028b000031032da10000005c07c28b0),
([w0,w1,w147,w2,w77,w3,w4,w68,w210],0x1000001cb000000006f0001bb1bc0000341f0000000000000000),
([w0,w1,w147,w2,w3,w81,w68,w210],0x1000180000030410070710741071018039f07400074000740007400),
([w195,w0,w1,w2,w3,w4,w68,w210],0x10000002e000002db00000003002001a2d0540302e0301d32db02),
([w0,w1,w197,w2,w3,w4,w68,w210],0x1000004030000201a2d054030203028c000028c01d328c00002e02e02e0),
([w257,w0,w1,w2,w3,w4,w68,w210],0x10000001b00202002020000041000001a2d030701b02020621),
([w0,w1,w2,w3,w4,w68,w258,w210],0x101a2d00200303001f0000302000505000050065400000),
([w259,w0,w1,w2,w3,w4,w68,w210],0x1000000002000202000200540000021a1c0503a2101f6102020621),
([w0,w1,w2,w140,w3,w4,w68,w210],0x100030001b031a1c020301b0020300302dc00001d32dc00000063100),
([w134,w0,w1,w2,w73,w3,w68,w210],0x1002e3a802e1000180003033c101d8001d8001d80002e002e004a01b02e302e301801d802e),
([w79,w134,w0,w1,w2,w3,w4,w68,w210],0x1000002e010005a00000000000000000000000000023),
([w260,w0,w1,w211,w2,w3,w4,w68,w210],0x1000000001900010100000000028d100000030000000600),
([w260,w0,w1,w2,w3,w4,w68,w210],0x10001000001002b028d00000040003001a2d02b2018102b02b5028d03),
([w0,w211,w2,w261,w3,w4,w68,w210],0x100030000100000719001b003384f10710301b04e031000000033d1),
([w0,w2,w261,w3,w4,w68,w210],0x104f3804f380374104f3801b03d3104f38104e403103d104f38071910303d34104e304f3803d7403d3103d03d103d34),
([w213,w0,w1,w211,w3,w4,w68,w210],0x10003000030710005000053100000000519001b04e500),
([w213,w0,w1,w2,w3,w4,w68,w210],0x10003000007100050000500000001a2d020301f03050654),
([w262,w0,w1,w2,w3,w4,w68,w210],0x100000402b10000302dd000000002b0001a2d01b0181b10302b501d1b2dd02b),
([w263,w0,w1,w2,w3,w4,w68,w210],0x10004000310003002de000000033a900001a2d01840306310301d32de0631),
([w214,w0,w1,w211,w2,w3,w4,w210],0x10000001b0300031020000231000003100030021904e200),
([w214,w0,w1,w2,w3,w4,w68,w210],0x10000000071001b02020000074000001a2d030182701b02020627),
([w0,w1,w211,w2,w3,w4,w68,w264],0x1000300000719001b06b070301b030380000038310000002d310),
([w265,w0,w1,w211,w2,w3,w4,w68],0x103000719001b070301b03000001cc310000033aa10000003806b1cc0),
([w0,w1,w211,w2,w3,w4,w212,w210],0x1020023100200192302030193e030710005020000202310000019230310),
([w0,w1,w211,w3,w4,w68,w212,w210],0x10501954050050193e001f101b00707102000500500057100019540000),
([w0,w1,w211,w2,w73,w3,w4,w68,w210],0x10001b0002b00000019003004a7d00181061033c1000000006c100000000),
([w0,w1,w211,w2,w3,w81,w4,w210],0x10007001b0003043e01b030318041800302df0000032df1000000310),
([w83,w0,w1,w211,w2,w3,w4,w210],0x1000000310301800502e8000032e810000031007040020700),
([w266,w0,w1,w2,w3,w4,w68,w212,w210],0x101000010001e100000190000000000205000000601e500000),
([w266,w0,w1,w2,w3,w4,w68,w210],0x10000000000028e00000050002028e01a2d01e5018101e01e201d28e02),
([w213,w0,w1,w2,w3,w4,w212,w210],0x1020023100200021000200002000000006d5d00031902054),
([w214,w0,w1,w3,w4,w68,w212,w210],0x10200510020001f100020020000054000006e5d071900020),
([w0,w1,w2,w73,w3,w4,w68,w212,w210],0x104a7d000018100061003a0023c10540000019000000000000000000),
([w0,w1,w2,w267,w3,w4,w68,w210],0x100001e7e7f01f01e5b101a2d01f0181f102001b001e2701e204c04c004c04c04c001e001e01e00),
([w0,w1,w2,w267,w4,w68,w212,w210],0x1027e7f10050025b10001e00002107190004c04c04c0004c001e210540000),
([w0,w1,w2,w267,w4,w68,w210],0x107e7f05b7e7f05b5407e7f01f05b1f107e7f07105b2702704c04c04c04c04c07e7f01e54105b1e101e1f101e2704c),
([w268,w0,w1,w2,w4,w68,w212,w210],0x1022d93ab10050023c1000207190020202002001e01e000001f100000),
([w0,w1,w2,w3,w269,w4,w68,w212,w210],0x101003003a2000180000100000019000000000000000000),
([w0,w1,w2,w3,w269,w4,w68,w210],0x1003a18818903a5401a2d03a5020003a3b106100303a2703a2004d04d04d04d004d00103a3b1061000),
([w0,w1,w2,w3,w269,w68,w212,w210],0x10218818910051003a0001f10000207190004d04d04d0004d003b210540000),
([w0,w1,w2,w3,w269,w68,w210],0x101881890188189054018818901f03b1018818907102703b2704d04d04d04d04d018818903b54103b103b03b2704d),
([w270,w0,w1,w2,w3,w68,w212,w210],0x1022e93ac1005001f1000207190020202002002821054000003a2100000),
([w0,w1,w2,w3,w4,w68,w271,w212],0x1018a050023ae10001f10000200719000202020002023ad100540000),
([w272,w0,w1,w2,w3,w4,w68,w212],0x105022e91001f100020719000202000202d210540000018b0000020),
([w273,w0,w1,w2,w3,w4,w68,w210],0x1000410000040002ea00000050003001a2d0401841039410401d42ea05),
([w0,w1,w211,w2,w3,w4,w68,w210],0x1000300000719001b031a1c020301b028f028f0000031d28f10000006310),
([w0,w1,w2,w274,w3,w4,w68,w210],0x1000005001a2d0401841f05004003040298000029804298000003900),
([w0,w1,w2,w3,w275,w4,w68,w210],0x1000501a2d0405000310634000303003af0001d3400340000634000),
([w0,w1,w2,w3,w4,w68,w212,w210],0x1021a1c0050021810001f61000020719000202020002006210540000),
([w213,w214,w0,w1,w2,w3,w4,w210],0x1000023030230200020000230003002000000302034071),
([w213,w214,w0,w1,w3,w4,w68,w210],0x10540054001b0050500005400000300050002001b00071),
([w213,w214,w0,w1,w3,w4,w210],0x1029929a029929a019f3101d901d901d9019f29929a019f3101b19f021d902702701b020270540301f0505401971),
([w213,w0,w1,w2,w73,w3,w4,w68,w210],0x10001000390000001000000000000000000018103054000),
([w213,w0,w1,w2,w3,w81,w4,w210],0x100050031000302003b80000340000000031804003034034),
([w213,w83,w0,w1,w2,w3,w4,w210],0x100000005000500000050400710000318003050510518),
([w276,w0,w1,w2,w3,w4,w68,w210],0x100000000002902eb00000070002001a2d07018710290701d72eb02),
([w0,w1,w277,w2,w3,w4,w68,w210],0x100000702910000201a2d0701871b020703b9071b00001d71b0029002900290),
([w0,w1,w278,w2,w3,w4,w68,w210],0x10007000003020071a1c0702067107029b029b00001d729b007100006710),
([w214,w0,w1,w2,w73,w3,w4,w68,w210],0x100000059007400001001000000000000000001b061027000),
([w0,w1,w238,w2,w73,w3,w4,w68,w210],0x10000002c0000000003c04a7d01010102000000006c10000000610),
([w0,w1,w2,w3,w279,w4,w68,w210],0x100001a2d0403c00003c180003c0201ce210200020000001ce000),
([w280,w0,w1,w2,w3,w4,w68,w210],0x100070000003101ba02ec000000000001a2d0703601ba0301d32ec01ba),
([w243,w0,w1,w2,w73,w3,w4,w68,w210],0x10000004b0000000003c000000000000000010303000),
([w0,w1,w2,w95,w73,w3,w4,w68,w210],0x100000018c003c000001f010500000000000000000006100),
([w0,w1,w2,w95,w3,w4,w68,w210],0x1000004001a2d0401f01b0000404029c029c0001d429c0002a0002a4100),
([w0,w1,w2,w3,w4,w68,w281,w210],0x101a2d005003c6053c10029d029d0007070005050000006529d00000),
([w282,w0,w1,w2,w73,w3,w4,w68,w210],0x10000005a003c0000000000000000000004a7d001b0104000),
([w282,w0,w1,w2,w3,w4,w68,w210],0x1000500000000505000002f0000051a1c0501b01f070502f),
([w96,w0,w1,w2,w3,w4,w68,w210],0x10003c001b1000400402ed000000000001a2d0403c03c180401d42ed0643ba),
([w79,w0,w1,w2,w73,w4,w68,w210],0x1005a3bb01b0043c1060005a1001da01da01da0000606060004a0605a1b05a40301da06),
([w0,w1,w2,w73,w3,w81,w68,w210],0x1004a01802a3bc01b02a1b001b3c102a5018001b101b102a10701db01db01db02a1db00002a02a02a000),
([w0,w1,w2,w3,w283,w4,w68,w210],0x100001a2d040182100001f100400201e210202002002001e001e000),
([w284,w0,w1,w2,w3,w4,w68,w210],0x1000000007003903bd00003400000001a2d07030390301d34039),
([w79,w0,w1,w2,w77,w4,w68,w210],0x1000006041f00000505000006006000060060700),
([w106,w0,w1,w2,w3,w4,w68,w210],0x10004001f02f00002f1029e029e000002f000001a2d01f0402f02301d1f29e02f),
([w0,w1,w2,w285,w3,w4,w68,w210],0x100000001a2d070182702900500290202020002000290002900),
([w0,w1,w286,w2,w3,w4,w68,w210],0x100000703005002b031a1c070302b0502ee000001d32ee00002b002b0),
([w0,w1,w2,w3,w112,w4,w68,w210],0x1000501a2d01b050002a02a00070230029f029f001d1b29f00002a002a000),
([w115,w0,w1,w2,w3,w81,w4,w68,w210],0x10004900000000000000000000400400000490060000),
([w115,w0,w1,w2,w3,w4,w68,w210],0x10000002a000002ef000000404902a0001a2d049604902a02301d2ef04),
([w0,w1,w2,w3,w4,w287,w68,w210],0x10021a1c04180003a2100026103a1023be043e0203a2100202020002004106210000),
([w288,w0,w1,w2,w3,w4,w68,w210],0x10000000340703003bf00003400000001a2d070306340301d340634),
([w116,w0,w1,w2,w3,w4,w68,w210],0x100000405a000002a802a8000002a002a0001a2d01b05a0402301d1b2a802a),
([w83,w0,w1,w2,w3,w81,w68,w210],0x100018000007000505000005400000501801801b0700),
([w83,w289,w0,w1,w2,w3,w4,w68,w210],0x100048000000000000005000000480000001000000506),
([w289,w0,w1,w2,w3,w4,w68,w210],0x1000000000002a900000050480002a901a2d048604802f02301d2a905),
([w0,w1,w2,w290,w3,w4,w68,w210],0x100000001a2d07180590627007105902702020200020007400062700),
([w0,w1,w291,w2,w3,w4,w68,w210],0x100070000050303101a2d070306310502f8000001d32f80000006310),
([w0,w1,w2,w122,w3,w4,w68,w210],0x10001b005018c01a2d01f018c050000702302aa02aa0001d1f2aa0002f0002f00),
([w83,w0,w1,w2,w3,w4,w68,w292],0x10002ab50000070005050000051000001ae02ab052ab01f070502d51),
([w83,w0,w1,w2,w3,w4,w68,w293],0x10002ac50000070005050000051000001af02ac052ac01f0705053c81)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P 900 p.2 [])
noncomputable def b16_D7 : List StD := ([
([w0,w294,w2,w3,w4,w68,w210],0x10003000003003d010000000000),
([w295,w0,w1,w2,w4,w68,w210],0x100000002f900000000000000),
([w296,w0,w1,w2,w3,w68,w210],0x100000002fa00000000000000),
([w0,w1,w2,w3,w297,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w298,w68,w210],0x1001a2d01800000000000700000000000000),
([w0,w1,w2,w221,w223,w4,w68,w210],0x10000000000000000000000000000),
([w11,w0,w1,w147,w221,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w147,w2,w221,w4,w68,w210],0x100000000058005e5f00000000000000000),
([w0,w1,w2,w299,w221,w4,w68,w210],0x100000058000000000000000000006100),
([w300,w0,w1,w2,w221,w4,w68,w210],0x1000000580000000000000000000000),
([w0,w1,w2,w221,w4,w68,w301,w210],0x105e5f000058100001cb000620000000000000000),
([w302,w0,w1,w2,w221,w4,w68,w210],0x100000400000000000000000000000),
([w83,w0,w1,w2,w221,w4,w68,w210],0x10005800000000000000000005e5f000000),
([w0,w1,w2,w303,w4,w68,w210],0x10000000000020000000000),
([w0,w1,w2,w304,w4,w68,w210],0x10000000000020000000000),
([w0,w1,w2,w305,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w306,w4,w68,w210],0x10000000000020000000000),
([w0,w1,w2,w3,w307,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w3,w307,w68,w210],0x10000000000020000000000),
([w308,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w83,w0,w1,w2,w227,w3,w4,w210],0x100000000000000000000002af000000),
([w11,w0,w1,w147,w3,w4,w68,w255],0x10000000000000000000000000000),
([w11,w256,w0,w1,w147,w3,w4,w68],0x10000000000000000000000000000),
([w309,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w249,w69,w1,w2,w3,w4,w68,w210],0x1000000000000000000002800001800001d),
([w216,w69,w0,w1,w2,w3,w68,w210],0x1000000000000000000028000000001801d),
([w69,w0,w1,w2,w303,w4,w68,w210],0x1000000000000000000580000000000),
([w69,w0,w1,w2,w223,w3,w68,w210],0x10000000000000000000180000001d06f00),
([w115,w69,w1,w2,w3,w4,w68,w210],0x1000000000000000002800000001800001d),
([w310,w69,w0,w1,w2,w4,w68,w210],0x1000000000000068000000000000000),
([w235,w69,w0,w1,w2,w3,w68,w210],0x1000000000000000002800000000001801d),
([w310,w0,w1,w2,w4,w68,w210],0x100000002fb00000000000000),
([w69,w289,w1,w2,w3,w4,w68,w210],0x1000000000000000000180000028000001d),
([w69,w0,w1,w2,w3,w93,w68,w210],0x100000000000000000018000002801d0000),
([w311,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w69,w0,w2,w261,w3,w4,w68,w210],0x1000000000000190000003d0000000000),
([w312,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w69,w0,w1,w2,w267,w4,w68,w210],0x10000000000000000005b0000000000),
([w69,w0,w1,w2,w3,w269,w68,w210],0x1000000000000000000600000060000),
([w213,w214,w69,w0,w1,w3,w4,w210],0x10000000019f0000000000000000000019),
([w0,w1,w2,w313,w3,w4,w68,w210],0x10000000000000000000000000000),
([w214,w233,w0,w1,w3,w4,w210],0x100002fc000000000000000007),
([w234,w235,w0,w1,w2,w4,w68,w210],0x10000000000000000000000000000),
([w83,w234,w71,w0,w1,w2,w4,w210],0x10000000000000000000000000000),
([w314,w234,w0,w1,w2,w4,w68,w210],0x10000000000000000000400006100000),
([w315,w234,w0,w1,w2,w4,w68,w210],0x1000000000000000000680000000000),
([w234,w0,w1,w147,w2,w4,w68,w210],0x10000006f07879000000000000000000000),
([w83,w234,w0,w1,w2,w4,w68,w210],0x10006800000000000000000007879000000),
([w0,w1,w2,w316,w3,w4,w68,w210],0x100040000000000000000000000000),
([w71,w0,w1,w2,w3,w4,w252,w210],0x1000400000000000000000000001f000),
([w71,w0,w1,w2,w267,w4,w210],0x100000001ec0001ec0000000040041ec05),
([w71,w0,w1,w2,w3,w269,w4,w210],0x10000000000000000000000000000),
([w71,w0,w1,w2,w3,w269,w210],0x100000001ed0001ed00000000403041ed05),
([w71,w0,w1,w278,w2,w3,w4,w210],0x10000000000000000000000000000),
([w83,w71,w0,w1,w2,w3,w4,w292],0x10000000000000000000000000000),
([w83,w71,w0,w1,w2,w3,w4,w293],0x10000000000000000000000000000),
([w0,w2,w317,w3,w4,w68,w210],0x100030000100000719003d0000000),
([w72,w257,w0,w1,w2,w3,w4,w210],0x10000000000000000000000000000),
([w72,w0,w1,w2,w267,w4,w210],0x100000005000500000000050504),
([w72,w0,w1,w2,w3,w269,w4,w210],0x10000000000000000000000000000),
([w72,w0,w1,w2,w3,w269,w210],0x100000005000500000000030504),
([w72,w0,w1,w2,w3,w4,w287,w210],0x100050010000700000000000000280003e00),
([w318,w1,w2,w3,w4,w68,w210],0x1000000000002fd0000000000),
([w0,w2,w319,w3,w4,w68,w210],0x10000000100000000000000),
([w0,w1,w2,w3,w4,w320,w210],0x1000500000000500005000000),
([w321,w0,w1,w2,w3,w4,w210],0x100000002fe00000000000000),
([w0,w2,w322,w3,w4,w68,w210],0x10000000100000000000000),
([w0,w1,w2,w73,w4,w68,w240,w210],0x104a0000180300040006019000000000000000),
([w0,w1,w2,w267,w4,w68,w210],0x10000000050002020002001e0000),
([w0,w1,w2,w3,w323,w4,w68,w210],0x1000300500000000000000000000000),
([w0,w1,w2,w3,w323,w68,w210],0x1000530000030005050005003b0000),
([w0,w25,w261,w3,w4,w68,w210],0x10003007030100000719004000003d00),
([w214,w0,w1,w25,w73,w4,w68,w210],0x1000004000000000000000000002000),
([w0,w1,w25,w279,w4,w68,w210],0x10000040000023020000000000),
([w0,w1,w25,w2,w73,w81,w68,w210],0x1000000003000001000000000000000),
([w0,w1,w25,w283,w4,w68,w210],0x1000006000001b0202000001e0000),
([w106,w0,w1,w25,w2,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w3,w4,w324,w68,w210],0x1001a2d000050002010030000000000000000),
([w0,w1,w2,w325,w3,w4,w68,w210],0x10000000000000000000000000000),
([w214,w0,w1,w3,w4,w246,w210],0x100000002000000000070000),
([w0,w1,w2,w3,w326,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w3,w326,w68,w210],0x1000000000002020002003b0000),
([w327,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w83,w0,w1,w2,w248,w3,w4,w210],0x10000000000000000000000000000),
([w28,w0,w261,w3,w4,w68,w210],0x100041000010000000000500300),
([w83,w28,w0,w1,w211,w3,w4,w210],0x100000000001000000000000000000),
([w328,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w28,w0,w1,w291,w3,w4,w68,w210],0x10000000000000000000000000000),
([w249,w0,w1,w2,w3,w4,w68,w255],0x10000000000000000000000000000),
([w249,w256,w0,w1,w2,w3,w4,w68],0x10000000000000000000000000000),
([w250,w134,w0,w1,w2,w3,w68,w210],0x10000000000000000000000000000),
([w250,w0,w1,w2,w3,w4,w68,w255],0x10000000006f0000000000000000000),
([w250,w256,w0,w1,w2,w3,w4,w68],0x10000000000000000000000000000),
([w250,w0,w1,w2,w3,w81,w68,w210],0x10000000000000000000000000000),
([w329,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w2,w330,w3,w4,w68,w210],0x10000000100000000000000),
([w331,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w3,w81,w252,w210],0x100030000018000500005000000),
([w0,w1,w2,w3,w269,w68,w210],0x1000000002000202000200540000),
([w332,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w147,w3,w287,w68,w210],0x10020200020700270020200000740000),
([w333,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w334,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w335,w4,w68,w210],0x100000000000202000200540000),
([w336,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w280,w134,w0,w1,w3,w68,w210],0x100002ff000000000000000003),
([w79,w134,w0,w1,w2,w73,w68,w210],0x100000000000000000000000000003),
([w260,w0,w2,w261,w3,w4,w68,w210],0x1000000000000190000000000000000),
([w260,w214,w0,w1,w2,w3,w4,w210],0x10000000000000000000000000000),
([w260,w0,w1,w2,w3,w4,w68,w264],0x1000000001900000000000000000000),
([w260,w265,w0,w1,w2,w3,w4,w68],0x10000000000000000000000000000),
([w0,w1,w2,w337,w3,w4,w68,w210],0x10000000000000000000000000000),
([w260,w0,w1,w2,w3,w4,w212,w210],0x1000100000000000000000190000001900),
([w260,w0,w1,w2,w3,w81,w4,w210],0x10000000000000000000000000000),
([w83,w260,w0,w1,w2,w3,w4,w210],0x10000000000000000000000000000),
([w213,w0,w261,w3,w4,w68,w210],0x10003000010000000000519001b00),
([w214,w0,w2,w261,w3,w4,w210],0x100001000001b0000000030002190),
([w0,w2,w261,w3,w4,w68,w264],0x1000300004f3800000719001b0000000),
([w265,w0,w2,w261,w3,w4,w68],0x103000000719001b00000000001cc3800),
([w0,w211,w2,w261,w3,w4,w68,w338],0x10000000000001900001010001c010000000),
([w339,w0,w211,w2,w261,w3,w4,w68],0x1000000019000010001cc01000000000000380),
([w340,w0,w2,w261,w3,w4,w68,w210],0x1000000010000019000000003d004f3804e403103d1004e30),
([w341,w0,w2,w261,w3,w4,w68,w210],0x1000000010000019000000003d00000000),
([w0,w2,w261,w3,w4,w212,w210],0x102002310020010000192302030193e019250000001923),
([w0,w261,w3,w4,w68,w212,w210],0x10501954050050193e0051b101b001001925000001954000),
([w0,w2,w342,w261,w3,w4,w68,w210],0x100000000003d04f380000001900000000000),
([w343,w0,w2,w261,w3,w4,w68,w210],0x100000000003d00190000000000000000),
([w0,w2,w344,w261,w3,w4,w68,w210],0x10000000003004f380000001900000000000),
([w345,w0,w2,w261,w3,w4,w68,w210],0x10000000003000190000000000000000),
([w0,w2,w261,w3,w4,w68,w338],0x103800100004f000001910010038000010),
([w339,w0,w2,w261,w3,w4,w68],0x10100000019100100000000003800),
([w0,w2,w261,w73,w3,w4,w68,w210],0x10001b0003d0000000000019003000000000),
([w0,w2,w261,w3,w81,w4,w210],0x10007001b001000003043e01b0000000),
([w83,w0,w2,w261,w3,w4,w210],0x1000010000031000000070400020),
([w213,w214,w0,w1,w3,w4,w210],0x10000200000000000000000719),
([w346,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w262,w0,w1,w2,w73,w4,w68,w210],0x100000000000000000000000018018000),
([w263,w0,w1,w2,w73,w3,w68,w210],0x1000000000000000000000000606000),
([w347,w0,w1,w2,w3,w4,w210],0x100001923030193e02000200001923007000700),
([w0,w1,w211,w2,w3,w269,w210],0x100002303e03e03000502000202310000230310),
([w347,w0,w1,w3,w4,w68,w210],0x10195400193e001b005050000195400007070000),
([w0,w1,w211,w267,w4,w68,w210],0x1054001900190070200050500057100540000),
([w266,w0,w1,w2,w267,w4,w68,w210],0x1000000001900000000050000001e00000),
([w266,w0,w1,w2,w3,w269,w68,w210],0x1000000001900000000050000003b500000),
([w270,w266,w0,w1,w2,w3,w68,w210],0x10000000000000000000000000000),
([w266,w0,w1,w2,w3,w4,w68,w271],0x10000000000000000000000000000),
([w272,w266,w0,w1,w2,w3,w4,w68],0x10000000000000000000000000000),
([w348,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w213,w0,w1,w2,w3,w269,w210],0x1000000020002000000000302054),
([w214,w0,w1,w267,w4,w68,w210],0x1000000020200005400000700020),
([w0,w1,w2,w349,w3,w4,w68,w210],0x10000005b0050000000000000000006100),
([w0,w1,w2,w73,w267,w4,w68,w210],0x10000001800540018000000000000000000),
([w0,w1,w2,w73,w3,w269,w68,w210],0x100000060054060000000000000000000),
([w0,w1,w2,w267,w269,w4,w68,w210],0x1000000000000190000000000000000),
([w0,w1,w2,w267,w269,w68,w210],0x100000000719000202000200540000),
([w270,w0,w1,w2,w267,w68,w210],0x1000005002020020054000000000),
([w0,w1,w2,w267,w4,w68,w271],0x100000000719000202000200540000),
([w272,w0,w1,w2,w267,w4,w68],0x1000050002000205400000000020),
([w350,w0,w1,w2,w267,w4,w68,w210],0x100000000000000000001e000000000),
([w0,w1,w2,w349,w267,w4,w68,w210],0x10000005b00540000000000000000001e100),
([w268,w0,w1,w2,w269,w4,w68,w210],0x10000000000000000000000000000),
([w268,w0,w1,w2,w269,w68,w210],0x100000200202002003b000000000),
([w270,w268,w0,w1,w2,w68,w210],0x10000200000000000000000),
([w268,w0,w1,w2,w4,w68,w271],0x10000000200000000000000),
([w272,w268,w0,w1,w2,w4,w68],0x10000000000000000000200),
([w0,w1,w2,w3,w269,w4,w68,w271],0x1000000000000190000000000000000),
([w272,w0,w1,w2,w3,w269,w4,w68],0x10000000000000000000000000000),
([w351,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000003b0000003b0000),
([w352,w0,w1,w2,w3,w4,w68,w210],0x10000003b0000000000000000003b0000),
([w0,w1,w2,w3,w269,w68,w271],0x100000000719000202000200540000),
([w272,w0,w1,w2,w3,w269,w68],0x1000020002000205400000000020),
([w312,w0,w1,w2,w3,w269,w68,w210],0x10000000000000000003b0000000000),
([w351,w0,w1,w2,w3,w269,w68,w210],0x10000000000000000003b0000000000),
([w0,w1,w2,w349,w3,w269,w68,w210],0x10000003b00540000000000000000003b100),
([w352,w0,w1,w2,w3,w269,w68,w210],0x10000003b0000000000000000000000),
([w270,w0,w1,w2,w3,w68,w271],0x10000000200000000000000),
([w272,w270,w0,w1,w2,w3,w68],0x10000000000000000000200),
([w353,w0,w1,w2,w4,w68,w210],0x1000000038800000000000000),
([w354,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w83,w273,w0,w1,w2,w3,w4,w210],0x10000000000000000000000000000),
([w260,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w2,w261,w3,w4,w68,w210],0x100030000100000719001b0000000),
([w0,w1,w2,w73,w3,w275,w68,w210],0x1000000600060000000000000000000),
([w266,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w3,w269,w4,w68,w210],0x10000000000000000000000000000),
([w213,w347,w0,w1,w3,w4,w210],0x100005000000070000019540301f050195402),
([w214,w347,w0,w1,w3,w4,w210],0x100002000000070000019270193e01b020192705),
([w213,w214,w0,w1,w73,w3,w4,w210],0x100019f000000000000000000000000019),
([w213,w0,w1,w2,w73,w3,w81,w210],0x100000000000000000000000005000),
([w213,w0,w1,w290,w3,w4,w210],0x100000002000000000000700),
([w355,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w277,w2,w73,w4,w68,w210],0x1000004000000001801800000000000000),
([w356,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w357,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w318,w1,w2,w73,w3,w4,w68,w210],0x10000002c0000000000000000000000),
([w0,w2,w319,w73,w3,w4,w68,w210],0x100000030000000000000000000000),
([w250,w0,w1,w2,w73,w4,w68,w210],0x100000000003000000000000001801d000),
([w189,w0,w1,w2,w73,w3,w68,w210],0x100000000003000000000000001801d000),
([w0,w1,w2,w73,w3,w4,w320,w210],0x100000030000000000000000000000),
([w321,w0,w1,w2,w73,w3,w4,w210],0x100030000000000000000000000000),
([w0,w1,w2,w244,w73,w3,w68,w210],0x10000000001801d00006f00000000000000),
([w125,w1,w2,w73,w3,w4,w68,w210],0x10000002a0000000000000000000000),
([w116,w0,w1,w2,w73,w4,w68,w210],0x100000400000000000000000001801d000),
([w125,w1,w2,w3,w4,w68,w210],0x1000000000003890000000000),
([w0,w1,w2,w3,w81,w281,w210],0x100051b00000300050000000000),
([w0,w1,w2,w73,w122,w4,w68,w210],0x100000018005001d000000000000000000),
([w79,w96,w0,w1,w2,w4,w210],0x1000038a000000000000000001b),
([w0,w1,w2,w73,w3,w287,w68,w210],0x1004a01800060000003e0000000000000000),
([w0,w1,w2,w3,w358,w4,w68,w210],0x10000000000000000000000000000),
([w359,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w360,w3,w4,w68,w210],0x10000000000000000000000000000),
([w0,w1,w2,w360,w4,w68,w210],0x1000000004000202000200410000),
([w289,w0,w1,w2,w3,w4,w68,w292],0x10000000000000000000000000000),
([w289,w0,w1,w2,w3,w4,w68,w293],0x10000000000000000000000000000),
([w361,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000),
([w362,w0,w1,w2,w3,w4,w68,w210],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P 900 p.2 [])
noncomputable def b16_D6 : List StD := ([
([w0,w294,w2,w3,w4,w68,w363],0x1000000000000000000000),
([w364,w0,w294,w2,w3,w4,w68],0x1000000000000000000000),
([w318,w1,w2,w221,w4,w68,w210],0x1000000000000000000000),
([w0,w1,w2,w221,w365,w68,w210],0x1000000000000000000000),
([w234,w0,w1,w2,w4,w240,w210],0x1000000000000000000000),
([w0,w2,w317,w3,w4,w68,w366],0x100000000000019000000000),
([w367,w0,w2,w317,w3,w4,w68],0x100000001900000000000000),
([w72,w0,w1,w2,w360,w4,w210],0x1000000000000000000000),
([w0,w2,w319,w3,w4,w68,w368],0x1000000000000000000000),
([w369,w0,w2,w319,w3,w4,w68],0x1000000000000000000000),
([w0,w2,w322,w3,w4,w68,w370],0x1000000000000000000000),
([w371,w0,w2,w322,w3,w4,w68],0x1000000000000000000000),
([w0,w25,w261,w3,w4,w68,w338],0x100000000000019000000000),
([w339,w0,w25,w261,w3,w4,w68],0x100000001900000000000000),
([w0,w1,w2,w73,w324,w68,w210],0x1004a00000030000000000000),
([w28,w0,w261,w3,w4,w68,w338],0x1000000000000000000000),
([w339,w28,w0,w261,w3,w4,w68],0x1000000000000000000000),
([w83,w28,w0,w261,w3,w4,w210],0x1000000000000000000000),
([w0,w2,w330,w3,w4,w68,w372],0x1000000000000000000000),
([w373,w0,w2,w330,w3,w4,w68],0x1000000000000000000000),
([w260,w0,w1,w2,w3,w269,w210],0x1000000000000000000000),
([w213,w0,w261,w3,w4,w68,w338],0x100000000000000000190000),
([w213,w339,w0,w261,w3,w4,w68],0x100000000000000001900000),
([w214,w0,w2,w261,w3,w4,w338],0x100000000000000000000190),
([w339,w214,w0,w2,w261,w3,w4],0x100000000000000190000000),
([w374,w0,w2,w261,w3,w4,w68],0x100000001900000000000000),
([w375,w0,w2,w261,w4,w68,w210],0x100000000190000000000000),
([w376,w0,w2,w261,w3,w68,w210],0x100000000190000000000000),
([w340,w0,w2,w3,w4,w68,w338],0x100000000190000000000000),
([w341,w0,w2,w3,w4,w68,w338],0x100000000190000000000000),
([w0,w2,w261,w3,w4,w212,w338],0x101001000000000000000000),
([w339,w0,w2,w261,w3,w4,w212],0x10100000000000000000000),
([w0,w2,w261,w3,w269,w210],0x1000010002303e03e0250000023),
([w0,w261,w3,w4,w68,w212,w338],0x10000000010000000000000),
([w339,w0,w261,w3,w4,w68,w212],0x10000100000000000000000),
([w0,w261,w267,w4,w68,w210],0x105400190019001025000054000),
([w0,w2,w261,w3,w81,w4,w338],0x100000000000003e00000000),
([w83,w0,w2,w261,w3,w4,w338],0x10000000000000000100000),
([w339,w0,w2,w261,w3,w81,w4],0x1000000003e0000000000000),
([w83,w339,w0,w2,w261,w3,w4],0x1000000000000000000000),
([w377,w1,w2,w3,w4,w68,w210],0x1000000000000000000000),
([w377,w1,w2,w267,w4,w68,w210],0x1000000000000000000000),
([w377,w1,w2,w3,w269,w68,w210],0x1000000000000000000000),
([w0,w2,w261,w3,w4,w68,w338],0x100000000000019000000000),
([w339,w0,w2,w261,w3,w4,w68],0x100000001900000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P 900 p.2 [])
noncomputable def b16_D5 : List StD := ([
([w0,w2,w261,w3,w269,w338],0x1000000000000000),
([w0,w2,w261,w3,w4,w378],0x1000000000000000),
([w339,w0,w2,w261,w3,w269],0x1000000000000000),
([w0,w261,w267,w4,w68,w338],0x1000000000000000),
([w339,w0,w261,w267,w4,w68],0x1000000000000000),
([w0,w2,w261,w3,w4,w379],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P 900 p.2 [])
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C6x0 : levelOK true b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C6x1 : levelOK true b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C6x2 : levelOK true b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I6 : LevelN true b16_T 6 b16_D6 := levelStep b16_B b16_W b16_I5 (chunks 16 b16_D6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C6x0
  · exact b16_C6x1
  · exact b16_C6x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x0 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x1 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x2 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x3 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x4 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x5 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x6 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x7 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x8 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x9 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x10 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x11 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x12 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C7x13 : levelOK true b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I7 : LevelN true b16_T 7 b16_D7 := levelStep b16_B b16_W b16_I6 (chunks 16 b16_D7 14 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C7x0
  · exact b16_C7x1
  · exact b16_C7x2
  · exact b16_C7x3
  · exact b16_C7x4
  · exact b16_C7x5
  · exact b16_C7x6
  · exact b16_C7x7
  · exact b16_C7x8
  · exact b16_C7x9
  · exact b16_C7x10
  · exact b16_C7x11
  · exact b16_C7x12
  · exact b16_C7x13
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x0 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x1 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x2 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x3 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x4 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x5 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x6 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x7 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x8 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x9 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x10 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C8x11 : levelOK true b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I8 : LevelN true b16_T 8 b16_D8 := levelStep b16_B b16_W b16_I7 (chunks 16 b16_D8 12 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C8x0
  · exact b16_C8x1
  · exact b16_C8x2
  · exact b16_C8x3
  · exact b16_C8x4
  · exact b16_C8x5
  · exact b16_C8x6
  · exact b16_C8x7
  · exact b16_C8x8
  · exact b16_C8x9
  · exact b16_C8x10
  · exact b16_C8x11
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C9x0 : levelOK true b16_T b16_t 8 (b16_D8.map Prod.fst) ((b16_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C9x1 : levelOK true b16_T b16_t 8 (b16_D8.map Prod.fst) ((b16_D9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I9 : LevelN true b16_T 9 b16_D9 := levelStep b16_B b16_W b16_I8 (chunks 16 b16_D9 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C9x0
  · exact b16_C9x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C10x0 : levelOK true b16_T b16_t 9 (b16_D9.map Prod.fst) ((b16_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I10 : LevelN true b16_T 10 b16_D10 := levelStep b16_B b16_W b16_I9 (chunks 16 b16_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C10x0
  ))
theorem b16_L : LowN true b16_R b16_T 11 := lowSearch b16_B b16_I10 (by decide +kernel)
def b17_T : Nat := 0xfff8fef0ffc80000fff8fef0ffc80000
def b17_R : List Nat := [0, 1, 2, 3, 4, 5]
def b17_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,18,22),(3,16,24),(4,3,19),(5,4,36)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0x5555555555555555,7,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b17_B b7_B b7_L (by decide +kernel)
theorem b17_S1 : SliceN true b17_R b17_T (0xcccccccccccccccc,5,[0, 2, 3, 5, 4]) := mkSlice (w:=2) b17_B b14_B b14_L (by decide +kernel)
theorem b17_S2 : SliceN true b17_R b17_T (0xf0f0f0f0f0f0f0f,7,[5, 0, 1, 4, 3]) := mkSlice (w:=0) b17_B b2_B b2_L (by decide +kernel)
theorem b17_S3 : SliceN true b17_R b17_T (0xffffffff00000000,7,[0, 1, 4, 3, 2]) := mkSlice (w:=32) b17_B b9_B b9_L (by decide +kernel)
theorem b17_S4 : SliceN true b17_R b17_T (0x2222222222222222,4,[2, 4, 3, 5]) := mkSlice (w:=1) b17_B b3_B b3_L (by decide +kernel)
theorem b17_S5 : SliceN true b17_R b17_T (0xa0a0a0a0a0a0a0a,4,[1, 5, 3, 4]) := mkSlice (w:=1) b17_B b3_B b3_L (by decide +kernel)
theorem b17_S6 : SliceN true b17_R b17_T (0xc0c0c0c0c0c0c0c,4,[0, 5, 3, 4]) := mkSlice (w:=2) b17_B b3_B b3_L (by decide +kernel)
theorem b17_S7 : SliceN true b17_R b17_T (0xcc00cc00cc00cc,4,[0, 5, 2, 4]) := mkSlice (w:=2) b17_B b3_B b3_L (by decide +kernel)
theorem b17_S8 : SliceN true b17_R b17_T (0xf0f0f0f00000000,6,[0, 1, 4, 3]) := mkSlice (w:=32) b17_B b1_B b1_L (by decide +kernel)
theorem b17_S9 : SliceN true b17_R b17_T (0xff000000ff0000,4,[0, 5, 2, 1]) := mkSlice (w:=16) b17_B b3_B b3_L (by decide +kernel)
def b17_Z : List SliceD := [(0x5555555555555555,7,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,5,[0, 2, 3, 5, 4]),(0xf0f0f0f0f0f0f0f,7,[5, 0, 1, 4, 3]),(0xffffffff00000000,7,[0, 1, 4, 3, 2]),(0x2222222222222222,4,[2, 4, 3, 5]),(0xa0a0a0a0a0a0a0a,4,[1, 5, 3, 4]),(0xc0c0c0c0c0c0c0c,4,[0, 5, 3, 4]),(0xcc00cc00cc00cc,4,[0, 5, 2, 4]),(0xf0f0f0f00000000,6,[0, 1, 4, 3]),(0xff000000ff0000,4,[0, 5, 2, 1])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,b17_S1,b17_S2,b17_S3,b17_S4,b17_S5,b17_S6,b17_S7,b17_S8,b17_S9,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(4,[]),(0,[(0,0,2)]),(2,[(0,2,4)]),(1,[]),(9,[]),(3,[(0,1,3)]),(0,[(1,0,2)]),(6,[]),(3,[(1,1,3)]),(7,[]),(0,[(2,0,2)]),(3,[(3,1,3)]),(0,[(0,0,3)]),(2,[(0,2,3)]),(3,[(0,1,2)]),(3,[(1,1,2)]),(2,[(2,2,3)]),(3,[(2,1,2)]),(3,[(3,1,2)]),(0,[(3,0,3)]),(2,[(0,3,4)]),(3,[(0,2,3)]),(2,[(1,3,4)]),(3,[(1,2,3)]),(2,[(3,3,4)]),(3,[(3,2,3)]),(2,[(2,3,4)]),(3,[(2,2,3)]),(5,[]),(0,[(0,0,2),(1,1,5)]),(0,[(1,0,2),(0,3,5)]),(3,[(1,1,3),(0,2,5)]),(8,[(0,1,2)]),(0,[(0,2,3),(2,0,5)]),(0,[(0,2,3),(1,1,5)]),(8,[(0,2,3)]),(0,[(1,2,3),(0,0,5)]),(2,[(3,3,4),(2,3,4)]),(0,[(0,0,3),(1,0,3),(3,5,6)])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[(41,35),(41,49)],[],[(1,0x80200000800000008020000080000),(2,0x8040000c800000008040000c80000),(4,0x7010f000400000007010f000400000),(8,0x7000e003700000007000e0037000000),(16,0x1080000ffc8000001080000ffc80000),(32,0x30fef0000000000030fef000000000)])
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_P : List Nat := [3,7,12,6,405,10,2,0,1,31,348,349,9,23,29,34,11,16,17,19,21,24,25,27,30,41,32,33,35,36,37,38,39,40,4,5,8,13,14,15,18,20,22,26,28]
noncomputable def b17_D8 : List StD := ([
([w0,w1,w2,w3,w4,w68],0x107070501901901907050501901801801801819018)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
noncomputable def b17_D7 : List StD := ([
([w0,w21,w1,w2,w3,w4,w68],0x10000000020121b00714d0120401194c501000014b001815),
([w0,w1,w2,w3,w22,w4,w68],0x100290425000100060604290204041b2060001d45001d6041d),
([w23,w0,w1,w2,w3,w4,w68],0x100000001302035013000014e01071301304019130101),
([w24,w0,w1,w2,w3,w4,w68],0x1000000600203500000600474f020106040181),
([w0,w130,w1,w2,w3,w4,w68],0x1000300002b01250202a0172b504013501912a0100001580101),
([w0,w1,w2,w3,w4,w145,w68],0x10475900100300060000404250300018100060),
([w146,w0,w1,w2,w3,w4,w68],0x100030000012502000002c00715a040201912c0101185),
([w131,w0,w1,w2,w3,w4,w68],0x100000002d0425030600006045b0472d01030604041815),
([w0,w1,w2,w73,w3,w4,w68],0x1002e021c0372e502030001e01e350030035000003181501e0),
([w0,w1,w2,w3,w4,w74,w68],0x10725c003002021c002f0000241500000218150002f0),
([w75,w0,w1,w2,w3,w4,w68],0x1000250000030000003800735d0203019338030181),
([w76,w0,w1,w2,w3,w4,w68],0x100390250001f000000001f007239030201921f0410181)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
noncomputable def b17_D6 : List StD := ([
([w1,w49,w2,w3,w4,w68],0x1000000000011a0020300),
([w0,w1,w51,w3,w4,w68],0x1000000002031b0000013b0),
([w54,w1,w2,w3,w4,w68],0x1000000000000001a0),
([w0,w1,w2,w3,w137,w4,w68],0x10075000000000020400000000),
([w0,w1,w2,w3,w137,w68],0x102850000060428042030600006043c),
([w380,w0,w1,w2,w3,w68],0x10000000006000000),
([w23,w24,w0,w2,w4,w68],0x1000000600000000031b),
([w0,w1,w2,w3,w184,w4,w68],0x10004003000000001010000181000),
([w138,w0,w1,w2,w3,w4],0x100000000013d000000),
([w0,w130,w2,w3,w145,w68],0x1000300001041500000060),
([w381,w1,w2,w3,w4,w68],0x100000000202000001a0),
([w146,w131,w0,w2,w3,w68],0x1000000600004000010415),
([w382,w1,w2,w3,w4,w68],0x1000000000000001a0),
([w1,w2,w3,w198,w4,w68],0x10000000001a000000),
([w0,w2,w3,w383,w4,w68],0x1000400000006000006),
([w384,w0,w2,w3,w4,w68],0x1000000000013e00000),
([w0,w1,w3,w279,w4,w68],0x100000000000003f500),
([w96,w0,w1,w2,w3,w4],0x100000000048000000),
([w200,w1,w2,w3,w4,w68],0x1000000000000001a0),
([w0,w201,w2,w3,w4,w68],0x10003000000000001490),
([w202,w0,w2,w3,w4,w68],0x10000000000600000),
([w75,w76,w0,w1,w2,w68],0x1000004a000000000021c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
noncomputable def b17_D5 : List StD := ([
([w385,w0,w1,w2,w3,w4],0x1000000000000000),
([w385,w0,w1,w2,w3,w137],0x1000000000000000),
([w386,w0,w2,w3,w68],0x10000006000013a),
([w1,w3,w279,w387,w4,w68],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
def b17_D4 : List StD := []
theorem b17_I4 : LevelN true b17_T 4 b17_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C5x0 : levelOK true b17_T b17_t 4 (b17_D4.map Prod.fst) ((b17_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I5 : LevelN true b17_T 5 b17_D5 := levelStep b17_B b17_W b17_I4 (chunks 16 b17_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C6x0 : levelOK true b17_T b17_t 5 (b17_D5.map Prod.fst) ((b17_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C6x1 : levelOK true b17_T b17_t 5 (b17_D5.map Prod.fst) ((b17_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I6 : LevelN true b17_T 6 b17_D6 := levelStep b17_B b17_W b17_I5 (chunks 16 b17_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C6x0
  · exact b17_C6x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C7x0 : levelOK true b17_T b17_t 6 (b17_D6.map Prod.fst) ((b17_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I7 : LevelN true b17_T 7 b17_D7 := levelStep b17_B b17_W b17_I6 (chunks 16 b17_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C7x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C8x0 : levelOK true b17_T b17_t 7 (b17_D7.map Prod.fst) ((b17_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I8 : LevelN true b17_T 8 b17_D8 := levelStep b17_B b17_W b17_I7 (chunks 16 b17_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C8x0
  ))
theorem b17_L : LowN true b17_R b17_T 9 := lowSearch b17_B b17_I8 (by decide +kernel)
def b18_T : Nat := 0xfefafcf8ee000000fefafcf8ee000000
def b18_R : List Nat := [0, 1, 2, 3, 4, 5]
def b18_E : List (Nat × Nat × Nat) := [(0,24,25),(1,24,26),(2,32,36),(3,17,25),(4,9,25),(5,3,35)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN false b18_R b18_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]) := mkSlice (w:=0) b18_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b18_S1 : SliceN false b18_R b18_T (0xff00ff00ff00ff00,5,[0, 2, 1, 5, 4]) := mkSlice (w:=8) b18_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b18_S2 : SliceN false b18_R b18_T (0xffff0000ffff0000,5,[1, 2, 0, 5, 3]) := mkSlice (w:=16) b18_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b18_S3 : SliceN false b18_R b18_T (0xffffffff00000000,5,[3, 4, 0, 1, 2]) := mkSlice (w:=32) b18_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b18_S4 : SliceN false b18_R b18_T (0x4444444444444444,4,[2, 4, 3, 5]) := mkSlice (w:=2) b18_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b18_S5 : SliceN false b18_R b18_T (0x2222222222222222,4,[2, 3, 4, 5]) := mkSlice (w:=1) b18_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b18_S6 : SliceN false b18_R b18_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4, 5]) := mkSlice (w:=1) b18_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b18_S7 : SliceN false b18_R b18_T (0x5500550055005500,4,[2, 4, 1, 5]) := mkSlice (w:=8) b18_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b18_S8 : SliceN false b18_R b18_T (0xc0c0c0c0c0c0c0c,4,[0, 4, 3, 5]) := mkSlice (w:=2) b18_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b18_S9 : SliceN false b18_R b18_T (0x3333000033330000,4,[2, 3, 0, 5]) := mkSlice (w:=16) b18_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b18_S10 : SliceN false b18_R b18_T (0xf000f000f000f00,4,[0, 5, 1, 4]) := mkSlice (w:=8) b18_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b18_S11 : SliceN false b18_R b18_T (0xf0f00000f0f0000,4,[1, 5, 0, 3]) := mkSlice (w:=16) b18_B b3_B (lower_down b3_L) (by decide +kernel)
def b18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]),(0xff00ff00ff00ff00,5,[0, 2, 1, 5, 4]),(0xffff0000ffff0000,5,[1, 2, 0, 5, 3]),(0xffffffff00000000,5,[3, 4, 0, 1, 2]),(0x4444444444444444,4,[2, 4, 3, 5]),(0x2222222222222222,4,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,4,[1, 3, 4, 5]),(0x5500550055005500,4,[2, 4, 1, 5]),(0xc0c0c0c0c0c0c0c,4,[0, 4, 3, 5]),(0x3333000033330000,4,[2, 3, 0, 5]),(0xf000f000f000f00,4,[0, 5, 1, 4]),(0xf0f00000f0f0000,4,[1, 5, 0, 3])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN false b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,b18_S1,b18_S2,b18_S3,b18_S4,b18_S5,b18_S6,b18_S7,b18_S8,b18_S9,b18_S10,b18_S11,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(0,[(0,0,1)]),(1,[]),(2,[]),(3,[]),(5,[]),(6,[]),(0,[(0,0,2)]),(7,[]),(0,[(0,0,3)]),(0,[(0,0,4)]),(0,[(0,1,2)]),(9,[]),(8,[]),(0,[(0,1,3)]),(0,[(0,1,4)]),(0,[(0,2,3)]),(10,[]),(0,[(0,2,4)]),(0,[(0,3,4)]),(11,[])]
def b18_t : Tabs := (b18_C.map (mkCut false b18_Z),[(42,41),(26,23),(26,15),(25,56),(25,23),(25,15),(26,56),(42,50),(26,50),(25,41)],[(49,15,41,25,23,35),(42,23,50,25,15,35),(35,28,50,25,41,26),(49,28,56,25,23,36),(26,41,28,35,15,25),(35,28,41,26,23,36),(35,28,50,25,15,36),(25,50,28,35,23,26),(25,50,28,49,23,26)],[(1,0x20a000822000000020a000822000000),(2,0x4000c084400000004000c0844000000),(4,0x10503070000000001050307000000000),(8,0x4000400ee00000004000400ee000000),(16,0x2020000ee00000002020000ee000000),(32,0x10fafcf80000000010fafcf800000000)])
theorem b18_W : TabsP false b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_P : List Nat := [1,6,405,3,4,0,5,9,7,13,379,377,14,378,348,382,383,380,17,349,18,353,356,357,8,10,12,15,2,350,11,351,352,16,354,355,19,20,385,21,381,384]
noncomputable def b18_D8 : List StD := ([
([w0,w1,w2,w3,w4,w68],0x1030303060606030303060303030603)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P 900 p.2 [])
noncomputable def b18_D7 : List StD := ([
([w5,w0,w1,w2,w3,w4,w68],0x100003d000002000100011f0170150140613d300),
([w0,w1,w6,w2,w3,w4,w68],0x100001900071b011e3011c3061020100100100202001f1),
([w13,w0,w1,w2,w3,w4,w68],0x1000039000001001002c4039007105100639010),
([w0,w1,w2,w3,w14,w4,w68],0x100459041e30402a00190019000023000018002c4002),
([w69,w0,w1,w2,w3,w4,w68],0x1028001803a00001000103e501803a010710018013a30130),
([w0,w1,w2,w3,w4,w143,w68],0x101b00001c0019019000020000003e5000),
([w71,w0,w1,w2,w3,w4,w68],0x100003f0000000481010100100510183063f010),
([w0,w1,w2,w3,w4,w68,w388],0x1001e001c00019607000200000048100020),
([w0,w21,w1,w2,w3,w4,w68],0x1002901a03b000201a049403b0720520023b300001002023),
([w0,w1,w2,w3,w22,w4,w68],0x1001b01e00001d00640000049400001000),
([w0,w130,w1,w2,w3,w4,w68],0x100003c000201a2e003c0720042063c000100002),
([w0,w1,w2,w3,w4,w145,w68],0x1055a0500051c302a01d01d000002e501a0001300001),
([w0,w132,w1,w2,w3,w4,w68],0x100004a0004b102020001a3042064a000000202),
([w0,w1,w2,w3,w4,w68,w389],0x1001e001c0001d60700004b100010100000),
([w0,w1,w2,w73,w3,w4,w68],0x101b01b04c4071c0002b02b02b062b002a01a0120001802a01200),
([w0,w1,w2,w3,w4,w74,w68],0x101b000004c402d06400001a00000180000),
([w0,w1,w2,w77,w3,w4,w68],0x1002f401b0051c004d00064d000012000001200),
([w0,w1,w2,w3,w4,w68,w78],0x1001b30002f4002d60700404230002900183000400),
([w0,w1,w2,w3,w81,w4,w68],0x1038500001b041c04e0064e0000120000012000),
([w0,w1,w2,w3,w4,w68,w82],0x100038501b3000650705001a30050005130028000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P 900 p.2 [])
noncomputable def b18_D6 : List StD := ([
([w0,w1,w150,w3,w4,w68],0x100004f00000200010001f1),
([w0,w1,w390,w2,w4,w68],0x1001900000201010010020201f),
([w0,w1,w152,w2,w3,w68],0x1001900000200101010202001),
([w0,w41,w2,w3,w4,w68],0x100401a0190000002001802c002),
([w0,w1,w2,w3,w391,w68],0x100001900000000000),
([w0,w392,w2,w3,w4,w68],0x1028001801d0000101001001801d01),
([w0,w1,w228,w3,w4,w68],0x101b001801e00000000000),
([w0,w1,w2,w393,w4,w68],0x1000402d000004000104001),
([w1,w49,w2,w3,w4,w68],0x1002901a019000020200201a001902),
([w0,w1,w51,w3,w4,w68],0x1001b01a01c00000000000),
([w186,w1,w2,w3,w4,w68],0x105001801d00002e01800000101),
([w0,w1,w2,w394,w4,w68],0x100001d00000000000),
([w0,w1,w2,w3,w395,w68],0x10005058000050200050002),
([w107,w1,w2,w3,w4,w68],0x1000070000010000400),
([w0,w108,w2,w3,w4,w68],0x10000700000000000),
([w0,w1,w2,w3,w110,w68],0x1002f007004000290000400),
([w117,w1,w2,w3,w4,w68],0x10000700000000000),
([w0,w118,w2,w3,w4,w68],0x1000070000500002000),
([w0,w1,w2,w120,w4,w68],0x10380007050005000028000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P 900 p.2 [])
def b18_D5 : List StD := []
theorem b18_I5 : LevelN false b18_T 5 b18_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C6x0 : levelOK false b18_T b18_t 5 (b18_D5.map Prod.fst) ((b18_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C6x1 : levelOK false b18_T b18_t 5 (b18_D5.map Prod.fst) ((b18_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18_I6 : LevelN false b18_T 6 b18_D6 := levelStep b18_B b18_W b18_I5 (chunks 16 b18_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C6x0
  · exact b18_C6x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C7x0 : levelOK false b18_T b18_t 6 (b18_D6.map Prod.fst) ((b18_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C7x1 : levelOK false b18_T b18_t 6 (b18_D6.map Prod.fst) ((b18_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18_I7 : LevelN false b18_T 7 b18_D7 := levelStep b18_B b18_W b18_I6 (chunks 16 b18_D7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C7x0
  · exact b18_C7x1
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
theorem b18_L : LowN false b18_R b18_T 9 := lowSearch b18_B b18_I8 (by decide +kernel)
def b19_T : Nat := 0xffaaa8a8f888a888fca8a8a8f8888888
def b19_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,12,28),(5,5,37),(6,13,77)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN false b19_R b19_T (0x33333333333333333333333333333333,9,[6, 0, 3, 4, 5, 2]) := mkSlice (w:=0) b19_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b19_S1 : SliceN false b19_R b19_T (0xff00ff00ff00ff00ff00ff00ff00ff00,9,[6, 5, 1, 2, 4, 0]) := mkSlice (w:=8) b19_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b19_S2 : SliceN false b19_R b19_T (0xffff0000ffff0000ffff0000ffff0000,8,[6, 5, 1, 2, 3, 0]) := mkSlice (w:=16) b19_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b19_S3 : SliceN false b19_R b19_T (0xffffffffffffffff,8,[5, 3, 4, 2, 1, 0]) := mkSlice (w:=0) b19_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b19_S4 : SliceN false b19_R b19_T (0xffffffffffffffff0000000000000000,9,[2, 5, 1, 4, 3, 0]) := mkSlice (w:=64) b19_B b18_B b18_L (by decide +kernel)
theorem b19_S5 : SliceN false b19_R b19_T (0x22222222222222222222222222222222,7,[3, 4, 6, 5, 2]) := mkSlice (w:=1) b19_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b19_S6 : SliceN false b19_R b19_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[4, 5, 6, 2, 1]) := mkSlice (w:=9) b19_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b19_S7 : SliceN false b19_R b19_T (0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[3, 6, 5, 2, 1]) := mkSlice (w:=17) b19_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b19_S8 : SliceN false b19_R b19_T (0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 4, 5, 2, 1]) := mkSlice (w:=65) b19_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b19_S9 : SliceN false b19_R b19_T (0x30303030303030303030303030303030,5,[6, 4, 5, 0, 3]) := mkSlice (w:=4) b19_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b19_S10 : SliceN false b19_R b19_T (0x33003300330033003300330033003300,7,[0, 5, 6, 4, 2]) := mkSlice (w:=8) b19_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b19_S11 : SliceN false b19_R b19_T (0x33330000333300003333000033330000,5,[0, 6, 5, 3, 2]) := mkSlice (w:=16) b19_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b19_S12 : SliceN false b19_R b19_T (0x33333333000000003333333300000000,5,[3, 6, 4, 0, 2]) := mkSlice (w:=32) b19_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b19_S13 : SliceN false b19_R b19_T (0x33333333333333330000000000000000,7,[0, 3, 4, 5, 2]) := mkSlice (w:=64) b19_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b19_S14 : SliceN false b19_R b19_T (0xf0f00000f0f00000f0f00000f0f0000,5,[3, 6, 5, 0, 1]) := mkSlice (w:=16) b19_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b19_S15 : SliceN false b19_R b19_T (0xf0f0f0f000000000f0f0f0f00000000,5,[3, 6, 4, 0, 1]) := mkSlice (w:=32) b19_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b19_S16 : SliceN false b19_R b19_T (0xf0f0f0f000000000f0f0f0f0,5,[6, 1, 4, 3, 0]) := mkSlice (w:=4) b19_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b19_S17 : SliceN false b19_R b19_T (0xff000000ff000000ff000000ff000000,5,[0, 6, 5, 1, 2]) := mkSlice (w:=24) b19_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b19_S18 : SliceN false b19_R b19_T (0xff00ff0000000000ff00ff00,5,[6, 1, 4, 2, 0]) := mkSlice (w:=8) b19_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b19_S19 : SliceN false b19_R b19_T (0xff00ff0000000000ff00ff0000000000,5,[6, 1, 2, 0, 4]) := mkSlice (w:=40) b19_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b19_S20 : SliceN false b19_R b19_T (0xff00ff00ff00ff00,7,[5, 0, 4, 2, 1]) := mkSlice (w:=8) b19_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b19_S21 : SliceN false b19_R b19_T (0xff00ff00ff00ff000000000000000000,5,[1, 5, 2, 4, 0]) := mkSlice (w:=72) b19_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b19_S22 : SliceN false b19_R b19_T (0xffff0000ffff0000,7,[5, 0, 3, 2, 1]) := mkSlice (w:=16) b19_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b19_S23 : SliceN false b19_R b19_T (0xffff0000ffff00000000000000000000,5,[1, 2, 5, 3, 0]) := mkSlice (w:=80) b19_B b15_B (lower_down b15_L) (by decide +kernel)
def b19_Z : List SliceD := [(0x33333333333333333333333333333333,9,[6, 0, 3, 4, 5, 2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[6, 5, 1, 2, 4, 0]),(0xffff0000ffff0000ffff0000ffff0000,8,[6, 5, 1, 2, 3, 0]),(0xffffffffffffffff,8,[5, 3, 4, 2, 1, 0]),(0xffffffffffffffff0000000000000000,9,[2, 5, 1, 4, 3, 0]),(0x22222222222222222222222222222222,7,[3, 4, 6, 5, 2]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[4, 5, 6, 2, 1]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[3, 6, 5, 2, 1]),(0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 4, 5, 2, 1]),(0x30303030303030303030303030303030,5,[6, 4, 5, 0, 3]),(0x33003300330033003300330033003300,7,[0, 5, 6, 4, 2]),(0x33330000333300003333000033330000,5,[0, 6, 5, 3, 2]),(0x33333333000000003333333300000000,5,[3, 6, 4, 0, 2]),(0x33333333333333330000000000000000,7,[0, 3, 4, 5, 2]),(0xf0f00000f0f00000f0f00000f0f0000,5,[3, 6, 5, 0, 1]),(0xf0f0f0f000000000f0f0f0f00000000,5,[3, 6, 4, 0, 1]),(0xf0f0f0f000000000f0f0f0f0,5,[6, 1, 4, 3, 0]),(0xff000000ff000000ff000000ff000000,5,[0, 6, 5, 1, 2]),(0xff00ff0000000000ff00ff00,5,[6, 1, 4, 2, 0]),(0xff00ff0000000000ff00ff0000000000,5,[6, 1, 2, 0, 4]),(0xff00ff00ff00ff00,7,[5, 0, 4, 2, 1]),(0xff00ff00ff00ff000000000000000000,5,[1, 5, 2, 4, 0]),(0xffff0000ffff0000,7,[5, 0, 3, 2, 1]),(0xffff0000ffff00000000000000000000,5,[1, 2, 5, 3, 0])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN false b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,b19_S1,b19_S2,b19_S3,b19_S4,b19_S5,b19_S6,b19_S7,b19_S8,b19_S9,b19_S10,b19_S11,b19_S12,b19_S13,b19_S14,b19_S15,b19_S16,b19_S17,b19_S18,b19_S19,b19_S20,b19_S21,b19_S22,b19_S23,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(5,[]),(6,[]),(3,[]),(13,[]),(2,[]),(4,[(0,0,5)]),(4,[(1,0,5)]),(4,[(0,4,5)]),(20,[]),(22,[]),(4,[(0,3,5)]),(4,[(0,1,5)]),(4,[(1,1,5)]),(10,[]),(4,[(0,0,4)]),(0,[(0,3,5)]),(1,[(0,3,4)]),(4,[(0,0,3)]),(0,[(1,3,5)]),(1,[(1,3,4)]),(0,[(0,4,5)]),(1,[(0,1,3)]),(4,[(0,0,1)]),(0,[(1,4,5)]),(1,[(1,1,3)]),(4,[(1,0,1)]),(4,[(0,3,4)]),(4,[(0,1,4)]),(0,[(0,3,4)]),(1,[(0,1,4)]),(4,[(0,1,3)]),(0,[(1,3,4)]),(1,[(1,1,4)]),(14,[]),(15,[]),(13,[(0,0,4)]),(7,[]),(22,[(1,1,4)]),(13,[(0,0,2)]),(16,[]),(13,[(0,0,3)]),(5,[(0,1,4)]),(6,[(0,0,3)]),(6,[(1,0,3)]),(5,[(0,3,4)]),(6,[(0,1,3)]),(3,[(0,0,3)]),(5,[(1,3,4)]),(6,[(1,1,3)]),(3,[(1,0,3)]),(5,[(0,2,4)]),(6,[(0,2,3)]),(5,[(0,1,3)]),(6,[(0,0,1)]),(6,[(1,0,1)]),(6,[(0,0,2)]),(6,[(0,1,2)]),(3,[(0,3,5)]),(6,[(1,3,4)]),(4,[(0,0,5),(0,4,6)]),(5,[(0,0,4)]),(20,[(0,1,3)]),(4,[(0,0,5),(0,3,6)]),(22,[(0,1,3)]),(4,[(0,0,5),(0,1,6)]),(4,[(0,0,5),(1,1,6)]),(19,[]),(2,[(0,1,5)]),(3,[(0,0,5)]),(2,[(1,2,3)]),(3,[(1,3,4)]),(2,[(1,1,2)]),(4,[(0,0,5),(0,0,4)]),(4,[(0,0,5),(0,0,3)]),(2,[(1,1,3)]),(4,[(0,0,5),(1,0,1)]),(2,[(0,1,4)]),(9,[]),(3,[(1,3,5)]),(22,[(1,1,3)]),(4,[(1,0,5),(0,3,6)]),(4,[(1,0,5),(0,1,6)]),(5,[(1,1,3)]),(5,[(0,1,2)]),(5,[(0,2,3)]),(20,[(0,1,2)]),(4,[(0,4,5),(0,3,6)]),(2,[(0,4,5)]),(5,[(0,0,1)]),(4,[(0,4,5),(0,1,6)]),(5,[(0,0,3)]),(20,[(0,0,1)]),(6,[(1,0,4)]),(6,[(1,1,4)]),(3,[(1,0,4)]),(6,[(1,2,4)]),(4,[(0,4,5),(0,3,4)]),(4,[(0,3,5),(0,0,6)]),(4,[(0,3,5),(1,0,6)]),(4,[(0,3,5),(0,4,6)]),(22,[(0,0,1)]),(4,[(0,3,5),(0,1,6)]),(22,[(1,0,1)]),(4,[(0,3,5),(1,1,6)]),(4,[(0,3,5),(0,3,4)]),(4,[(1,3,5)]),(22,[(1,0,3)]),(4,[(0,1,5),(0,0,6)]),(18,[]),(4,[(0,1,5),(1,0,6)]),(4,[(0,1,5),(0,4,6)]),(4,[(0,1,5),(1,4,6)]),(5,[(1,0,3)]),(4,[(0,1,5),(0,3,6)]),(4,[(0,1,5),(1,0,1)]),(4,[(0,1,5),(0,1,4)]),(4,[(0,1,5),(0,1,3)]),(5,[(1,1,4)]),(4,[(1,1,5),(0,0,6)]),(4,[(1,1,5),(0,3,6)]),(8,[]),(12,[]),(20,[(1,3,4)]),(22,[(1,3,4)]),(20,[(1,0,4)]),(22,[(1,0,4)]),(20,[(0,0,3)]),(22,[(0,0,3)]),(20,[(1,0,3)]),(13,[(0,1,4)]),(13,[(0,2,4)]),(10,[(0,3,4)]),(13,[(0,3,4)]),(10,[(0,1,4)]),(17,[]),(13,[(0,1,3)]),(10,[(0,1,3)]),(13,[(0,2,3)]),(4,[(1,0,3)]),(10,[(1,3,4)]),(4,[(1,1,3)]),(4,[(0,0,4),(0,5,6)]),(4,[(0,0,4),(1,2,6)]),(4,[(0,0,4),(0,3,6)]),(20,[(0,2,3)]),(23,[]),(4,[(0,0,4),(0,1,6)]),(4,[(0,0,4),(1,1,6)]),(22,[(0,2,3)]),(4,[(0,0,4),(0,0,1)]),(4,[(0,0,4),(0,3,4)]),(4,[(0,0,4),(0,1,4)]),(4,[(0,0,3),(0,5,6)]),(1,[(0,3,4),(1,2,6)]),(4,[(0,0,3),(0,4,6)]),(4,[(0,0,3),(0,1,6)]),(0,[(0,3,5),(0,4,6)]),(4,[(0,0,3),(1,1,6)]),(1,[(0,3,4),(1,1,6)]),(1,[(0,3,4),(1,0,6)]),(0,[(0,3,5),(0,3,4)]),(1,[(0,3,4),(0,1,4)]),(4,[(0,0,3),(0,1,3)]),(0,[(1,3,5),(0,1,6)]),(0,[(1,3,5),(0,2,6)]),(0,[(1,3,5),(0,4,6)]),(1,[(1,3,4),(0,1,6)]),(0,[(1,3,5),(0,0,6)]),(4,[(0,0,1),(0,5,6)]),(4,[(0,0,1),(1,2,6)]),(1,[(0,1,3),(1,2,6)]),(4,[(0,0,1),(0,4,6)]),(4,[(0,0,1),(0,3,6)]),(1,[(0,1,3),(1,0,6)]),(4,[(0,0,1),(0,1,3)]),(0,[(0,4,5),(0,3,4)]),(0,[(1,4,5),(0,1,6)]),(4,[(1,0,1),(0,5,6)]),(10,[(1,1,4)]),(0,[(1,4,5),(0,2,6)]),(4,[(1,0,1),(0,4,6)]),(0,[(1,4,5),(0,3,6)]),(1,[(1,1,3),(0,4,6)]),(4,[(1,0,1),(0,3,6)]),(0,[(1,4,5),(0,0,6)]),(4,[(0,3,4),(0,5,6)]),(22,[(0,1,2)]),(20,[(1,2,4)]),(22,[(1,2,4)]),(13,[(0,1,2)]),(4,[(0,3,4),(0,0,6)]),(20,[(1,2,3)]),(22,[(1,2,3)]),(4,[(0,3,4),(1,0,6)]),(20,[(0,0,2)]),(4,[(0,3,4),(0,1,6)]),(22,[(0,0,2)]),(20,[(1,0,2)]),(22,[(1,0,2)]),(4,[(0,3,4),(1,1,6)]),(4,[(0,3,4),(0,1,3)]),(4,[(0,1,4),(0,5,6)]),(4,[(0,1,4),(0,0,6)]),(4,[(0,1,4),(1,0,6)]),(4,[(0,1,4),(0,3,6)]),(11,[]),(6,[(1,2,3)]),(4,[(1,0,4)]),(6,[(1,1,2)]),(4,[(1,1,4)]),(4,[(0,1,3),(0,5,6)]),(4,[(0,1,3),(1,2,6)]),(4,[(0,1,3),(0,0,6)]),(1,[(0,1,4),(1,3,6)]),(4,[(0,1,3),(1,0,6)]),(4,[(0,1,3),(0,4,6)]),(0,[(1,3,4),(0,5,6)]),(1,[(1,1,4),(0,3,6)]),(10,[(1,1,3)]),(3,[(1,4,5),(0,0,6)]),(6,[(1,0,3),(0,1,5)]),(20,[(1,1,4)]),(6,[(0,1,3),(1,4,5)]),(3,[(0,0,3),(1,4,6)]),(5,[(1,3,4),(0,1,5)]),(6,[(1,1,3),(0,0,5)]),(5,[(1,3,4),(0,2,5)]),(4,[(0,0,5),(0,4,6),(1,2,7)]),(6,[(0,0,3),(1,4,5)]),(21,[]),(4,[(0,0,5),(0,1,6),(1,2,7)]),(4,[(0,0,5),(1,3,6)]),(2,[(1,1,2),(0,5,6)]),(2,[(1,1,3),(0,4,6)]),(4,[(0,0,5),(1,0,1),(0,4,7)]),(4,[(0,0,5),(1,0,1),(0,3,7)]),(20,[(1,1,3)]),(20,[(0,1,2),(1,0,5)]),(3,[(1,0,4),(0,5,6)]),(4,[(0,3,5),(0,1,6),(1,2,7)]),(3,[(1,3,4),(0,5,6)]),(4,[(1,3,5),(0,0,6)]),(4,[(1,3,5),(0,4,6)]),(4,[(1,3,5),(0,1,6)]),(5,[(1,3,4),(0,0,5)]),(4,[(0,1,5),(0,0,6),(1,2,7)]),(20,[(0,0,1),(1,2,5)]),(4,[(0,1,5),(1,4,6),(1,0,1)]),(4,[(0,1,5),(1,4,6),(0,1,3)]),(10,[(0,0,4)]),(4,[(0,1,5),(1,0,1),(0,4,7)]),(4,[(0,1,5),(1,0,1),(0,3,7)]),(22,[(0,0,1),(1,2,5)]),(5,[(1,1,4),(0,0,5)]),(5,[(1,1,4),(0,3,5)]),(5,[(1,1,4),(0,2,5)]),(20,[(1,0,1)]),(20,[(1,3,4),(0,1,5)]),(22,[(1,3,4),(0,1,5)]),(20,[(1,0,4),(0,1,5)]),(22,[(1,0,4),(0,1,5)]),(20,[(0,0,3),(1,4,5)]),(22,[(0,0,3),(1,4,5)]),(19,[(1,1,2)]),(5,[(0,1,4),(1,2,5)]),(22,[(1,3,4),(0,2,5)]),(20,[(1,3,4),(0,2,5)]),(3,[(1,3,4),(0,0,6)]),(5,[(0,0,2)]),(4,[(1,0,3),(0,5,6)]),(4,[(1,0,3),(0,3,4)]),(4,[(1,0,3),(0,4,6)]),(10,[(1,3,4),(0,1,5)]),(4,[(1,0,3),(0,1,6)]),(10,[(1,3,4),(0,2,5)]),(4,[(1,1,3),(0,5,6)]),(4,[(1,1,3),(0,0,6)]),(4,[(1,1,3),(0,4,6)]),(4,[(0,0,4),(1,2,6),(0,5,7)]),(4,[(0,0,4),(1,2,6),(0,3,4)]),(4,[(0,0,4),(0,3,6),(1,2,7)]),(6,[(0,0,3),(1,1,5)]),(4,[(0,0,4),(0,3,6),(1,1,7)]),(20,[(0,2,3),(1,4,5)]),(20,[(0,2,3),(1,0,5)]),(4,[(0,0,4),(0,1,6),(1,2,7)]),(1,[(1,1,3),(0,1,3)]),(4,[(0,0,4),(1,1,6),(0,4,7)]),(4,[(0,0,4),(1,1,6),(0,3,7)]),(4,[(0,0,4),(1,1,6),(0,3,4)]),(20,[(1,0,3),(0,2,5)]),(4,[(0,0,4),(0,0,1),(1,2,7)]),(6,[(0,0,3),(1,2,5)]),(1,[(0,3,4),(1,2,6),(1,0,6)]),(1,[(0,3,4),(1,2,6),(1,0,7)]),(4,[(0,0,3),(0,4,6),(1,2,7)]),(4,[(0,0,3),(0,4,6),(1,1,7)]),(4,[(0,0,3),(0,1,6),(1,2,7)]),(4,[(0,0,3),(1,1,6),(0,3,7)]),(22,[(1,0,3),(0,2,5)]),(4,[(0,0,3),(0,1,3),(1,6,7)]),(10,[(1,3,4),(0,0,5)]),(4,[(0,0,1),(0,5,6),(1,2,7)]),(6,[(0,1,3),(1,2,5)]),(4,[(0,0,1),(1,2,6),(0,5,7)]),(0,[(0,4,5),(0,3,6)]),(1,[(0,1,3),(1,2,6),(1,0,7)]),(4,[(0,0,1),(1,2,6),(0,1,3)]),(4,[(0,0,1),(0,4,6),(1,2,7)]),(4,[(0,0,1),(0,3,6),(1,2,7)]),(4,[(1,0,1),(0,4,6),(0,3,6)]),(20,[(0,1,4)]),(22,[(0,1,4)]),(4,[(0,3,4),(0,0,6),(1,2,7)]),(22,[(0,2,3),(1,4,5)]),(4,[(0,3,4),(0,0,6),(1,1,7)]),(22,[(0,2,3),(1,0,5)]),(4,[(0,3,4),(0,1,6),(1,2,7)]),(4,[(0,3,4),(0,1,3),(1,2,7)]),(4,[(0,3,4),(0,1,3),(1,0,7)]),(4,[(0,1,4),(0,0,6),(1,2,7)]),(13,[(0,0,1)]),(3,[(0,0,4)]),(4,[(1,0,4),(0,5,6)]),(4,[(1,0,4),(0,1,6)]),(4,[(1,1,4),(0,5,6)]),(4,[(1,1,4),(0,0,6)]),(4,[(0,1,3),(1,2,6),(0,5,7)]),(0,[(0,3,4),(0,5,6)]),(4,[(0,1,3),(0,0,6),(1,2,7)]),(4,[(0,1,3),(1,0,6),(0,4,7)]),(1,[(1,1,4),(0,3,6),(1,2,7)]),(4,[(0,1,5),(1,4,6),(1,0,1),(0,7,8)]),(4,[(0,1,5),(1,4,6),(1,0,1),(0,3,8)]),(6,[(1,0,1),(0,0,1)]),(13,[(1,3,4),(0,2,5)]),(4,[(1,0,3),(0,3,4),(0,1,6)]),(4,[(1,0,3),(0,1,6),(1,2,7)]),(1,[(1,1,3),(0,1,3),(1,2,7)]),(1,[(1,1,3),(0,1,3),(0,4,6)]),(4,[(1,0,1),(0,3,6),(1,0,7)]),(4,[(1,1,4),(0,0,6),(1,2,7)]),(3,[(0,0,4),(1,3,6)]),(13,[(0,2,3),(1,4,5)]),(1,[(1,1,3),(0,1,3),(1,2,7),(0,4,6)])]
def b19_t : Tabs := (b19_C.map (mkCut false b19_Z),[(3,110),(28,13),(58,110),(28,57),(113,85),(28,110),(28,89),(3,118),(37,57),(37,85),(120,89),(120,105),(3,13),(28,90),(3,57),(120,90),(120,110),(37,13),(28,118),(58,118),(77,105),(113,89),(58,57),(77,110),(77,85),(3,89),(120,118),(3,85),(77,89)],[(77,118,110,3,85,28),(113,110,118,3,105,28),(37,90,118,3,13,58),(113,110,118,3,105,58),(37,90,110,3,57,28),(37,90,118,3,57,28),(58,85,57,3,118,28),(113,90,118,3,85,58),(58,85,118,28,90,37),(58,13,57,3,110,28),(77,90,110,3,89,28),(113,13,105,28,57,77),(77,118,110,3,85,58),(58,89,57,3,90,120),(58,105,57,3,110,113),(28,105,57,37,13,113),(28,105,57,77,13,113),(58,13,57,3,90,37),(77,57,105,28,13,113),(77,57,89,28,13,113),(113,13,85,37,57,77),(77,57,89,37,13,113),(113,13,118,37,57,77),(58,13,57,3,118,28),(77,90,110,3,85,28),(113,90,118,3,105,58),(120,13,110,28,57,77),(120,13,118,28,57,77)],[(1,0xaaa8a80888a88800a8a8a808888888),(2,0x808088808880c08080808888888),(4,0x2020700020003020202070000000),(8,0x55000000700020005400000070000000),(16,0x57020000500000005400000070000000),(32,0x7220020000000000420202000000000),(64,0x3020000000020000000000000000000)])
theorem b19_W : TabsP false b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_P : List Nat := [377,405,42,36,37,3,80,378,351,352,379,124,383,4,7,16,12,50,5,388,111,69,11,2,395,386,47,247,6,227,356,348,353,51,381,44,55,350,384,184,63,182,357,39,1,46,23,109,137,131,0,56,27,139,85,97,91,49,358,73,60,52,31,26,172,77,18,362,48,136,128,57,71,183,173,186,187,385,126,125,93,28,120,185,22,25,103,24,293,225,66,135,32,70,226,361,8,14,355,390,90,181,133,391,363,134,360,229,366,45,130,123,127,72,19,380,40,368,35,349,397,168,105,179,74,64,365,98,96,20,167,159,387,367,169,371,79,87,53,370,21,228,256,302,82,161,94,33,34,13,170,129,156,265,364,221,17,30,216,236,178,88,29,223,86,257,81,95,61,163,115,148,372,145,138,15,369,132,142,214,264,114,219,141,9,232,150,294,151,267,140,10,266,166,197,58,310,241,258,283,199,375,276,176,59,233,300,382,76,389,146,152,401,288,217,43,38,158,177,220,314,147,376,243,396,231,285,402,301,65,67,68,119,149,153,160,165,143,403,270,269,284,75,209,190,104,112,118,274,290,291,162,275,307,309,222,62,234,354,359,189,107,117,393,392,394,195,201,154,198,203,333,164,340,400,92,99,194,200,101,106,271,180,202,206,279,286,287,325,54,306,337,374,277,224,235,89,121,196,289,191,211,41,398,253,254,260,263,341,313,208,78,259,84,262,404,308,315,331,282,321,342,345,399,239,268,373,272,278,329,83,122,192,212,347,255,338,281,330,295,298,299,305,311,312,343,334,346,244,246,249,261,273,280,155,157,171,174,175,327,328,108,210,335,336,339,344,230,237,238,240,242,245,248,250,251,252,292,296,297,303,304,316,317,318,319,320,322,323,324,326,332,100,102,110,113,116,144,188,193,204,205,207,213,215,218]
noncomputable def b19_D11 : List StD := ([
([w0,w1,w2,w3,w4,w68,w210],0x1038203820205d205d205d20382020205d206b38206b206b206b5d06b20382020205d20206b2)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P 900 p.2 [])
noncomputable def b19_D10 : List StD := ([
([w0,w1,w6,w2,w3,w4,w68,w210],0x103d203d20201e01e01e03d2020201e062b062062061e06206b06b06b06b06b00606060606006b),
([w9,w0,w1,w2,w3,w4,w68,w210],0x101c9201c920201c9201e201e201c92020201e201c962062062061e06201c9206206201e06480602b381c920201f201e200620),
([w0,w1,w2,w10,w3,w4,w68,w210],0x102f9202f920201e01e01e062b06206201e02f92020201e0060606060606060606060048606),
([w13,w0,w1,w2,w3,w4,w68,w210],0x103882f03882f0205d05d05d203882f020205d06388206206205d06201e01e01e05d01e0601e2b01e201e2001e201e6b0),
([w69,w0,w1,w2,w3,w4,w68,w210],0x102ae2902901f202ae2901e201f202ae290201f201e202ae6206201f6061e06202ae2906201f1f801e0620602b38292ae02001e2020620),
([w0,w1,w2,w3,w4,w143,w68,w210],0x1029029201f201f01f001e01e01e201f0290201f201f01e0606066b01f06060606001f81f060606),
([w71,w0,w1,w2,w3,w4,w68,w210],0x101ca201ca20201ca201e201e201ca2020201e201ca62062062061e06201ca2048606201e0620602b381ca2001f205d1e2020620),
([w0,w1,w2,w3,w4,w68,w388,w210],0x1062b202e82002e820620201e01e01e01e02e82062020201e06066b06060606060048606060606),
([w396,w0,w1,w2,w3,w4,w68,w210],0x102b02b02902b02f02f0380202902f03806202902f06203806202901e06206002b202902f02b202b20),
([w0,w1,w2,w18,w3,w4,w68,w210],0x103d203d20202820282028203d2b20201f2028203d202020282006b06b206b06b006b06206206206206206206b),
([w0,w1,w2,w3,w4,w145,w68,w210],0x102902901f201f01f0029028201f201f20290201f201f028206b06b006b06b06b02906201f201f06206206b),
([w0,w1,w2,w3,w4,w68,w389,w210],0x103d2b203d2003d201f202028202820282028203d2020202028206b006b06b06b06b206206206206206206206b),
([w0,w1,w2,w3,w4,w68,w397],0x1038038020380282028203802020282006b06b06b06b03806206206206206b),
([w0,w1,w25,w2,w3,w4,w68,w210],0x102bd2f02bd2f0205d05d205d202bd2f020205d02bd2f0201f2000282bd20282028205d0282028201e2f01e201e205d01e201e201e28),
([w0,w1,w147,w2,w3,w4,w68,w210],0x1028a2902901f201eb2901eb201eb2028a290201f4e01eb20382928a202001eb20018b28a2018b2018b1f018b1eb018b2018b202928a0201f201eb202062018b2),
([w0,w1,w2,w3,w4,w148,w68,w210],0x1029029201f201f01f002901ad201f201f202902004e1f01ad20292029d201f6b01f029d1ad029d20290201f201f01ad202029d2),
([w0,w1,w211,w2,w3,w4,w68,w210],0x101ae201ae20201b8201b8201b8201ae20191a20201b820382b1ae2001f201b82005f1ae205f205f205f1b805f205f201ae2020201b820206205f2),
([w0,w1,w2,w3,w4,w68,w212,w210],0x101aa2b201aa2001aa201f20206d206d206d206d201aa200191a20206d201881aa201882018820188201886d0188201aa2062020206d20201882),
([w0,w1,w398,w2,w3,w4,w68,w210],0x102b02b02902b02f02f0380202902f002b202902f003803d202902f03d202b202b0202902f0202b603d2),
([w0,w1,w2,w73,w3,w4,w68,w210],0x102cb2f02f1f01f205d2905d05d02cb2f020002cb2f0201f205d2020282cb2028201f28205d0282028201e2f01e201f205d201e201e201e28),
([w0,w1,w2,w77,w3,w4,w68,w210],0x102be2f02be2f0205d05d05d02be2f001f2002be2f020205d2020282be20282028205d0282028201e2f01e201e205d01e201e201e28),
([w0,w1,w2,w399,w3,w4,w68,w210],0x102b02b02905d05d029002b202900380202905d02b2038028202905d02b2028202b01e202905d02b601e201e28),
([w0,w1,w2,w3,w81,w4,w68,w210],0x102ac2902901f4902ac290001bd2901bd201bd201bd202ac290201f20201bd207f2ac207f207f1f07f207f1bd07f20292ac0201f206201bd20207f2),
([w0,w1,w2,w3,w4,w68,w82,w210],0x1029029001f00491f02901f201ef201f02901f20201f01ef2029201f6b02ad201f02ad1ef02ad202901f20201f01ef20202ad2),
([w0,w1,w2,w3,w400,w4,w68,w210],0x1038038029002b2002b02f02f02f02b0202902b202f03803d202902b202f03d202b0202902b602f0203d2),
([w0,w1,w2,w3,w4,w401,w68,w210],0x10380003802902902b02f02f02f02b0202b202902f03803d202b202902f03d202b0202b602902f0203d2)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P 900 p.2 [])
noncomputable def b19_D9 : List StD := ([
([w0,w1,w402,w2,w3,w4,w68,w210],0x1010104101e01e01e03b940504201e02b3843b9045201f4201e006060606060606060606060606),
([w0,w1,w152,w2,w3,w4,w68,w210],0x104df1ed01ed0101e01e01e01ed4df010101e02b385c1ed012001e01206060606060606060606060606),
([w0,w1,w403,w2,w3,w4,w68,w210],0x103b8320101201e01e01e010320101e02b3833b80011f201e03206060606060606060606060606),
([w0,w1,w6,w147,w2,w3,w4,w68,w210],0x100010000004e5c0013d01001de0028a29010101eb1de04c4204c42018b000018b018b0000004c064c0018b),
([w0,w1,w6,w2,w3,w4,w148,w68,w210],0x1001ed20120000005e5c205e00004e5c001ed05e305e5c205c01ad5e05c4029d0029d00000005c0000029d),
([w0,w1,w6,w211,w2,w3,w4,w68,w210],0x1000100000191a0018d013d001018d001ae7a03b30101b818d03b403b4205f0000012000000063b005f),
([w0,w1,w6,w2,w3,w4,w68,w212,w210],0x10120000120004a1200000191a0001aa7e02a1202a320106d4a02a50188018801880001880002a02a00000188),
([w0,w1,w6,w398,w2,w3,w4,w68,w210],0x101ed01ed000003d00000101ed04ca003d0101ed029b4ca0429b01ed603d000003d000000061ed003d),
([w0,w1,w6,w2,w3,w81,w4,w68,w210],0x1000495c03d1ed000006c06c0010101002ac2904d320104d3201bd6c0107f07f007f000004d0064d00007f),
([w0,w1,w6,w2,w3,w4,w68,w82,w210],0x101ed00000495c001980000100001ed01985c20105c01ef19805c402ad02ad00000005c0000002ad),
([w0,w1,w6,w2,w3,w400,w4,w68,w210],0x103d03d00010038c0038c038c01ed0001001ed0101ed038c2b02f38c0103d0003d00001ed00061ed00003d),
([w0,w1,w6,w2,w3,w4,w401,w68,w210],0x103d0003d001ed039d0039d001ed0010001ed039d32039d2b01ed02f39d0103d003d000001ed0061ed000003d),
([w9,w0,w1,w154,w2,w3,w4,w68,w210],0x10000000001ec01801c97d018041801806060500060000006060601801011b01800060),
([w0,w1,w154,w2,w3,w4,w68,w210],0x1010101018012d901b0101012018203b92b1012011f20185d20606062060606006060606060606),
([w404,w9,w0,w1,w2,w3,w4,w68,w210],0x10000004000401e018000000001e01e004489050401e0018007d1c905040001800),
([w404,w0,w1,w2,w3,w4,w68,w210],0x104891fe04891fe044b01e01e01e204894050401e04895920595045901e01801e01e01e01e01e01e04892b4052041f2000186b20),
([w215,w9,w0,w1,w2,w3,w4,w68,w210],0x100000000040401800000000048190043ce0501f8401de4001001c9405001e4001800),
([w215,w0,w1,w2,w3,w4,w68,w210],0x103ce1bb01bb0103ce1bb01de101b03ce4050401de403ce4c204c504c404c1de0103ce1bb0104c101de04c404c0382b3ce42052001de42004c120),
([w9,w0,w1,w2,w3,w4,w405,w68,w210],0x1001bb201d2040400004f204f000460420404f0064040000061d01f8004819001bb043a8001f8405e4001b0),
([w217,w9,w0,w1,w2,w3,w4,w68,w210],0x10004000001a040401800000000048190043cf01a504018d4001001c94004201e40018200),
([w217,w0,w1,w2,w3,w4,w68,w210],0x103cf3010432018018d304f03cf4051a04018d4203cf3b203b503b403b18d03b301d03b303b1018d03b403b0382b3cf42001f4205d18d42003b120),
([w9,w0,w1,w2,w3,w4,w68,w218,w210],0x1057d200001d000180000501a050501806505000001d01d00048190053d8001a503a804a50010),
([w0,w1,w2,w3,w4,w68,w218,w210],0x102b3d81201001011f20101804a2e204a2e04b03d850562051a0104a503d82a202a5202a520102a4a0104b02a1d201202a104a02a502a),
([w406,w9,w0,w1,w2,w3,w4,w68,w210],0x107d07d000001c90040401c90000000004819001c9050401fe0018000504201fe001800),
([w9,w69,w0,w1,w2,w3,w4,w68,w210],0x10000001e0001d01e06000000060060607d1c901d001e01d1906002ae290101f81f101e006001d1f2),
([w9,w71,w0,w1,w2,w3,w4,w68,w210],0x10001d001e0001d01d01e06000000600060607d1c9001d01e0191806001ca19901d2011be01e006001d2),
([w9,w396,w0,w1,w2,w3,w4,w68,w210],0x107d07d007d0001c9001bb01e01c9000001c90000606007d501bb01e07d1848b06001c901d01bb01e006001c9),
([w9,w0,w1,w2,w18,w3,w4,w68,w210],0x100000007d1c901804f018001801ec0180060500006000006060603d7c01011ea01800060),
([w9,w0,w1,w2,w3,w4,w145,w68,w210],0x1001bb01d0000001804f0004204040600060000064206006001bb01041f201bb02840060),
([w9,w0,w1,w2,w3,w4,w68,w389,w210],0x107d1c900001d020018018000505050506006000500652060006003d5052052051fd0285006520),
([w9,w0,w1,w2,w3,w4,w68,w397],0x101c901c9018201c901804f01c901804f2018200606060601c9060606060601c9018204f2920182820060),
([w9,w0,w1,w25,w2,w3,w4,w68,w210],0x100000504043eb050401e07d1c905040001800001801800005901e01e002bd4050401e001e0180),
([w9,w0,w1,w25,w3,w4,w68,w210],0x103eb1fe03eb1fe04201e01e201e203eb405042003eb5920595059401e01801e01e01e01e01e05903eb40520401e01e01820),
([w9,w0,w1,w147,w2,w3,w4,w68,w210],0x10005000043a90504e401de401c9405001e4001ec00001ec01800000484c0640028a405041f01eb40041f2010),
([w9,w0,w1,w147,w3,w4,w68,w210],0x103a91bb01bb01d203a91bb01ec04f03a94205001de4203a94c204c504c404c1de01ec03a91bb01d01d01de0194c41cb04c03a940501f4201de401f4601ec20),
([w9,w0,w1,w2,w3,w4,w148,w68,w210],0x1001bb201d2000000418204f00004e40404f00640000001d0004819001bb0100401ad40010),
([w9,w0,w1,w211,w2,w3,w4,w68,w210],0x1000400000191a040401c9400401e400180000018200000481904864007a1ae051a0401b8400462010),
([w9,w0,w1,w2,w3,w4,w68,w212,w210],0x1057d200001d20001820004f800191a05050180650500018001d01d0004819007e1aa0051a0518a06d50010),
([w9,w0,w1,w398,w2,w3,w4,w68,w210],0x107d07d000001c9004040050401fe001c900000180000048190487d6001c9050401fe001c9010),
([w9,w0,w1,w2,w73,w3,w4,w68,w210],0x1001fe0201bb01e01e07d1c9018000004f01e4204f204f004f01e01800001e01e01e01e002cb2f04f4b04f1f01e4204f2001b0),
([w9,w0,w1,w2,w77,w3,w4,w68,w210],0x1000001e007d1c9001800001ec01e52018018018000180001e0001e01e002be2f032e0129901e01820010),
([w9,w0,w1,w2,w399,w3,w4,w68,w210],0x107d07d001c9001bb007d501bb001c9001bb01e01801c9000018007d00001e01e001c901801bb01e07d18200180),
([w9,w0,w1,w2,w3,w81,w4,w68,w210],0x100049407d1c900000201800401d201d02020200619e00001d001d004819002ac29014201f101d204b0010),
([w9,w0,w1,w2,w3,w4,w68,w82,w210],0x101bb000004940018000042004040180640000001d00004819001bb041f20501bb01ef40010),
([w9,w0,w1,w2,w3,w400,w4,w68,w210],0x101c901c90007d5007d001fe01fe07d001bb01d01fe01c90004f0007d0007d6004819007d0101bb07d1d201fe0010),
([w9,w0,w1,w2,w3,w4,w401,w68,w210],0x101c90001c9001bb07d001fe007d0018201bb01fe01c9001800007d007d60004819007d0107d18201bb01fe0010),
([w0,w1,w147,w2,w10,w3,w4,w68,w210],0x10003000028a29010101de0004e5c00012f901001de0004c00004c04c04c000000484c04c0),
([w0,w1,w2,w10,w3,w4,w148,w68,w210],0x1005c2cf20320000005e5c205e05e290305e5c205c4e05e00004e5c00070065c00029d5e030005c48000048190),
([w0,w1,w211,w2,w10,w3,w4,w68,w210],0x1000300007a1ae0301018d00191a0018d002f93005c3018d0003b00003b03b03b32000000481903b0),
([w0,w1,w2,w10,w3,w4,w68,w212,w210],0x1072cf20000120004a720007e1aa02a720320104a000191a00002a02a02a0002a02a00482a02a000048190),
([w0,w1,w398,w2,w10,w3,w4,w68,w210],0x102cf02cf000002cf01029b2a904ca02f9000000102cf5c04ca0002f9000029b029b029b0000004819029b0),
([w0,w1,w2,w407,w3,w4,w68,w210],0x1059b2a902a901201e01e01e059b2a9012001e02a959b01014e01e011f206060606060606060606060606),
([w0,w1,w2,w408,w3,w4,w68,w210],0x104fa30101201e01e01e02b3834fa0011f201e010320101e03206060606060606060606060606),
([w0,w1,w2,w10,w3,w81,w4,w68,w210],0x1000495c02cf2f9000006c06c02ac2903201204d3206c00303030004d04d004d004d04d004d004d00048190),
([w0,w1,w2,w10,w3,w4,w68,w82,w210],0x102a900000495c001980002a906f5c20105c0198001000006f06f00006f06f001980000048190),
([w0,w1,w2,w10,w3,w400,w4,w68,w210],0x102f902f90001002cf0038c038c02cf0102a902cf6038c02cf0002cf70002f90002cd002cd02cd02cf00038c00048190),
([w0,w1,w2,w10,w3,w4,w401,w68,w210],0x102f90002f9002a902cf0039d002cf0302cf602a9039d02cf00300002f9002cf29a00039d3d0302cf0039d000048190),
([w85,w0,w1,w2,w3,w4,w68,w210],0x104d92ca01cd2ca0101e01e01e04d92ca010101e04d97920101cd7901e0101e01e01e01e01e01e02b382ca4d901200012016b20),
([w86,w0,w1,w2,w3,w4,w68,w210],0x104ac304ac2ab0101e01e01e04ac2ab030101e04ac1a92010101e031a901e01e01e01e01e01e02b3834ac0011f20032016b20),
([w13,w0,w1,w2,w18,w3,w4,w68,w210],0x10000001b03882f01801b02d9001801b02d9006018000060000606060607c2d902d9301ea1002d918202d918060),
([w13,w0,w1,w2,w3,w4,w145,w68,w210],0x1001cd2f04b0000001cd2d8201cd2d820001cd180006000600000601cd060002d82902d8101cd2d8201cd0042d8060),
([w13,w0,w1,w2,w3,w4,w68,w389,w210],0x103882f00001cd1b04b00289028904b001801800060060001800618206006000289780289120289101fd1005289060),
([w13,w0,w1,w2,w3,w4,w68,w397],0x10388038804b0388028802882038801801b02880060606060388060606060603880288202882002882060),
([w13,w0,w1,w147,w2,w3,w4,w68,w210],0x10001ec0001b0004e1cd001b388018001eb001b00001b01800001eb01de01de0028a2901de101f1001de401de42018b1de0),
([w13,w0,w1,w2,w3,w4,w148,w68,w210],0x1001cd2f04b20000001ad1cd201ad1cd200004e1cd001b001cd60000005e001ad0005e2905e301cd5e201cd005e4029d5e0),
([w13,w0,w1,w211,w2,w3,w4,w68,w210],0x10001d0001d00191a001b8018388001cd1801b800180000018200001b80018d007a1ae018d3018d10018d4018d4205f18d0),
([w13,w0,w1,w2,w3,w4,w68,w212,w210],0x10182f00001d2000182001d000191a0001801801800018004a04a006d0007e1aa04a18204a3018a1004a501884a0),
([w13,w0,w1,w2,w73,w4,w68,w210],0x104ad2f02f1cd04b204ad2f04b004ad2f01d01b201b0794ad204b01cd79201b01b01e01e01e01e01e07901e2f01e01e01e01e201e0),
([w13,w0,w1,w2,w3,w81,w4,w68,w210],0x1000491cd03882f000004b201bd001d01ec01d004b04b0061b00006c006c01bd0002ac2906c301f106c32006c4b07f6c0),
([w13,w0,w1,w2,w3,w4,w68,w82,w210],0x101cd2f00000491cd001ef1cd2001cd001800001801cd60000001980001ef0001982901cd19820198101cd00198402ad1980),
([w69,w0,w1,w392,w2,w3,w4,w68,w210],0x10000001b000002ae2ca0106010106006000000600060605c1ed01002d81010060),
([w0,w1,w392,w2,w3,w4,w68,w210],0x104df1ed01ed0102d81ed02d8101b204df1ed010101b04df1ed0120602d8120120606060606006060606060606),
([w215,w69,w0,w1,w2,w3,w4,w68,w210],0x10000001b00000100000001cb1f800001bb69901001de10191010012ae01001e100100),
([w69,w0,w1,w2,w228,w3,w4,w68,w210],0x10000001b02ae2ca0105c01b0005c0001000065c010001cb1f8005c019005c2a905c3005e10019105c70),
([w0,w1,w2,w228,w3,w4,w68,w210],0x104b8302a905c304b82a905e301b204b82a903205c1f605e1b204b82a903013f01b0074b820105c705e7076b207205e2a905e305c05e05e1f5c01d1905e7),
([w85,w69,w0,w1,w2,w3,w4,w68,w210],0x10000001e00000100000001e00002ca69a01001e0101002ae2ca0100010100),
([w89,w69,w0,w1,w2,w3,w4,w68,w210],0x10000001b00000100000001cb1f800001af3ee015b006c10101002ae2ca0001e1010100),
([w89,w0,w1,w2,w3,w4,w68,w210],0x103ee301af01be303ee1af06c301b203ee1af030101b03ee4d20101be4d04d6c04d303ee1af04d301be106c01d04d03ee1af0005d6c3203204d120),
([w69,w0,w1,w2,w3,w4,w68,w229,w210],0x102ae2ca00005c05b001004b00100001065c01000005c05c01cb1f800005c1fb005b100198105c506f5c0),
([w0,w1,w2,w3,w4,w68,w229,w210],0x104b91fb04b91fb001fb05c1f6015b04b91fb01982e202e04b04b950520505c50198506f4b9206f5c206f5206f5c06f1980106f1fb06f1f5c017b05c019806f506f),
([w69,w71,w0,w1,w2,w3,w4,w68,w210],0x10001001e01e001000600000060600002ae2ca0011f01e0106001991ca017b001e01060011f2),
([w69,w0,w1,w2,w18,w3,w4,w68,w210],0x10000001b02ae2ca010101b0010101b0060100006000600612060607c3d01002d91012012060),
([w69,w0,w1,w2,w3,w4,w68,w389,w210],0x102ae2ca0000101001e10104b001010006006000100606060000783d01201200289101060),
([w69,w0,w1,w2,w3,w4,w68,w397],0x102ae02ae0102ae0288101b202ae010101b00606060602ae060606060602ae0120028812012060),
([w69,w0,w1,w25,w2,w3,w4,w68,w210],0x100000101b2003a001e02ae2ca013a01b0001b00001b01b0001e05901e01e002bd2f051b001e01b01b201b0),
([w69,w0,w1,w147,w2,w3,w4,w68,w210],0x100010001b0001f0012ae01001b00100001010001f001d01cb61002901001eb1013f0162010),
([w69,w0,w1,w211,w2,w3,w4,w68,w210],0x100010003a00191a003a012ae00101e100100000120001cb1f80001007a1ae053001b81043012010),
([w69,w0,w1,w2,w3,w4,w68,w212,w210],0x101290000120003a2003a000191a000101010001001d0101cb1f800007e1aa012053006d1075010),
([w69,w0,w1,w2,w73,w3,w4,w68,w210],0x1002904b02901e01f02901000001b01b01b01b001f7901e0100001f01e01e0002904b001e01e01b01b0),
([w69,w0,w1,w2,w73,w3,w68,w210],0x1048e2ca01e2901e048e2ca04b0048e2ca03a01e201b048e79204b01e01b01b01e01e01e01e01e07902ca48e04b201e01e01b201b20),
([w69,w0,w1,w2,w77,w3,w4,w68,w210],0x1000001e01e02ae2ca00100000101010100010001e01e001e0002be2f032e001e01201010),
([w69,w0,w1,w2,w3,w81,w4,w68,w210],0x10001f029000004b01e10010101001010010000101f01cb61000029015b0016201bd101010),
([w0,w1,w409,w2,w3,w4,w68,w210],0x102901f01f01e01e01f02905201f01e02905201f01e0060601f060606060601f06060606),
([w0,w1,w409,w3,w4,w68,w210],0x102901f01f01e01e01f0290201f01e060601f0606060601f060606),
([w0,w1,w211,w2,w3,w4,w143,w68,w210],0x1003b7a203b32004000018d2000191a0420018d045da003b42041f018d003b003b5f03b0003b4200001cb1f80003b0),
([w0,w1,w2,w3,w4,w143,w68,w212,w210],0x10295da6800018a7e2018a1d2018a32001d200004a1d2004a20000191a018a520002a02a02a02a188018a002a002a02a001cb1f8000),
([w0,w1,w2,w410,w4,w68,w210],0x102901f01f01e01e01f0290201f01e060601f0606060606060606),
([w0,w1,w2,w3,w4,w411,w68,w210],0x1029029001f01f01f01e01e01e01f02903203201f01e06060601f060606060601f060606),
([w0,w1,w2,w3,w4,w411,w210],0x102901f01f01e01e01f0290201f01e060601f0606060601f060606),
([w0,w1,w2,w3,w4,w412,w68],0x102b01f01f01e02b01f0202b01f01e060601f06060602b01f060606),
([w71,w0,w1,w413,w2,w3,w4,w68,w210],0x1000100100010001991ca060101e101060600030006000060601001012892010060),
([w0,w1,w413,w2,w3,w4,w68,w210],0x1010101201802891204b010120101803b82b106011f202891201206060606062006060606060606),
([w217,w71,w0,w1,w2,w3,w4,w68,w210],0x100030030003002d01000000487b00000369b00430318d2019301001ca30031be201e3001200),
([w71,w0,w1,w2,w232,w3,w4,w68,w210],0x10003003001991ca0320103a003000010000630300487b0001d0190033ef001034a200193010),
([w0,w1,w2,w232,w3,w4,w68,w210],0x103ef3010101804a301b03ef2b10362011f204a18201031901018003ef2a2010102a4a02a7207201b02a302a104a02a1d20181902a),
([w86,w71,w0,w1,w2,w3,w4,w68,w210],0x10003001e000300010000001e00000369c00101e0301001991ca001be30030100),
([w71,w0,w1,w2,w393,w4,w68,w210],0x102ee302ee2ab01201e01e01e02ee2ab0320101e02ee2db2010101e032db01e01e01e01e01e01e02ab2ee00120032012820),
([w89,w71,w0,w1,w2,w3,w4,w68,w210],0x1000300302d0030001000000487b00000369d0048c1be02d20301001991ca0002d1e030100),
([w71,w0,w1,w2,w3,w4,w414,w68,w210],0x1001af01be601af01be32000101be28d00010101be001001be601be0000487b01be1048c00001af00048c1be01198201010),
([w415,w71,w0,w1,w2,w3,w4,w68,w210],0x1000301990300030001ca000000487b000001ca001af02ab030100001af02d1e030100),
([w71,w396,w0,w1,w2,w3,w4,w68,w210],0x10199019901af019901e001ca01d0001ca000001ca0600006007b101af01e0199306001ca001af01e01d06001ca),
([w71,w0,w1,w2,w18,w3,w4,w68,w210],0x10003003001991ca030102c00320102c0060300006006000632060607c3d001ea3028303203206320),
([w71,w0,w1,w2,w3,w4,w145,w68,w210],0x1001af01be32001be0001028d028d0010100060006000060601be00001af001be3201be028101060),
([w71,w0,w1,w2,w3,w4,w68,w389,w210],0x101991ca0000101001e101000101000600600030060600000783d0001028101060),
([w71,w0,w1,w2,w3,w4,w68,w397],0x101ca01ca01201ca028812028d01ca0120102c00606060601ca060606060601ca00129202882812012060),
([w71,w0,w1,w25,w2,w3,w4,w68,w210],0x10001cc001e3201cc003a001e01991ca03a201be3aa0002c00002c02c001e005901e01e002bd2f0041b01e0182d203a20180),
([w71,w0,w1,w147,w2,w3,w4,w68,w210],0x100012001000103f4e0011ca012003aa001000010100487b0001d0610028a2900101eb101012010),
([w71,w0,w1,w2,w3,w4,w148,w68,w210],0x1001af2032001be000303a203a003003f4e001001be600000487b01d000001af001be3201be01ad303010),
([w71,w0,w1,w211,w2,w3,w4,w68,w210],0x10003003000193002d01ca3001be302d001000001200487b00004863007a1ae004302d1b803190362010),
([w71,w0,w1,w2,w3,w4,w68,w212,w210],0x10319920348f0001201003a204a300001930001063010003001d0482a000007e1aa00018a306d303010),
([w71,w0,w1,w2,w3,w4,w212,w210],0x10120101201d03a201cc0100103a048f2a202a30102a4a02a3201d02a1d02a104a01d02a048f300104a32031a0120),
([w71,w0,w1,w398,w2,w3,w4,w68,w210],0x10199019901af002ab001ca0100001201af02ab001ca00000100487b0000199600199001af02ab01019912010),
([w71,w0,w1,w2,w73,w3,w4,w68,w210],0x1002ab028d201af01e01e01991ca028d200001cc03a01cc03aa028d0028d01e010001e01e01e01e0002cb2f001f2d1b201e028d204f04b0),
([w71,w0,w1,w2,w77,w3,w4,w68,w210],0x1033f8001001e001991ca001be3000300303010100010001e0001e0002be300299301e01e03010),
([w71,w0,w1,w2,w77,w3,w4,w210],0x103f82ab01e01e03f83012003f82ab0101e203203f81a920101e0101a9301e01e01e01e01e01a903f830101e01e030120),
([w71,w0,w1,w2,w399,w3,w4,w68,w210],0x10199019901af01ca01e01af001d01af001ca01d000199301ca000028d0019901e0001e000199001af01e01991d20180180),
([w71,w0,w1,w2,w3,w81,w4,w68,w210],0x1033d900491be01991ca00002d02d02d0030303001010010000484d001cb6300002ac3001f3031f202d1bd03010),
([w71,w0,w1,w2,w3,w81,w4,w210],0x101af03d93003d91af028d202d203d91af01203201cc03d94d201be4d0104d6c04d303d91af01be101cb4d306c01d04d03d9305b1be3201f3602d20320120),
([w71,w0,w1,w2,w3,w4,w68,w82,w210],0x101af00000491be0028d01000101000101be600000010487b000001af0001be01ef101010),
([w71,w0,w1,w2,w3,w400,w4,w68,w210],0x101ca01ca01af0010019902ab02ab02ab019901001993001ca00010001990487b00199600001ca001af01991202ab01010),
([w71,w0,w1,w2,w3,w4,w401,w68,w210],0x101ca0001ca0301af01990302d0019903030001ca029a01000019904829a0481996000001ca001ca01af02ab03010),
([w0,w1,w147,w2,w3,w4,w68,w388,w210],0x104c2900001205001de000052003f4e002e8504c4205001de004c04c18b04c0004c04c000487b0004c04c0),
([w0,w1,w2,w3,w4,w148,w68,w388,w210],0x101fb0001fb201ab5c2012005c00005e005e5c205e001ab40003f4e001ab01ab29d01ab065c000000487b05e0000),
([w0,w1,w211,w2,w3,w4,w68,w388,w210],0x103b7a2010001010018d000050191a0018d02e850005c5018d003b03b5f03b00003b52000487b00003b0),
([w0,w1,w2,w3,w4,w68,w388,w212,w210],0x1051fb202a7e202a520000012010002e204a000005190191a0002a02a02a18802a0002a00482a00482a0000),
([w0,w1,w416,w2,w3,w4,w68,w210],0x101010101e01e01e04da4051904201e02b3844da052041f201e006060606060606060606060606),
([w0,w1,w398,w2,w3,w4,w68,w388,w210],0x101fb05001fb01fb0004ca0002e8050000029b2b0501fb04ca002e8029b3d029b000029b000487b000029b0),
([w0,w1,w2,w3,w81,w4,w68,w388,w210],0x104d29000010495b02e81fb000006c006c06c001010501004d04d7f04d004d00000484d004d000),
([w0,w1,w2,w3,w4,w68,w388,w82,w210],0x101fb01fb06f5c20000005c490495b001980198000050500006f06f06f2ad06f000005c4800487b0000),
([w0,w1,w2,w3,w417,w4,w68,w210],0x1059c1fb01fb0149059c1fb011f2001e01e01e01e01fb59c0101201201e06060606060606060606060606),
([w0,w1,w2,w3,w400,w4,w68,w388,w210],0x101fb02e8002e801fb0002cd2b051fb0038c038c0038c038c01fb010001002e802cd3d02cd002cd0002cd00487b002cd000),
([w0,w1,w2,w3,w4,w401,w68,w388,w210],0x101fb02e8000002e801fb001fb039d039d0039d0050101010002e8029a3d029a029a000029a004829a029a0000),
([w0,w1,w2,w3,w4,w68,w418],0x102b02b02902b01e01e02b0202901e060606060602b0606060606),
([w0,w1,w419,w2,w3,w4,w68,w210],0x102b02b02902b02f02f03d0102902f0601202902f0120606060606006060606060606),
([w0,w1,w2,w420,w3,w4,w68,w210],0x102b02b02902b02f02f02b03202902f02b0302902f002f90102902f076b207202b01e8302902f02f901848b071e8),
([w0,w1,w2,w3,w4,w68,w421,w210],0x102b02b002b02902902b02f02e02f02e80520502902f02e801c6b201c202902f0102b02e8017b02902f01e8501e81c),
([w396,w0,w1,w2,w18,w3,w4,w68,w210],0x107c07c007c0003d01b498019f01a803d0499019f01a800601d80000606000061b2060600101ea7c07c2d907c7207c72060),
([w396,w0,w1,w2,w3,w4,w68,w389,w210],0x10780780078018f018f07801e901e9003d01d01d800060060001d806064b206000000781c20781c201fd780782890781060),
([w396,w0,w1,w211,w2,w3,w4,w68,w210],0x107a07a01df07a0001ae0191a002b801ae00291df01e2b8001ae00000498201ae000001d0007a507a401b87a07a307a12010),
([w396,w0,w1,w2,w3,w4,w68,w212,w210],0x107e07e007e01d2007e01d6a20001aa00191a0001aa061b01d800049901aa01d01d0000007e7207e1c06806d7e07e7010),
([w166,w0,w1,w2,w18,w3,w4,w68,w210],0x100000003b91d02c019e02c002c019e02c00602c0000601b03010606060607c3d0101ea1018006060),
([w166,w0,w1,w2,w3,w4,w68,w210],0x101d01d01d01d03a02d949a01d01d01d203a2060606060606206206206060603b92b1d01d201d1f202d91d206060),
([w0,w2,w18,w3,w4,w68,w389,w210],0x10103d30010105320180281028320282010120318c1d90101803d5051db1c8052053202852001d802c2063061061802c065),
([w0,w1,w25,w2,w18,w3,w4,w68,w210],0x100000301b02bd2f01801b02801a82ea01801b028007c3d01801b0000280500002802800005903a0180618028),
([w0,w1,w25,w18,w3,w4,w68,w210],0x102ea1a802ea1a801820280282028202ea1a8018201b02802ea1a8018201b200028028202802800280591a802c01b02802c205918028),
([w0,w1,w147,w2,w18,w3,w4,w68,w210],0x10003000028a2901018b1f01b019f1cf0104e1ea01b0013d01001b00018b05000018b018b000001d01ec061018b),
([w0,w1,w147,w18,w3,w4,w68,w210],0x101cf19f019f01201da19f011da01b01cf19f0101ea18b01b01cf19f2012001b20018b018b2018b018b0018b04c19f0101ea104c1b019e204c1018b),
([w0,w1,w2,w18,w3,w4,w148,w68,w210],0x10019f20320000001ea18201b019f03029d01ea2bb01b007004e1ea01b0029d03029d000029d00019e0001d01ab029d),
([w0,w1,w211,w2,w18,w3,w4,w68,w210],0x1000300007a1ae0301018001a301018003d3001ea302d930005f0500005f05f32000001d03b06305f),
([w0,w1,w2,w18,w3,w4,w68,w212,w210],0x1077c20000120001820007e1aa0188031a0101801001a301018001880188018852000018800619e030001d0180188),
([w0,w1,w18,w3,w4,w68,w212,w210],0x101201c300101201c3018018201c303901018801931a010180188018801882018801880049902a2c02a3202a102a1802c0188),
([w0,w1,w398,w2,w18,w3,w4,w68,w210],0x107c07c000003d01019f01a803d01019f01a80001019f01a80003d0500003d03d000001d029b07c603d),
([w0,w1,w2,w168,w18,w3,w4,w68,w210],0x10000180301b02ea1a801801b02807c3d01801b00001801b02800280280180028002802800005902c0618059028),
([w0,w1,w2,w168,w3,w4,w68,w210],0x102ea1a802ea1a804b02820282028202ea1a8018201b1f2002ea1a801801b0280280280280280280280280591a802c01b028059182018028),
([w0,w1,w2,w170,w18,w3,w4,w68,w210],0x10010300001cf19f0102bb1ea01b013d01001b000102bb18b01b0018b018b0102bb00018b018b0000019e06104c018b),
([w0,w1,w2,w170,w3,w4,w68,w210],0x101cf19f019f201201da19f01da101b03819f1cf2012001da1b201cf19f0102bb18b1ea01b018b018b018b018b018b018b018b04c19f0101ea104c1b04c1204c4f018b),
([w0,w1,w2,w18,w3,w4,w422,w68,w210],0x10019f20320000001ea18201b019f03002bb1ea01b007001ea01b0029d030000029d00019e20001d01ab029d),
([w0,w1,w2,w136,w18,w3,w4,w68,w210],0x1030030000101a30101803d3001ea302d930001a301018005f05f01d9300005f3205f000002c06303b05f),
([w0,w1,w2,w136,w3,w4,w68,w210],0x101bc320101201802d028d0382b31bc20011f202d5d20101931a01018205f05f05f18c05f05f05f205f049803b303b103b1803b3201805f),
([w0,w1,w2,w18,w3,w4,w68,w423,w210],0x1077c20000120001820001001a301018000188010180018800500001880019e200001d02a0188),
([w0,w1,w2,w3,w4,w68,w423,w210],0x102b138201c3001011f201c301802e5d202e01b07500507507501880018801880188018801b02a1d202a302a102a1802a50188),
([w0,w1,w2,w424,w18,w3,w4,w68,w210],0x107c07c000003d01019f01a8001019f01a800701019f01a8003d03d0100003d03d000001d07c6029b03d),
([w0,w1,w2,w18,w73,w3,w4,w68,w210],0x1001a802019f02802807c3d010002cb2f028d1b01b1f01b201b2003901b01b201b200280202802801b200280001b01b061049a079028),
([w0,w1,w2,w18,w77,w3,w4,w68,w210],0x10000028007c3d001ea3002be2f0301028320320030102832032002802832000283200280030006303a01a9028),
([w0,w1,w2,w18,w399,w3,w4,w68,w210],0x107c07c00280019f0018019f003d018019f018207c7203d018019f02807c700280180007c282002807c00007c601d02d9028),
([w0,w1,w2,w18,w3,w81,w4,w68,w210],0x1000495b07c3d00000202d9302ac2903201203204b00301203202007f07f32007f320007f0030063001d04d07f),
([w0,w1,w2,w18,w3,w4,w68,w82,w210],0x1019f00000495b001800019f01ea120101ea018001201c01ea018002ad02ad0500002ad00100001d06f02ad),
([w0,w1,w2,w18,w3,w400,w4,w68,w210],0x103d03d0001007c001a801a807c0101207c7201a807c01019f07c701a8003d01003d0003d07c0007c6001d02cd03d),
([w0,w1,w2,w18,w3,w4,w401,w68,w210],0x103d0003d0019f07c001a8007c03207c72019f01a807c03032019f01a8003d0307c3d200003d07c007c60001d029a03d),
([w186,w0,w1,w2,w3,w4,w68,w210],0x102901f01f02903901f202901d01f01cc060601f0606060601f060620602901d201f02d81d201d2060),
([w0,w1,w25,w2,w3,w4,w145,w68,w210],0x1002bd2f043a000001028420284200404002803d4039041f20400028000280028028420001cc059059040640),
([w0,w1,w425,w2,w3,w4,w68,w210],0x102901f01f02901da101f0290501f01da4029382052018b01da420018b018b018b018b018b018b0290101f04c1804c4204c42018b),
([w0,w1,w211,w2,w3,w4,w145,w68,w210],0x1001df043200400001804f00191a0400403d40041f20402d84005f0005f0005f420001d03b000640),
([w0,w1,w2,w3,w4,w145,w68,w212,w210],0x106800068018a12018a3001200003920018039000191a018a5000188018801880018800188001d0101d018a000),
([w0,w1,w2,w73,w3,w145,w68,w210],0x102902901f202902801f02904b0002903901f028201b028028002802802802907928d01f202d820791b0794f079),
([w0,w1,w2,w394,w3,w4,w68,w210],0x102901f01f02902801f029018201f002901801f0282018202802801f02802802802907928d01f02d82079182018079),
([w0,w1,w2,w77,w3,w4,w145,w68,w210],0x1002992f02993000002802802803d290029932029900001001010280280028002800010390299006100),
([w0,w1,w2,w3,w4,w426,w68,w210],0x1029029001f01f07f02902d02d5d201f202903203201f03a07f07f07f07f07f07f02904d3204d3201f04b01d07f),
([w427,w0,w1,w2,w3,w4,w68,w389,w210],0x101d8000039039002c02c0002c02c00060060002c04b06060601805060783d0060102c2801060),
([w427,w0,w1,w2,w3,w4,w68,w210],0x101d803b82039201d802c203901d802c201d83c902c0606060606206206060620620603b82b1d8060391f205d2c202c2060),
([w0,w1,w25,w2,w3,w4,w68,w389,w210],0x102bd2f000041b02002852028520200520500280783d05205201fd5000280028000285202852002c0590059050650),
([w0,w1,w147,w2,w3,w4,w68,w389,w210],0x1028a29000012012001eb10100050503f4e003d50520520028950018b0018b00018b52018b52001d804c00050650),
([w0,w1,w2,w3,w4,w148,w68,w389,w210],0x1018f00018f201fd12012001fd01fd0001ad10101fd18204b007407003f4e0029d0029d029d0003003c901ab03c90000),
([w0,w1,w211,w2,w3,w4,w68,w389,w210],0x107a1ae0000101001b81010005019500503d50001fd502895005f005f000505f52002c03b0000650),
([w0,w1,w2,w3,w4,w68,w389,w212,w210],0x101c78207e1aa0188010000120101002e202e02e0000519019500018801880018800018852002c02c010000),
([w0,w1,w2,w3,w4,w389,w212,w210],0x1012010188010120101802e202e039075001951a075075018801880018801880188201d802a2c02c202a102a1802a50188),
([w0,w1,w428,w2,w3,w4,w68,w389,w210],0x1010000101005101000195019500503d5005f01fd502895005f005f0001c8505f52002c03b0000650),
([w0,w1,w428,w2,w3,w4,w68,w210],0x10101012018018e104f01bc401951a04018e420382b1bc4205f041f205d418e2005f05f05f05f05f1db05f201d0103b103b1803b403b4205f),
([w0,w1,w2,w3,w4,w68,w389,w423,w210],0x101c78201000000120101002e202e02e000019501880001880001880005002c202c02a0000),
([w0,w1,w398,w2,w3,w4,w68,w389,w210],0x10780780078018f018f001e901e9003d05050000781c2052018f01e9003d003d00050783d2001d8029b00007860),
([w0,w1,w2,w73,w3,w4,w68,w389,w210],0x102cb2f0001e904b204b2018f0280280280783d011b69204b200004f03904b02051028002802802802802003907904b04b06100),
([w0,w1,w2,w77,w3,w4,w68,w389,w210],0x102be2f02e1e9000101002802800783d0001000101005052e02800280002803002c010006100),
([w0,w1,w2,w77,w3,w4,w389,w210],0x102df1e902df1e90102802802802df1e90012001e92df010102820120280028028028028201a91e902c201a91028901a9101801a9),
([w0,w1,w2,w429,w3,w4,w68,w389,w210],0x102df1e90000101002802800783d002801000102e005052e0280028002802801002c01a90006100),
([w0,w1,w2,w429,w3,w4,w68,w210],0x102df1e902df1e90102802802802df1e9028011f2002df1e90101028201202802802802802802801a91e90101a91028901a91201801a9),
([w0,w1,w2,w399,w3,w4,w68,w389,w210],0x10780780078018f018f028028028018f00781c20781c018f003d01801800078102800280002801807801d8028900078600),
([w0,w1,w2,w3,w81,w4,w68,w389,w210],0x102ac29018f2ff0007f1f0491fd0783d000001bd1016e04b02891001010501007f007f007f0030039010061000),
([w0,w1,w2,w3,w81,w4,w389,w210],0x102ff18f018f01fd7f02ff18f0006e18f06e104b206e1202ff18f01201201206e207f007f07f07f07f204d18f039201fd104d104b04d207f),
([w0,w1,w2,w3,w4,w68,w389,w82,w210],0x1018f018f02ad000000491fd0491fd002e02e02e00050501c0002ad02ad002ad000500101d806f0000),
([w0,w1,w2,w3,w430,w4,w68,w389,w210],0x102ff18f0000491fd0497f0783d007f0006e10104b02891001010501007f007f04907f001003904d0061000),
([w0,w1,w2,w3,w430,w4,w68,w210],0x102ff18f018f0497f1fd02ff18f07f006e18f06e101b206e1202ff18f0101201201b07f07f07f07f07f07f04d18f0101fd104d1204d1b01d07f),
([w0,w1,w2,w3,w4,w68,w389,w431,w210],0x1018f018f0000000491fd01fd002e02e02e00050501c0002ad0002ad0005002c01d806f0000),
([w0,w1,w2,w3,w400,w4,w68,w389,w210],0x103d03d003d018f018f00781c20781c007801e901e901e901e90780101001003d003d00783d200107802cd202cd00786000),
([w0,w1,w2,w3,w4,w401,w68,w389,w210],0x103d03d000003d018f018f018f07801e901e901e900780101010003d003d03d000307801d8029a07860000),
([w0,w1,w2,w3,w4,w68,w432,w389,w210],0x103d0001c003d03d018f018f018f07801e901e901e900780101010003d003d03d000107801d80786029a0000),
([w0,w1,w25,w2,w3,w4,w68,w397],0x102bd02bd018202bd0282028202bd018201b02802bd018201b292000028028028028028202bd02c01b0280182059182028),
([w0,w1,w147,w2,w3,w4,w68,w397],0x1028a028a012028a01da101b028a0103f4e2901b028a012001da1b200018b018b018b018b018b028a0104c104c1b01ec204c12018b),
([w0,w1,w2,w3,w4,w148,w68,w397],0x102f802f8292029202f8029002f8012eb0292029202f801003f4e2901b0029d029d029d029d029d01ab2f801029202901ab1b01ab4f029d),
([w0,w1,w211,w2,w3,w4,w68,w397],0x101ae01ae01201ae018e104f01ae0191a101018201ae001292018e120005f05f05f05f05f201ae0103b103b1801803b1205f),
([w0,w1,w2,w3,w4,w68,w212,w397],0x101aa201aa001aa012920101aa018288201c103901aa00191a10101800188018801880188018801aa02a2c201202a102a180180188),
([w0,w1,w2,w73,w3,w4,w68,w397],0x102cb02cb04b202cb02802802cb04b20002cb03901b2028201b2002802802802802802cb07928d01b2028820791b20794f028),
([w0,w1,w2,w77,w3,w4,w68,w397],0x102be02be0102be02802802be001292002be01010282012002802802802802802be01201a91028801a912018028),
([w0,w1,w2,w3,w81,w4,w68,w397],0x102ac02ac0492902ac0002ac06e104b206e1202ac01201201206e2007f07f07f207f07f02ac01204d104d1204b04d207f),
([w0,w1,w2,w3,w4,w68,w82,w397],0x103de03de003de00492903de029201c102903de029201029018002ad02ad02ad02ad02ad06f3de02920102906f1801802ad),
([w404,w0,w1,w25,w2,w3,w4,w68,w210],0x100000504004001e0469e05040001800001801800005901e01e002bd405040000180),
([w0,w1,w25,w2,w59,w3,w4,w68,w210],0x1000001801b02bd2f01801b0280018002802802de1a801801b0000282de2050401db002802800005903a01805918028),
([w0,w1,w2,w59,w3,w4,w68,w210],0x102de1a802de1a804b028028028202de1a8018201b1f202802de1a801801b0280280282de202820282028002802de1a802c01b0280592c2018028),
([w0,w1,w238,w25,w2,w3,w4,w68,w210],0x100050050400404e01eb043ab0504e40002bd4052000001b00001b01b0418200001eb0401de401e40),
([w0,w1,w238,w2,w3,w4,w68,w210],0x103ab3be03ab3be03aa201eb01eb01eb03ab405044e01eb0383be3ab205200003ab1da201da501da401eb01b201da1b203ab3be03aa01b01eb01de42061de4201de1da),
([w0,w1,w25,w2,w3,w4,w188,w68,w210],0x10042f03a00000101ad4201ad4200401ad04e01ad042dc03a004e40001b005940001b01b0001b001ad0405e40),
([w0,w1,w239,w25,w2,w3,w4,w68,w210],0x100000504001b8001b8043da051ff040002bd4004000018000018018018200001b804018d405940),
([w0,w1,w239,w2,w3,w4,w68,w210],0x103da303da2b804301b801b801b803da4050401b80382b83da20041f20003da18e2018e5018e401b8018e3018e1203da2b8018d3018d101b8018d4018d42018d18e),
([w0,w1,w25,w2,w3,w4,w68,w240,w210],0x1052f02fb0005204006d5201ff502006d052006d052fb001ff5053a0001805950500018018003a03a006d0504a50),
([w0,w1,w2,w3,w4,w68,w240,w210],0x102b2fb6a202fb6a002fb6a0391f2039206d06d206d1dd06d202fb506d01952053a06d02fb1c201c6b201c203906d018202fb6a04a3a203a204a3a06d04a504a1c),
([w0,w1,w25,w147,w2,w3,w4,w68,w210],0x100050050400403f4e01eb02bd405001eb0028a405044e0001eb01b00001b01801b00001eb04059404c40),
([w0,w1,w25,w2,w3,w4,w148,w68,w210],0x1002fd2f03a200000301ad4201ad4202fd04003f4e01ad02f8403a0044e0001b005940001b01b0003a001ad0401ab40),
([w0,w1,w25,w211,w2,w3,w4,w68,w210],0x1000400504043ac01a50401b802bd400401b8007a1ae052040001b8018000018018201800001b8018d4059403b40),
([w0,w1,w25,w211,w3,w4,w68,w210],0x103ac2d03ac2b8042d201b801b8201b8203ac4200401b803ac40195204001b803ac18e2018e5018e401b8018201803ac2b8018d2d018d3a01b8018d42018d4018d18e),
([w0,w1,w25,w2,w3,w4,w68,w212,w210],0x1052f00001f920006d520501f90001a5006d07e1aa005018a50001805950500018018003a03a006d0502a50),
([w0,w1,w25,w2,w73,w4,w68,w210],0x103db2f02f3db04203db2f01f91cc2003db4041f9204203f1b28e02f3db04201f4201f1b200283db202820284201b01b201b201e2f01e1cc01b201e1b01e4201e4201e28),
([w0,w1,w25,w2,w77,w4,w68,w210],0x1049d3049d2f053049d30012049d505205303f328e049d501dd51ff0510182002849d20285201010283201801e2f01e3201e101e301e5201e501e28),
([w0,w1,w25,w2,w3,w81,w4,w68,w210],0x1000495b02bd2f0000301bd201bd320042d20503a01bd02ac2903903aa5203a3200020200591b00204b001cc00591b01bd0204d4b0),
([w0,w1,w25,w2,w3,w4,w68,w82,w210],0x102fd00000495b001ef420504004204001ef02fd041f205204000180594000018018003a0001ef0406f40),
([w215,w0,w1,w147,w2,w3,w4,w68,w210],0x100050000003f4e0045cb205001de4001000010100000401cb4c0028a405001eb400010),
([w0,w1,w147,w2,w433,w3,w4,w68,w210],0x10001d000028a3be0101f101de0003f4e001f4c01d201d001de0004c00004c04c04c0001cb04c001cb4c01cb4c0),
([w0,w1,w147,w2,w434,w3,w4,w68,w210],0x100010000128a01018b01b0003f4e0018b01201001b00018b05018b02b90018b018b000001d01ec04c1018b),
([w0,w1,w2,w434,w3,w4,w68,w210],0x101cf19f019f0102b919f02b9101b03819f1cf2012018b02b918201cf19f01018b1ea018018b018b018b2018b018b2b90018b04c19f0101ea102b91804c19e2018018b),
([w0,w1,w238,w147,w2,w3,w4,w68,w210],0x100050000003f4e0045cc205001eb0028a4052000001b00001b01b041200000401de4044c20),
([w0,w1,w251,w147,w2,w3,w4,w68,w210],0x100050000003f4e0043ba205b50042d0028a40001eb40001000010101200000401d04c40),
([w0,w1,w251,w2,w3,w4,w68,w210],0x103ba301df04303ba1df02d01b03ba405040430381df3ba20002d5d20028c3ba2028c5028c4028c2d028c3028c1203ba1df05304102d1804301d620128c),
([w0,w1,w147,w2,w3,w4,w68,w252,w210],0x1028a3be00001205b5001ec05000501a03f4e0053dc2005b50052e001018b50500010100101000501d0),
([w0,w1,w2,w3,w4,w68,w252,w210],0x103dc6803dc680068018a1204915b02aa6802aa2e202e2aa03903dc5051f2051a018a5052e03dc1c201c6b201c2018a1c01c2e01203dc680162012018a102e1805101c1),
([w0,w1,w147,w2,w3,w4,w68,w255],0x1028a028a012028a03fc101b028a0503f4e403fc40052003fc420028a01cf501cf403fc1cf01201cf12028a0104101b3fc041201d201cf1),
([w0,w1,w147,w211,w2,w3,w4,w68,w210],0x10004520000401a504e404028a40044e01eb4001ae4051a001b840041f201000010120100000404c403b40),
([w0,w1,w147,w2,w3,w4,w68,w212,w210],0x1052900001205001ec2000001a503f4e001aa5005006d5001018b505000101001d01000502a50),
([w0,w1,w147,w2,w73,w3,w4,w68,w210],0x1003be04e802901eb01eb02901000001f0403f1eb101b2cb039001eb01eb001b001f01eb0101b01b0001b01b04c104f0791b0),
([w0,w1,w147,w2,w77,w3,w4,w68,w210],0x10003001eb0028a3be00100003f4e0501012be032e001eb01200101000101010010004c101ec01a910),
([w0,w1,w147,w2,w3,w81,w4,w68,w210],0x1002901f029000004e801eb100401f013f0012ac015b001203aa0010101f2da010010100101f104c1001d04d10),
([w0,w1,w147,w2,w3,w81,w68,w210],0x103dd303dd3004a92904a9304a9303dd505203f34e04a9503dd5204955b01204a952002da3dd202da520102da4a902da32010293dd053201d01ec4a9053201d02da1),
([w435,w0,w1,w2,w3,w4,w68,w210],0x102901f01f02903a01f202901d01f03a029203c901f038a5e019e02901d01f05e01d4801ab38a02901d201f05e1d201d6201ab5c20),
([w0,w1,w211,w2,w3,w4,w148,w68,w210],0x1001df20320040000418204f00191a004e40402f84000401ad4001005f40000120001d00001ab40),
([w0,w1,w2,w3,w4,w148,w68,w212,w210],0x1068000682018a720320018a7200003a20018a18203a0700191a003f4e0070707070007001d0301d0000),
([w0,w1,w2,w73,w3,w148,w68,w210],0x10290292f01f202901ad01f02904b0002903a001ad201b4e029204b01f01ad02eb6901b02903a01f201ad205e1b05e4f05e2eb),
([w0,w1,w2,w436,w3,w4,w68,w210],0x102901f01f02901ad201f029018201ad002901801f01ad201ad029201801f01ad28b02eb69201802903a01f01ad205e18201805e2eb),
([w0,w1,w2,w436,w4,w68,w210],0x102901f01f0290201f0290201f020292028b201f028b2028b20290201f0202028b2),
([w0,w1,w2,w77,w3,w4,w148,w68,w210],0x1002992f032000001ad01ad299201ad02f8300299320299000003f4e0303010102991a90001000303a0001ab300),
([w0,w1,w2,w3,w4,w437,w68,w210],0x1029029001f01f01f02902d28f202d5d201f202903203201f4e03a029201fa1201fa1201f01fa2d01fa3029012016201f04b01d011fa),
([w0,w1,w2,w3,w4,w437,w210],0x102901f01f029028f201f20290201f4e028f2029201fa201f01fa28f01fa20290201f028f20201fa2),
([w0,w1,w2,w3,w4,w438,w68],0x102b01f01f02f02b02f0202b01f02f02af202b201f02f02af20202b01f02f0202af2),
([w217,w0,w1,w211,w2,w3,w4,w68,w210],0x1000400000191a004045cd200402d0010000012000000483b001ae4004202d1b8000120),
([w0,w1,w211,w2,w439,w3,w4,w68,w210],0x1000100007a1ae03b301018d00191a0018d03b4012001018d0003b00003b001200480000480483b0),
([w0,w1,w211,w2,w261,w3,w4,w68,w210],0x10001000011ae05f0101b8100191a001805f012001018e10005f189205f505f405f2d005f305f000002c00105f1),
([w0,w1,w2,w261,w3,w4,w68,w210],0x10101012018019b104f03812b205f011f2019b120101911a01018205f05f189205f205f205f19b005f204980103b103b1803b2c201805f2),
([w0,w211,w2,w261,w3,w4,w68,w210],0x10189301043201802d04f01205301019b1018940191a504019b420430189420042019b420001d053041019b1802c043012),
([w0,w2,w261,w3,w4,w68,w210],0x1018920189202019b2019b2019b2018920202019b2018920191a202019b202018920202019b20202),
([w0,w1,w239,w211,w2,w3,w4,w68,w210],0x1000400000191a001b8045ce200401b8001ae400400001000001201200000018d403b40),
([w0,w1,w251,w211,w2,w3,w4,w68,w210],0x1000400000191a004045cf20049402d001ae40002d00010000012012000000103b40),
([w0,w1,w211,w2,w3,w4,w440,w68,w210],0x1001df04320049400001804f00191a0404e04041df20004940469001005f40000120001040005c40),
([w0,w1,w441,w211,w2,w3,w4,w68,w210],0x1000400000191a00401ae00402d0000402d0001ae0000012012000000107a3b0),
([w0,w1,w211,w2,w3,w4,w68,w264],0x101ae01ae043201ae02d04f01ae0191a504039c420004202d39c2001ae01bc501bc401bc2d01bc301bc1201ae05304102d1804301201bc1),
([w0,w1,w211,w2,w3,w4,w68,w212,w210],0x1057a201a30001201a30018201a500193000195019501aa500018a506d500105f501a5000193012001d01a30001902a50),
([w0,w1,w211,w398,w2,w3,w4,w68,w210],0x107a07a0400001ae0191a04040051a0402b8001ae00402b8001ae01ae0000010120000007a3b029b40),
([w0,w1,w211,w2,w73,w3,w4,w68,w210],0x1002b802d4f201df01b801b807a1ae0530000191a04f01b84204304f2cb004f1f01b801691b2004f004f01b801004f20003a01d03b100794f0),
([w0,w1,w211,w2,w77,w3,w4,w68,w210],0x103003001b8007a1ae0043000191a001b852031902be300299301b801b800101000100120030003b3001a930),
([w0,w1,w211,w2,w399,w3,w4,w68,w210],0x107a07a01df01b8001df007a501df001ae0191a001b807a301ae001df01b807a182001ae0000180018207a00007a3b00180),
([w0,w1,w211,w2,w3,w81,w4,w68,w210],0x1033bb0049407a1ae00002d02d02d0019305031902d02ac300491f3031f202d0010100100012001003b30004d30),
([w0,w1,w211,w2,w3,w81,w4,w210],0x101df03bb3003bb1df04f202d03bb404201931a043203bb4204945b01f3202d002c93bb202c940102c92d02c9301203bb1df04101d02d1d043012012c9),
([w0,w1,w211,w2,w3,w4,w68,w82,w210],0x101df000004940018000040191a00403de4000401ef400105f40000012001000006f40),
([w0,w1,w211,w2,w3,w400,w4,w68,w210],0x101ae01ae01df007a5007a002b802b807a0191a007a302b801ae001df07a1202b8001ae00010001207a0007a3b00010),
([w0,w1,w211,w2,w3,w4,w401,w68,w210],0x101ae0001ae0301df07a0302d007a0193031ee002d01ae001ae01df02d001ae01bc0100001207a0107a3b000029a30),
([w266,w0,w1,w2,w3,w4,w68,w212,w210],0x101d200001d20003a200000191a0002c02a1d02c0002c00482a01d000480707e1aa001d2018a106d18075010),
([w266,w0,w1,w2,w3,w4,w68,w210],0x101d01d01d01d03a01cc01d01d01d03a01fc4bb202c01fc1d01fc4a019e01d01d4801d04a01d4802a1fc01d2b3801d6201d1f204a1d201d6202a1d20),
([w0,w1,w2,w3,w4,w68,w212,w442,w210],0x102a7e2012000000120120004a202e2000000191a0002a02a18802a02a0002a000482a02a0000),
([w0,w1,w2,w3,w4,w68,w212,w423,w210],0x1077e2012000000120120002e202e2000000191a000188001880188000188001d201d030000),
([w0,w1,w398,w2,w3,w4,w68,w212,w210],0x107e07e007e0568200056a20001aa00191a00000506806a001aa029b505000101001d0100007e2a0),
([w0,w1,w2,w73,w3,w4,w68,w212,w210],0x102f390006a0392039068039206d06d07e1aa039201c31cc200000191a03a01f90750390791b03903906d0103900791cc01cc03a01d02a100),
([w0,w1,w2,w77,w3,w4,w68,w212,w210],0x1032f0000120002e206d007e1aa00018a30000191a005030101a9302e0001882e03003a030002a300),
([w0,w1,w2,w267,w3,w4,w68,w212,w210],0x102e6a20000392001806d02e03907e1aa006d0390000191a006d506d01802e1ce02e006d701882e018003a03a006d1802a1800),
([w0,w1,w2,w267,w3,w4,w68,w210],0x1019a6a019a6a03906d206d206d2019a6a06d0391f20019a6a0181901ec3a06d206d05a19a205a2e203906d5a01ce2e2018204a6a03a204a3a06d204a18201804a1ce),
([w0,w1,w2,w267,w4,w68,w212,w210],0x1019a12019a300101201c3018002e039019a500191a507507505a19a205a7201c20105a2e07201d01d201c3201d02e1807505a1),
([w0,w1,w2,w267,w4,w68,w210],0x1019a2019a202019a20202019a20192020205a19a205a205a205a205a2019a20202020205a2),
([w0,w1,w2,w399,w3,w4,w68,w212,w210],0x107e07e007e068182006d01820068007e7207e1c2068001aa00191a0007e701aa0180180001801807e01d01d0007e2a00),
([w0,w1,w2,w3,w81,w4,w68,w212,w210],0x103290000120495b07e1aa00000392003906d3000193050300107f301001003001d03002a3000),
([w0,w1,w2,w3,w4,w68,w212,w82,w210],0x1068068018a1c200000018a1c20495b002e02e201c00051ee00191a0001c01c01c01c0001c00101d010000),
([w0,w1,w2,w3,w269,w4,w68,w212,w210],0x10120001018a7201c307e1aa001c30003920039039000191a07507500101010101001001d0101d02a1000),
([w0,w1,w2,w3,w269,w4,w68,w210],0x1019c68019c682012019c68011f2001ac6801ac101ac39201ac392019c68011a012011f201f905819c201205818a2058120581ac01206819c012018a1201d6201d1ac01d0158),
([w0,w1,w2,w3,w269,w68,w212,w210],0x1019c12019c3001001c301801ac2e202e039019c500191a507501ac505819c20587201c2010581ac07201d01d201c3201d01ac180750581),
([w0,w1,w2,w3,w269,w68,w210],0x1019c2019c20201ac201ac201ac2019c201a20201ac205819c2058205820581ac0582019c2020201ac2020582),
([w0,w1,w2,w3,w4,w68,w212,w443,w210],0x10682068000000018a720002e202e2000000191a00070707070007001d01d030000),
([w0,w1,w2,w3,w400,w4,w68,w212,w210],0x107e01aa001aa0120007e7207e1c007e06a12006a06a07e00191a007e72001aa010100100107e01d01007e2a000),
([w0,w1,w2,w3,w4,w401,w68,w212,w210],0x107e01aa000001aa03682006807e036a2006a007e00193030001aa029a30101000307e01d0307e2a0000),
([w0,w1,w2,w3,w4,w68,w271,w212,w210],0x101aa0007e1aa001aa068012068006a06a1206a0007e1aa001aa0191a0007e1aa010101000107e1aa01d07e2a010000),
([w0,w1,w2,w3,w4,w68,w271,w212],0x10007e1c0681206801c302e2f206a02e039007e70191a50750750719d201201c20768072e07201d207e101c32068102e18075071),
([w0,w1,w2,w3,w4,w68,w271],0x102b02b02902b02f02f02b0202902f02b2019d202902f019d202b0202902f02019d2),
([w0,w1,w2,w444,w3,w4,w68,w210],0x102b02b02902b02f02f03d01202902f03d0102902f03d03d03d203d02f003d02b0102902f029b19e201803d),
([w0,w1,w2,w3,w4,w68,w445,w210],0x102b02b002b02902902b02f02f02f01aa01aa051a02902f01aa01c6b201c202902f0102b01d6201202902f05101c1),
([w85,w0,w1,w2,w73,w3,w4,w68,w210],0x1002ca04b048d01e01e02ca69f01000001b01b01b01b001b01e0100001e01e01e0002cb2f04b00001b01b0),
([w0,w1,w2,w73,w3,w383,w4,w68,w210],0x1003ed04b02cb2f04b02804dd0280280280693ed010000006901b01b01b0280028002802801b0001b01cc01b079100),
([w0,w1,w2,w3,w383,w4,w68,w210],0x1059d3ed04dd01059d3ed01202802802802802803ed59d0101012028028028028002802820793ed0107910791cc202d8018079),
([w0,w1,w238,w2,w73,w3,w4,w68,w210],0x1003be04e802fd01eb01eb03be6a8051f9000001b0403f1b01b2cb01b392000001b001b01eb01b01b01b20001b01b01de1b04f01e1b0),
([w0,w1,w2,w73,w3,w279,w4,w68,w210],0x1004ae04b02cb2f04b01ad049b01ad01ad0691f0694ae036900000069003f1b03f1b01b00690796901ad076900001b04f01b05e100),
([w0,w1,w2,w3,w279,w4,w68,w210],0x104db3049b036904db4ae03201ad01ad01ad01ad01ad1f204db4ae03013f001ad28e074db2010769076b201ad0705e4ae05e305e105e18201ad01805e7),
([w0,w1,w2,w95,w73,w3,w4,w68,w210],0x10038b01bd039901bd01bd038b49e02e910002cb2f00000004b01f901f901f904b04b04b01bd010791b00028d04b04b06c101e4b00),
([w0,w1,w2,w95,w3,w4,w68,w210],0x1049e3039901bd29901bd01bd01bd049e38b000049e38b030101bd2032049e6e201202996e01bd06e1206e3049e38b06c320299101bd066c3201806c6e),
([w0,w1,w2,w73,w3,w4,w68,w281,w210],0x102cb2f0004af01ef04b2049c01ef01ef01ef0694af002e9100004f01cc06901cc056904b07969006901ef01c6900028d004b04b0198100),
([w0,w1,w2,w3,w4,w68,w281,w210],0x104bc4af04bc4af0049c01ef0491201ef01ef01ef01ef04bc5052052056901ef01c4bc201c6b201c01c6901ef0101984af019812010198101ef0198501981c),
([w0,w1,w2,w73,w3,w81,w4,w68,w210],0x1002901f0290002901bd01bd01bd02901692001bd0004f04e801f90203aa04b04b01f6e0791b01bd0100028d01f4b0791b04b04d100),
([w0,w1,w2,w73,w3,w81,w68,w210],0x1049f2d038b49f001bd2901bd01bd049f38b0494b201bd0049f38b039202d201bd204e8206e49f204b204b201bd04b06e206c38b06c2d206c2d201bd206c4b06c206c6e),
([w86,w0,w1,w2,w77,w3,w4,w68,w210],0x1000001e0036a900100000303010100010001e0001e0002be30029930003010),
([w0,w1,w2,w77,w3,w446,w4,w68,w210],0x100002be2f028010028002802df1e90010000001010102802800018c02803001002c001a9100),
([w0,w1,w2,w3,w446,w4,w68,w210],0x102df1e902df1e90102df1e9028011f202802802802802df1e901010120280280280280028028201a91e90101a9101a919e2028901801a9),
([w0,w1,w239,w2,w77,w3,w4,w68,w210],0x1000001b80036aa0043000005019302be300299300001010001001200300018d3001a930),
([w0,w1,w2,w77,w3,w283,w4,w68,w210],0x100002be2f06d01006d002e2032e0032e0000190003f301930102e001a930072e030030018004a300),
([w0,w1,w2,w3,w283,w4,w68,w210],0x104bd304bd6a032e04bd6a06d011f206d06d06d06d204bd6a031901006d28e074bd2072e201076b206d07204a6a04a3204a104a18206d01804a7),
([w0,w1,w2,w95,w77,w3,w4,w68,w210],0x1000001bd0036ab0049299002be30000000030303010100010100030006c301e300),
([w0,w1,w2,w77,w3,w4,w447,w68,w210],0x10039901ef00490001ef01ef01ef03990004929900001001042e0102e02991a90002e4ef000101000198100),
([w0,w1,w2,w77,w3,w81,w4,w68,w210],0x1000495b02be300001bd01bd01bd02ac300491bd1f01bd00030303030301010010010003001a93004d300),
([w0,w1,w2,w77,w3,w4,w68,w82,w210],0x1039900000495b001ef01ef0039900029900010005042e0102991a902e0002ad2e0001010006f100),
([w0,w1,w2,w3,w448,w4,w68,w210],0x102b02b029028018202902802802902803d01802901820280280280280028028202b028828d029028819e20288018028),
([w0,w1,w2,w3,w449,w4,w68,w210],0x102b02b02902b03202902b02f02f05db02b03029002f02b5db01029076b202f0702b03ec302903ec18203ec018073ec),
([w0,w1,w2,w3,w4,w68,w450,w210],0x102b02b002b02902902b059e02f029059e05205202902f02b59e01c6b201c02902f01802b04de1d201d02904de04de501c4de),
([w89,w0,w1,w2,w3,w81,w4,w68,w210],0x1000495b036ac000002d02d00303030010100100003001cb4d00002ac300002d1bd03010),
([w0,w1,w2,w3,w81,w4,w114,w68,w210],0x1004d2901f4d00495b01f101e81fb0000006c06c06c001d01d01d01d004d04d04d7f004d00001cb4d001cb01cb4d04d00),
([w0,w1,w2,w3,w81,w4,w451,w68,w210],0x1002ac38b07f00495b07f02ec18f0000001bd104b06e1001010101007f2ec207f0018c07f003001039004d1000),
([w0,w1,w2,w3,w4,w451,w68,w210],0x102ec18f02ec18f07f018f07f1fd07f02ec18f06e106e1201b202ec18f010120101b07f2ec207f007f07f07f202ec18f0104d19e201fd104d1b019e07f),
([w0,w1,w251,w2,w3,w81,w4,w68,w210],0x1000495b036ad000002d02d004050193002ac300002d0010100100012003001d0004d30),
([w0,w1,w2,w3,w81,w4,w287,w68,w210],0x100329031f00495b012033af0000003202032bf030193003f301930010107f300100300301d001d000),
([w0,w1,w2,w3,w4,w287,w68,w210],0x103af302b3af68201f32068018a3018a1202bf6802bf302bf3a201f9203af6801931a003f14e03a03af72012076b2018a702bf707203af6801201d62018a102bf1d01d071),
([w0,w1,w2,w95,w3,w81,w4,w68,w210],0x1000495b036ae00001dd01bd01bd02ac300000030303030301010010010003006c30034d200),
([w117,w0,w1,w2,w3,w4,w68,w210],0x102901f01f0290198101f0290101f03a02920101f06f19801029014801f019801d06f029016201f01981201206f5c20),
([w0,w1,w119,w2,w3,w4,w68,w210],0x102901f01f4902903bc101f029051ee01f03bc4202938205201f03bc420029202ef501f02ef3bc01202ef120290101f0183bc04120162012ef),
([w0,w1,w2,w120,w3,w4,w68,w210],0x102901f01f4902901ef01ef02901ef01ef002901801f01ef20182029202bc2e01f01ef02bc692018029019828d01f01ef2019818201801982bc),
([w0,w1,w2,w3,w4,w452,w68,w210],0x103d03d01203d02903d02b02f02f02f02b0101202902f03d03d2003d03d03d02b0102cd19e202902f02cd4f03d),
([w0,w1,w2,w3,w4,w453,w68,w210],0x102f802b03202f802902f802b02f02f02f02b032002902f02f801076b202902f0702b0101d6202902f01d071),
([w0,w1,w2,w3,w4,w68,w454,w210],0x102b02b002b03de02902b02f02e02f02b0520502902f03de01c6b201c02902f0102b01620102902f05101c1),
([w0,w1,w2,w3,w4,w68,w455,w210],0x103d03d03d03d02902902b02f02f02f02b0120102902f03d003d02903d03d202b029a19e20102902f01803d),
([w0,w1,w2,w3,w4,w68,w456,w210],0x102b01aa01aa01aa02902902b02f02f02f02b0031ee02902f01aa076b20102902f07202b01d620102902f0182071)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P 900 p.2 [])
noncomputable def b19_D8 : List StD := ([
([w0,w1,w457,w2,w3,w4,w68,w210],0x10000000000038405001de004c00001c804c0000004c0),
([w0,w1,w458,w2,w3,w4,w68,w210],0x10004000001a0018d0384004018d003b000003b420000003b0),
([w0,w1,w2,w3,w4,w68,w459,w210],0x102b1c000010004a00002a01a0002a02a02a0001c8002a02a0000),
([w0,w1,w402,w147,w3,w4,w68,w210],0x10005000040001de0003f4e004c04c00001c804c000001904c0),
([w0,w1,w2,w460,w3,w4,w68,w210],0x10000005e02b380301ab05e0003f0001ab00001ab0000001ab001ab),
([w0,w1,w461,w2,w3,w4,w68,w210],0x10000006c000002b380006c0304d01d900004d0000004d04d),
([w0,w1,w2,w3,w4,w68,w462,w210],0x102b3800006f05b001980000500006f06f0000006f00000),
([w0,w1,w2,w463,w3,w4,w68,w210],0x100000002b3802a0104a001900002a01d90002a02a000002a01902a),
([w0,w1,w403,w2,w3,w4,w212,w210],0x10348820012004a3200000000001a02a01d90002a02a007b00002a02a),
([w0,w1,w403,w2,w3,w81,w4,w210],0x1004880006c06c00303000495b04d00404d001d90004d0007b0004d04d),
([w0,w1,w403,w2,w3,w4,w401,w210],0x1003b804880488048800488030003b8029a000029a01d90000048807b0000029a),
([w0,w1,w464,w2,w3,w4,w68,w210],0x10000005e0003f001ed05c301ab05e01ab038a0000038a00000038a038a),
([w0,w1,w6,w2,w436,w4,w68,w210],0x1000000000001ed05e305c01805e4028b00000000000028b),
([w0,w1,w6,w2,w3,w4,w437,w210],0x10000002cc0004e001ed02cc305c028f2cc05c401fa0000000000001fa),
([w0,w1,w6,w2,w3,w4,w438,w68],0x10000004cf000005c304cf05c05c4cf05c4002af000000000002af),
([w0,w6,w2,w261,w3,w4,w68,w210],0x100010000100000191a001ba001891bf03b301019b1ba01203b40000029c29800),
([w0,w1,w465,w2,w3,w4,w68,w210],0x1000000000002b3802a0104a02a01fc01d90001c801fc0000001fc01fc),
([w0,w1,w6,w2,w267,w4,w68,w210],0x1000000001900019a6a04a320101804a505a05a0005a0004a000005a),
([w0,w1,w6,w2,w3,w269,w68,w210],0x1000000001a00019c6803e320101ac29e03e5058058000580003e0000058),
([w0,w1,w6,w2,w3,w4,w68,w271],0x1000000000004cf01c31dc201ed04cf075019d00000000000019d),
([w0,w1,w466,w2,w3,w4,w68,w210],0x10005b000000001ed06f06f019805c406f000006f0000006f029c),
([w0,w154,w2,w3,w4,w68,w389,w210],0x1000000100010001db0505050012018c1d90006b00298606000190),
([w0,w1,w467,w2,w3,w4,w68,w210],0x10000001b000002b3801c30100590590001dd00590000590059059),
([w0,w1,w468,w2,w3,w4,w68,w210],0x10000000000013801c300104c04c00490004c0000004c04c),
([w0,w1,w469,w2,w3,w4,w68,w210],0x103003000001a002d0383001f302d03b03b018c1d900003b320000003b03b),
([w0,w1,w2,w3,w4,w68,w470,w210],0x102b1c000010002e00002a00002a00000002a1c200000),
([w0,w1,w154,w25,w3,w4,w68,w210],0x100000101b0001b0002d003f059059050000000059019059059),
([w0,w1,w154,w147,w3,w4,w68,w210],0x10001000010001b0003f004c04c050000000001904c04c),
([w0,w1,w471,w2,w3,w4,w68,w210],0x10000001b000002b3801c3010590590595e82050401db01db00000590059059),
([w472,w0,w1,w2,w3,w4,w68,w210],0x1000000000001000000000003840520000120),
([w473,w0,w1,w2,w3,w4,w68,w210],0x1000000000001000000000003840041f000120),
([w0,w1,w2,w3,w4,w68,w474,w210],0x102b1c01c000101c004a01ff04b004a040001c01c01c000004a04a004a00),
([w404,w0,w1,w2,w3,w4,w68,w397],0x10000001b0000000000000590059048901c104ef10001820),
([w404,w0,w1,w2,w73,w4,w68,w210],0x1001fe04b0000004001b004000001e059000404b01f401f4001b0),
([w0,w1,w475,w2,w3,w4,w68,w210],0x10000000000013801c304c0104c04c0504c03ca04c00000004c04c),
([w476,w0,w1,w2,w3,w4,w68,w210],0x1000000000001000000000003840002d5d00120),
([w0,w1,w2,w3,w4,w68,w477,w210],0x102b380000105b002e01c000501a0001c01c01c000001010000),
([w215,w0,w1,w2,w3,w4,w68,w478],0x1000000000003ce00000000000050042fa0010),
([w215,w0,w1,w2,w3,w4,w68,w397],0x10000000000000000000004c03ce01002881004c0),
([w9,w0,w1,w147,w3,w405,w68,w210],0x10040452000404000401ec0000000001cb001bb05003f0401b0),
([w9,w0,w1,w2,w479,w4,w68,w210],0x100000000040404f004000001f8004819001bb044b040469001b0),
([w9,w0,w1,w2,w3,w4,w480,w210],0x100040004f000420404f0000000004819001bb043a80402cc40010),
([w9,w0,w1,w2,w3,w4,w481,w68],0x10007d0001fe000404004f0000000048190044b07d0401fe001b0),
([w9,w0,w294,w2,w3,w4,w68,w210],0x10004000001a0404018000000000481900439e051a0401ba40010),
([w9,w0,w1,w2,w3,w482,w68,w210],0x100040000004040180000000004819001bb050404690010),
([w217,w0,w294,w2,w3,w4,w68,w210],0x10004000001a0040100000000000439e2004202d2000),
([w0,w1,w294,w2,w3,w4,w68,w210],0x10001000001a0018013803b0105d103b03b39e203b503b403b1ba03b300000003b03b),
([w0,w294,w2,w3,w4,w68,w210],0x1039e301043201802d04f039e4051a0401ba420120530101ba104301d03b303b101ba03b402c),
([w217,w0,w1,w2,w483,w4,w68,w210],0x10004000001a0018d010000000000042fa20042000120),
([w217,w0,w1,w2,w3,w482,w68,w210],0x10004000001a004010000000000042dc20002d200120),
([w217,w0,w1,w2,w3,w4,w68,w484],0x10004000001a00403cf00000000000004202d200120),
([w217,w0,w1,w2,w3,w4,w68,w397],0x103cf001000001a00180000003cf000003b03cf001290288100120),
([w217,w0,w1,w25,w3,w4,w68,w210],0x1000400504004000180000000018d0004004018d018d01820),
([w217,w0,w1,w2,w3,w81,w4,w210],0x1000002d000401a040100000000000405b401f40400120),
([w9,w0,w1,w2,w3,w4,w68,w485],0x100000007d005050180000000004819007d0501bb01fe0010),
([w71,w0,w1,w2,w3,w4,w218,w210],0x101001004a0002a0002a0000002a00048029800004a01a02a0),
([w266,w0,w1,w2,w3,w4,w68,w210],0x1000000000002a000000480004802a02b3802a01f104a02a02a0),
([w0,w1,w2,w3,w4,w218,w389,w210],0x1001c02a00010002e0001a02a0002a002a0005002982a060000),
([w0,w1,w2,w3,w4,w68,w218,w397],0x103d81c2000010001800002a01a00002a02a000002a02a00002a),
([w0,w1,w2,w3,w4,w68,w212,w210],0x102b70000120002e200000191a0002a02a02a0002a002a02a0000),
([w0,w1,w2,w486,w3,w4,w68,w210],0x1000001dd04b02b3804a0100000504a01802e0006b2e0004a004a04a00),
([w0,w1,w2,w3,w297,w4,w68,w210],0x10004902b3801f1c00004b01001a05074001010010000101f8061000),
([w0,w1,w2,w3,w4,w68,w485,w218],0x1000010002e00005001a0001c01c01c00001d0010000),
([w9,w0,w1,w2,w3,w487,w68,w210],0x107d07d00004048a00404048a0000000004819007d448a050401fe00180),
([w215,w0,w1,w2,w3,w4,w68,w210],0x1000000000004c0000000000038405001de004c0),
([w217,w0,w1,w2,w3,w4,w68,w210],0x10004000001a0018d03b000000000003840041f018d003b420),
([w488,w0,w1,w2,w3,w4,w68,w210],0x1000000000004c000000000003840504c05d4004c0),
([w9,w186,w1,w2,w3,w4,w68,w210],0x10000004f000404060018c00000600481900001bb00029801bb),
([w9,w0,w1,w425,w3,w4,w68,w210],0x100000004004c0404c0000000004c00001bb004c04c0),
([w489,w0,w1,w2,w3,w4,w68,w210],0x10004000001a00403b00001db000000038403b041f05d4003b420),
([w9,w427,w1,w2,w3,w4,w68,w210],0x100058c00180005050506018c0005006002c048190050298504d80500298502c2),
([w9,w0,w1,w2,w3,w81,w4,w389,w210],0x100000000000005000000000058c0000480004003a800010),
([w9,w0,w1,w25,w3,w4,w68,w397],0x100003eb01804f0001ec0000001803eb000590590590018002880590590),
([w9,w0,w1,w147,w3,w4,w68,w397],0x1003a901ec00003a90001ec0000003a900004c04c0003f1ec004c04c0),
([w9,w0,w1,w2,w3,w81,w4,w68,w397],0x10004900000000001ec00000019e00000000480001003a80000),
([w9,w0,w1,w238,w3,w4,w68,w210],0x1000500004040001ec00004000001de00004001de01b0),
([w9,w0,w1,w25,w73,w4,w68,w210],0x1001fe04ab0018000040404f004000001e05904800040403f405d01b0),
([w9,w0,w1,w25,w77,w4,w68,w210],0x100000018001ff00501805000001e00590480005003f505d010),
([w9,w0,w1,w25,w3,w81,w4,w68,w210],0x1000490000004ab0180005000000000000004800040003f01bd00),
([w9,w0,w1,w147,w3,w4,w68,w255],0x1000500000500403a90000000001cb48b00003f400429010),
([w9,w0,w1,w147,w3,w81,w68,w210],0x10000000505b050501ec05000001d0001cb000403f5001f010),
([w9,w0,w1,w2,w436,w4,w68,w210],0x10000000004040180000000004819001bb010401ad40010),
([w9,w0,w1,w2,w3,w4,w437,w210],0x10000004f0004e40404f0000000004819001bb0104028f40010),
([w9,w0,w1,w2,w3,w4,w438,w68],0x10000001fe000404004f00000000481900107d0401fe0010),
([w9,w0,w2,w261,w3,w4,w68,w210],0x1000400001800000191a04040000000481901bf189051a04019b40100),
([w9,w0,w1,w2,w267,w4,w68,w210],0x100000005e901905050180500018001d00048190019a505052c806d50010),
([w9,w0,w1,w2,w3,w269,w68,w210],0x100000005ea0191a05050180500018001d00048190019c5051a01d01ac50010),
([w9,w0,w1,w2,w3,w4,w68,w271],0x100000007d005050180000000004819007d0501bb01fe0010),
([w0,w1,w2,w3,w490,w4,w68,w210],0x100002b3801c305e005e00691f0003f05e03f404f006906b6905e00001f805e05e0480),
([w9,w0,w1,w2,w73,w3,w81,w68,w210],0x10000001e004901e000004ab05000000000000480002d03a804b0000),
([w0,w1,w2,w3,w491,w4,w68,w210],0x100002b3804a01001dd004a00004a03f50102e006b2e00004a004a000),
([w0,w1,w2,w3,w492,w4,w68,w210],0x100007d01c301bb00003ec00007d03ec02fa0006b2fa0007d0007d000),
([w0,w1,w2,w3,w4,w298,w68,w210],0x1003a82b03a81f004901f10001803a8001a06703f5003a803a801000001d01d0000),
([w493,w0,w1,w2,w3,w4,w68,w210],0x10005b0000000401000000000003840501bb05d40010),
([w9,w0,w1,w119,w3,w4,w68,w210],0x1000495b0000400404018000000000481900401ee01bb0401bb010),
([w0,w1,w2,w3,w4,w494,w68,w210],0x1048a07d01c3048a0048a07d001fe01fe07d007d01bb01fe048a006b2dc00007d007d0000),
([w0,w1,w2,w3,w4,w68,w495,w210],0x107d03d803d803d801bb007d01fe0007d07d00003d801000007d07d00000),
([w9,w0,w1,w3,w4,w68,w456,w210],0x107d04f8004f801bb007d01fe0004f8000007d019000007d001ee0290010),
([w0,w1,w2,w228,w3,w4,w68,w210],0x10000005e02a90301ab05e0003f0001ab00001ab01ab000001ab0190),
([w0,w1,w2,w10,w436,w4,w68,w210],0x100000002a90305c4e0180000007000070700000048190),
([w0,w1,w2,w10,w3,w4,w437,w210],0x10000002cc02a90305c4e02cc0004e0007000070700000048190),
([w0,w1,w2,w10,w3,w4,w438,w68],0x100000058d0302cf05c05c58d0000000700070700000048190),
([w0,w2,w10,w261,w3,w4,w68,w210],0x100030000100001bf189030101ba05f3b00191a001ba03b000000004819),
([w0,w1,w2,w408,w3,w4,w212,w210],0x1070012004a720000000000191a02a00002a02a007b0002a0190),
([w0,w1,w2,w232,w3,w4,w68,w210],0x100000002b3802a0104a001900002a00002a02a000002a0190),
([w0,w1,w2,w10,w267,w4,w68,w210],0x1000000019a6a0320101800190000707000707004a000048190),
([w0,w1,w2,w10,w3,w269,w68,w210],0x1000000019c6803201029e001a00003e03e0003e03e003e000048190),
([w0,w1,w2,w10,w3,w4,w68,w271],0x100000002cf0302a9058d0000001dc00001dc01dc00000048190),
([w0,w1,w2,w496,w3,w4,w68,w210],0x10000006c02b380006c00000304d00004d0000004d00),
([w0,w1,w2,w3,w4,w68,w497,w210],0x102b3800006f0495b001980000500006f06f06f0006f006f07b0000),
([w0,w1,w2,w407,w3,w81,w68,w210],0x10000006c00495b04d06c00304e001f04d04d00004d004d048c000190),
([w0,w1,w211,w2,w3,w4,w68,w210],0x1000400000191a0018d0384004018d003b000003b420000003b0),
([w0,w1,w2,w408,w3,w81,w4,w210],0x1000006c06c00495b04d00030700404d00004d00007b004d00),
([w0,w1,w2,w498,w3,w4,w68,w210],0x1000495b00002a906f06f0198000002a906f00006f06f000006f0190),
([w0,w1,w499,w2,w3,w4,w68,w210],0x1000000000002b3801c30790790740790018c018c01000000079029c),
([w0,w1,w2,w500,w3,w4,w68,w210],0x100000002b380305e05e0003f03f0070000707000005e0190),
([w501,w0,w1,w2,w3,w4,w68,w210],0x1000000000001000000000002b3800003010),
([w0,w1,w2,w3,w4,w68,w502,w210],0x102b3805eb000198010019802e9000501c0001c01c01c0000019807b0000),
([w85,w0,w1,w2,w3,w4,w68,w397],0x10000000000000000000007904d90100010790),
([w0,w1,w503,w2,w3,w4,w68,w210],0x1000000000002b3801a90101a907401a9018c0018c0300000001a9029c),
([w0,w1,w2,w504,w3,w4,w68,w210],0x100000002b3804a0104a0019003f0070000707000004a0190),
([w86,w0,w1,w2,w3,w4,w68,w397],0x10000000000000000000001a904ac00100101a90),
([w505,w0,w1,w2,w3,w4,w68,w210],0x10000001b000005900000000590002b3801c301f100590590),
([w506,w0,w1,w2,w3,w4,w68,w210],0x100000000000790000000000048d01c301cd00740790),
([w13,w0,w1,w2,w73,w145,w68,w210],0x1002f04b0000001cd00790000000790790003ed02d801cd01cd040790),
([w13,w0,w1,w2,w394,w4,w68,w210],0x10000005d000007900000000790003ed02d801cd01cd040790),
([w507,w0,w1,w2,w3,w4,w68,w210],0x1000000000001a9000000000002b3801a901007401a90),
([w13,w427,w1,w2,w3,w4,w68,w210],0x10004b0028904b00180006018c000180060028900038e028904d800502980289),
([w13,w0,w1,w2,w73,w4,w68,w397],0x1004ad04b0000001b0000790000079079007904ad0288028807901b0790),
([w508,w0,w1,w2,w3,w4,w68,w210],0x10000001cd0000018000000005e00048d01c301cd005e0180),
([w13,w0,w1,w2,w73,w148,w68,w210],0x1002f1cd04b2000000001b001cd000005e05e0004ae05e01cd01f0405e0),
([w13,w0,w1,w2,w436,w4,w68,w210],0x10000005d0000018000000005e00048d05e301cd01cd05e4028b5e0),
([w13,w0,w1,w2,w3,w4,w437,w210],0x100000028f1cd20004e001b0000000028f00048d02cc301cd002cc401fa2cc0),
([w13,w0,w2,w261,w3,w4,w68,w210],0x10001d0001d01800000191a0019b0000019b0001bf18901ba301ba1001ba101ba40),
([w350,w0,w1,w2,w3,w4,w68,w210],0x10000001b0000018000000004a0002b3804a01f1004a0180),
([w13,w0,w1,w2,w267,w4,w68,w210],0x10000001d00190001801800018004a004a00019a6a04a302c8104a1804a505a4a0),
([w13,w0,w1,w2,w3,w269,w68,w210],0x10000001d001a00018018000180029e001ac00019c68029e3029e10029e505829e0),
([w13,w0,w1,w2,w73,w81,w68,w210],0x1002f0004b05d001d01d004b04b01b00006c06c06c00038b06c06c01f04b06c0),
([w509,w0,w1,w2,w3,w4,w68,w210],0x10000000000010000000000048d019801cd0074010),
([w13,w0,w1,w2,w120,w4,w68,w210],0x1000490005d0000018000000001980004af019801f01cd0401980),
([w0,w1,w510,w2,w3,w4,w68,w210],0x1000000000003840504c05d4004c00001c804c0000004c0),
([w0,w1,w2,w511,w3,w4,w68,w210],0x10000001b02b380301ab0180003f0001ab00000000005c1f0029c),
([w0,w1,w512,w2,w3,w4,w68,w210],0x1000000000002b3801c307900740790001dd007900000079029c),
([w0,w1,w513,w2,w3,w4,w68,w210],0x10000002d000002b38004d02d0304d01d900004d0000004d029c),
([w0,w1,w2,w3,w4,w68,w514,w210],0x102b3800006f05b002e0000500006f00000006f00000),
([w0,w1,w392,w2,w73,w3,w68,w210],0x1001ed02d80000001b002f02d02d807901b07900790000007901f8001f029c),
([w0,w1,w228,w18,w3,w4,w68,w210],0x10000001b0003f00070601801ab01ab0300001ab000001970601ab),
([w0,w1,w2,w228,w3,w4,w68,w397],0x10000001b04b80101ab0180003f00000001ab01ab000001ab01901ab),
([w0,w1,w2,w515,w3,w4,w68,w210],0x100000301b02b3801c305e0000028e05e01800001801800005e05e0190),
([w0,w1,w2,w516,w3,w4,w68,w210],0x1000300302d02b38001f302d007000301000010007b0006300),
([w0,w1,w2,w3,w4,w68,w517,w210],0x102b5c00005c60002e200000000707070007005c07b0000),
([w0,w1,w2,w228,w73,w3,w68,w210],0x1002a905e00002f02d01b05e0001b0001b005e001b01b0005e05e01f0190),
([w0,w1,w518,w2,w3,w4,w68,w210],0x10000001b000002b3804d04d05d107404d5ec2018c018c00300000004d029c),
([w0,w1,w2,w519,w3,w4,w68,w210],0x10000001b02b3803010180701903f00070000707000001d0190),
([w89,w0,w1,w2,w520,w4,w68,w210],0x100006c006c0000010000000000032fa00003010),
([w89,w0,w1,w2,w3,w4,w68,w397],0x10000001b0000000000000004d03ee0002881010120),
([w89,w0,w1,w2,w73,w3,w68,w210],0x1001af06c0000001b001b006c000006c00002d006c06c01b01b0),
([w0,w1,w2,w3,w4,w229,w389,w210],0x10006f005b060002e000070006f006f0005007b060000),
([w0,w1,w2,w3,w4,w68,w229,w397],0x104b900006f05b00100001000006f06f000006f07b00006f),
([w0,w1,w521,w2,w3,w4,w68,w210],0x10005b00000190040384050405d4001000001000000640),
([w0,w1,w2,w522,w3,w4,w68,w210],0x1000001dd002b38019801980000050740102e0006b2e0007b00019800),
([w89,w0,w1,w2,w3,w4,w68,w210],0x10000006c000004d000000000001af0006c0304d0),
([w523,w0,w1,w2,w3,w4,w68,w210],0x1000000000004c0000000000013801c3005d104c04c0),
([w166,w69,w1,w2,w3,w4,w68,w210],0x10000001b000101b06000003c803002d90197060001cb1f8006001f1d),
([w524,w0,w1,w2,w3,w4,w68,w210],0x10000001b000004d00000001cb00002b3804d005d107404d0),
([w69,w0,w1,w2,w73,w3,w68,w397],0x10048e02880000001b00007900000790790079048e01b028807901b0790),
([w0,w1,w2,w525,w3,w4,w68,w210],0x10000002dd5e02b3805c305e05e000005e01b00006b5c01b0001cb005e0190),
([w69,w0,w1,w25,w2,w73,w68,w210],0x1000003a03f02ca03a01f001b0001b01b0001e01e01e002f01b01e01b02dd1b01b0),
([w0,w1,w2,w526,w3,w4,w68,w210],0x10005b0004b02b3805c305c01000005c40100006b5c00001f8005c00),
([w69,w0,w2,w261,w3,w4,w68,w210],0x100010003a0100000191a003a00001cb1f800001bf1890530019b1010430),
([w312,w0,w1,w2,w3,w4,w68,w210],0x10000001b00000100000001f800002b3801c3005d1074010),
([w69,w0,w1,w2,w267,w4,w68,w210],0x10000003a0019000101000100101cb1f8000019a6a01c3002e1075010),
([w69,w0,w1,w2,w3,w269,w68,w210],0x10000003a001a000101000100101cb1f8000019c6801c301601ac1075010),
([w0,w1,w2,w3,w527,w4,w68,w210],0x100002b3801980198001dd0198019800005c4010102e006b5c00007b01cb0198000),
([w0,w1,w528,w2,w3,w4,w68,w210],0x1000400000191a0018d0384001df018d003b000003b420000003b0),
([w0,w1,w2,w3,w4,w68,w529,w210],0x1068000018a1c20002e2000018a0191a0002a02a02a0002a002a02a0000),
([w0,w1,w409,w211,w3,w4,w68,w210],0x10004000041e85bd001df018d00191a0018d03b03b00003b420000003b00),
([w0,w1,w409,w3,w4,w68,w212,w210],0x1068000018a520004a5200000191a0002a02a02a0002a002a02a0000),
([w0,w1,w528,w409,w3,w4,w68,w210],0x1000400000191a0018d05bd4001df018d003b000003b420000003b0),
([w0,w1,w409,w3,w4,w68,w529,w210],0x1068000018a520004a5200000191a0002a02a02a0002a002a02a0000),
([w0,w2,w261,w3,w4,w143,w68,w210],0x1003b1bf203b3200400001ba2004f003b1204000191a042001ba000001cb1f8000),
([w0,w1,w211,w2,w410,w4,w68,w210],0x1000400000191a0018d041e85ed001df018d003b003b0003b420001f80003b0),
([w0,w1,w211,w2,w3,w4,w411,w210],0x1000400000191a0018d041e85be03b01df018d003b000003b420000003b0),
([w0,w1,w211,w2,w3,w4,w412,w68],0x100400000191a00018d007a4204018d0003b00003b420000003b0),
([w0,w1,w2,w410,w4,w68,w212,w210],0x106800001d20004a1d200000191a0002a02a02a018a002a002a02a01f8000),
([w0,w1,w2,w267,w4,w143,w68,w210],0x1002c86a202c8320000002c20001902c8520003c03c03c5a02c8003c004a001cb1f804a00),
([w0,w1,w2,w3,w269,w143,w68,w210],0x100682018a3200000029e20001a018a520003e03e03e5803e003e003e001f8000),
([w0,w1,w2,w3,w4,w411,w212,w210],0x1068000018a320004a3200000191a0002a02a02a0002a002a02a0000),
([w0,w1,w2,w3,w4,w530,w68,w210],0x10068018a0001d20004a1d2000191a018a0002a02a02a018a002a002a02a01f8000),
([w0,w1,w2,w3,w4,w412,w68,w212],0x1007e0018a18200018200000191a00002a02a02a0002a02a02a00000),
([w0,w1,w2,w3,w4,w531,w68,w210],0x10068018a00018a720004a72000191a00002a02a02a0002a002a02a0000),
([w0,w1,w528,w2,w3,w4,w411,w210],0x1000400000191a0018d05be4001df018d003b000003b420000003b0),
([w0,w1,w2,w3,w4,w411,w531,w210],0x1068000018a320004a3200000191a0002a02a02a0002a002a02a0000),
([w0,w1,w413,w2,w393,w4,w68,w210],0x10001028902db02890010028902ee2f02db0102db0102db018c0018c030007b00002db029c),
([w0,w413,w2,w18,w3,w4,w68,w210],0x1000300300018c000032010180006b0001201db1c8007b00029c30606),
([w0,w1,w532,w2,w3,w4,w68,w210],0x10004000001a004038403b0405d4003b00001db1c803b420000003b0),
([w0,w1,w2,w533,w3,w4,w68,w210],0x100000002b3802a010180000002a00000000002a720029c),
([w0,w1,w534,w2,w3,w4,w68,w210],0x1000000000002b3801a901007401a90001dd001a90000001a9029c),
([w0,w1,w535,w2,w3,w4,w68,w210],0x10000001b000002b3804d005d107404d00490004d0000004d029c),
([w0,w1,w413,w2,w3,w4,w212,w210],0x10100120018200000002a0001a02a018c0002a320007b00002a029c),
([w0,w1,w413,w2,w77,w3,w4,w210],0x100000100001010001ff01a9001a900003000007b001a9029c),
([w0,w1,w413,w2,w3,w81,w4,w210],0x1000004b01001010005b04d00404d0000300007b0004d029c),
([w71,w0,w294,w2,w3,w4,w68,w210],0x100030030003002d01000000487b0000035ee004302d20319010),
([w71,w0,w1,w2,w3,w482,w68,w210],0x10001be00300030001000000487b000001af001be02d203010),
([w217,w0,w1,w2,w393,w4,w68,w210],0x10003018d018d018d0030018d01000000000002ee3003692000120),
([w0,w1,w2,w232,w393,w4,w68,w210],0x100004a04a04a02ee2f04a0104a0019004a00100002db303000004a0190),
([w71,w0,w1,w2,w3,w4,w212,w210],0x1030012004a320000002a00002a007b000000004a01a02a0),
([w0,w1,w232,w18,w3,w4,w68,w210],0x1000000001900002a0101802a02a0300002a000001970602a),
([w0,w1,w2,w232,w3,w4,w68,w397],0x100000003ef02a010180019000000002a02a000002a01902a),
([w0,w1,w2,w536,w3,w4,w68,w210],0x100000301b02b3804a01b000190028e04a01800001801800003c04a0190),
([w0,w1,w2,w313,w3,w4,w68,w210],0x100030001b02b3801c3001b0004e001f701000010100048c00610190),
([w89,w0,w1,w2,w393,w4,w68,w210],0x100006c06c06c00006c01000000000002ee300003010),
([w0,w1,w2,w393,w4,w414,w68,w210],0x1002ee2f019805bf03692001980198019801980010103019801002db690690000480198048c000),
([w71,w0,w1,w2,w393,w4,w68,w397],0x102ee001028802db0288001002880000002ee02db00002db02ee00100102db0),
([w71,w0,w1,w2,w393,w4,w212,w210],0x103001204a04a3204a00004a0100003007b000005ef001003010),
([w71,w0,w1,w2,w393,w81,w4,w210],0x100006c06c06c0030306c0100000006c00005f80369206c003010),
([w71,w0,w1,w2,w3,w81,w414,w210],0x1000002d00030300100000001cb00005b001be02d203010),
([w537,w0,w1,w2,w3,w4,w68,w210],0x10003000001a002d03b00000000000383001f302d5d03b03b320),
([w166,w71,w1,w2,w3,w4,w68,w210],0x1000300300030103a06000003c800302d935f90197029c6004810006001d2),
([w71,w0,w1,w18,w3,w4,w212,w210],0x1030012002c20002a0002a01db000007b000302a0000301a02a320),
([w538,w0,w1,w2,w3,w4,w68,w210],0x10000002d000004d000000000001af001be02d5d0304d0),
([w71,w0,w1,w2,w3,w4,w426,w210],0x10001be00302d0030004d0000004d0000001be01be030404d0),
([w71,w0,w1,w2,w3,w4,w212,w397],0x10120012002c200000000002a048f07b00002a0000101a02a0),
([w71,w0,w1,w2,w77,w3,w4,w397],0x100003f80100001010000003f80001a9001a900028801a9001a90),
([w71,w0,w1,w2,w3,w81,w4,w397],0x1003d900028d0100101000010003d9004d0004d005b104d010104d0),
([w0,w1,w2,w539,w3,w4,w68,w210],0x1000001ff301cc02b3804a01b04a00190028e04a02c00001802c00004a04a0190),
([w71,w0,w1,w2,w3,w4,w240,w210],0x103a0013a2003a201cc004a0002c00002c007b004a0002fb00404a040180),
([w71,w0,w1,w25,w2,w77,w4,w210],0x100030003f28e0003a2001000300001e01e000001e0301ff3010),
([w0,w1,w2,w316,w3,w4,w68,w210],0x10005b300002b38061c0101b0004e001f701000010100000610190),
([w71,w0,w1,w2,w3,w4,w252,w210],0x100012001cc0003000100001007b00000005b02aa101a010),
([w71,w0,w1,w147,w2,w3,w81,w210],0x1000003f4e00101203aa00100030001cb001d00001f030405b3010),
([w540,w0,w1,w2,w3,w4,w68,w210],0x10001be00302d00300010000007b000001af001be02d5d03010),
([w71,w0,w1,w2,w436,w4,w68,w210],0x10001be00300030001000000487b000001af001be0369203010),
([w71,w0,w1,w2,w3,w4,w437,w210],0x10001be00302d00304e001000000487b000001af01be01be02d28f03010),
([w71,w0,w1,w2,w3,w4,w438,w68],0x1001be003002ab030000010000487b000000019901be02ab03010),
([w71,w0,w2,w261,w3,w4,w68,w210],0x1000300300100000193002d000487b000001bf189004302d19b0103190),
([w71,w0,w1,w2,w267,w4,w68,w210],0x1034e9001003a000319000101000300483c0000019a3002c8306d303010),
([w71,w0,w1,w2,w3,w269,w68,w210],0x1034ea0010029e30003000101000300483e0000019c300101ac303010),
([w71,w0,w1,w2,w3,w4,w68,w271],0x101990030030003000101dc00000481dc00000199001af02ab03010),
([w71,w0,w1,w2,w267,w3,w4,w210],0x1001d01cc001cc00003a04a02c003c4a002c0004a07b000004a304a00180),
([w71,w0,w1,w2,w267,w4,w212,w210],0x1012001200000000103c30003001d00000000301a010),
([w71,w0,w1,w2,w267,w4,w210],0x10101d039010103a04e93c20103c3a03c3201d03c103c1d01d03c04e930103a2030120),
([w71,w0,w1,w2,w3,w269,w4,w210],0x10100001cc01cc00103001010001003e107b000001010101a010),
([w71,w0,w1,w2,w3,w269,w212,w210],0x101200003a2000000103e30003001d00000000301a010),
([w71,w0,w1,w2,w3,w269,w210],0x10101d039010103a04ea3e20103e29e03e3201d03e1029e01d03e04ea301029e32031a0120),
([w71,w0,w1,w2,w3,w4,w271,w212],0x10012003a200000001dc01000301dc000000000301a010),
([w0,w1,w2,w541,w3,w4,w68,w210],0x10199019900000199019901af02ab03ef00003ef03ef0000100000019900),
([w71,w0,w1,w2,w3,w4,w445,w210],0x10199019901af002ab0048f048f00048f0000007b000005b0002ab01a010),
([w0,w1,w2,w3,w542,w4,w68,w210],0x1005bf0692d202b380198019805a8019802dd0198001cc06907401cc028d006906b69019800048048c0198019800),
([w71,w0,w1,w2,w95,w3,w4,w210],0x100000000030301000000006c000006c06c0010),
([w71,w0,w1,w2,w73,w3,w81,w210],0x1001af06c006c0003a01cc03aa028d006c00001cb06c000001f06c0692d202d04b0),
([w71,w0,w1,w2,w3,w283,w4,w210],0x100010004a3200003f28e01000030007b0000004a04a0010),
([w0,w1,w2,w3,w543,w4,w68,w210],0x10199019901af0199019901af01dd02e901af02ee02ee01d0074002ee0006b2fa000199000199000),
([w71,w0,w1,w2,w3,w4,w287,w210],0x1030012003a203a03003f4e00100003007b0000003030301a010),
([w0,w1,w2,w3,w4,w544,w68,w210],0x1001990199005b01af0002ab0000740002dc006b2dc0000199001990000),
([w0,w1,w545,w2,w3,w4,w68,w210],0x10000000000038405001de004c000004c0000004c0),
([w0,w1,w147,w416,w3,w4,w68,w210],0x100050000003f4e004019001de04c04c00004c0000004c0190),
([w0,w1,w147,w2,w3,w417,w68,w210],0x10001f0000003f4e00504904c01de004c04c0004c0007b0004c01f80),
([w0,w1,w2,w436,w4,w68,w388,w210],0x101fb00005c00018000029f4000029f029f28b029f000000487b0000),
([w0,w1,w2,w3,w4,w437,w388,w210],0x101fb00005c0002cc002cc002ce4004e002ce02ce1fa02ce0000007b0000),
([w0,w1,w2,w3,w4,w546,w68,w210],0x1001fb01fb0001ab0005e05e0001ab03f4e001ab01ab01ab000007b01ab0000),
([w0,w1,w2,w3,w4,w438,w68,w388],0x1004f9005c0004f90004f9038f40000038f2af038f038f00000487b00000),
([w0,w2,w261,w3,w4,w68,w388,w210],0x103b1bf201000101001ba000105f3b03b000050191a001ba0000487b0000),
([w0,w1,w211,w2,w3,w4,w68,w418],0x10001df00000191a0018d07a2e85001df018d003b000003b520000003b0),
([w0,w1,w2,w267,w4,w68,w388,w210],0x103c6a2000010002e00005190190003c03c5a03c0003c000483c0000),
([w0,w1,w2,w3,w269,w68,w388,w210],0x103e6820000100029e000051901a0003e03e5803e0003e000483e0000),
([w0,w1,w2,w3,w4,w68,w218,w210],0x102b1c000010004a00002a01a0002a02a02a000002a02a0000),
([w0,w1,w2,w3,w4,w68,w418,w212],0x107e0001c6820002e2000000191a0002a02a02a0002a02a002a0000),
([w0,w1,w2,w3,w4,w68,w388,w271],0x104f900001fb0002e0000501a0001dc01dc19d01dc000000481dc0000),
([w0,w1,w2,w3,w4,w68,w229,w210],0x101fb00006f05b001980000500006f06f06f000006f07b0000),
([w0,w1,w2,w3,w4,w547,w68,w210],0x1002b5c031f0001ab0005e5c205e00003f4e001ab01ab01ab0001ab007b01ab0000),
([w0,w1,w548,w2,w3,w4,w68,w210],0x10504000003b9000029b050405d40029b00001c8029b00000029b0),
([w0,w1,w2,w549,w3,w4,w68,w210],0x100007c0007c03019f01a80000001e800000000001e838001e8),
([w0,w1,w550,w2,w3,w4,w68,w210],0x100002d000000029a001f302d03029a01d9000029a00000029a029a),
([w0,w1,w2,w3,w4,w68,w551,w210],0x10780780078018f0002e0001e80500001e800000001e83800000),
([w0,w1,w420,w18,w3,w4,w68,w210],0x100007c00048b000007019f01a807c070300001db1c80000048b70607),
([w0,w1,w2,w552,w3,w4,w68,w210],0x1000307a03004fa001df02d0070007a04fa000010007b0006300),
([w0,w1,w2,w3,w4,w68,w553,w210],0x107e00001e86820002e2000000001e807070007001e807b0000),
([w0,w1,w2,w3,w4,w421,w389,w210],0x10780780780780018f0002e0050070001c0018c1d90005002987b060000),
([w0,w1,w554,w2,w3,w4,w68,w210],0x107a07a000004da019040404da07a0402b8004da000001000000640),
([w166,w396,w1,w2,w3,w4,w68,w210],0x103c803c8003c80003b9005c804eb060000003c803c802d9048b70603b900006003b9),
([w427,w396,w1,w2,w3,w4,w68,w210],0x1038e038e04ec038e04fb003b801d80006018c0001d8002987b04d8038e038e029803b806004fb0003b8),
([w0,w1,w2,w555,w3,w4,w68,w210],0x107a07a007a0001e83807a01df02b801e800007a01e800006b1e8001e800001e800),
([w396,w0,w2,w261,w3,w4,w68,w210],0x101bf01bf02ba01bf00018900001890191a002ed0018900004980001bf501bf4019b1bf0101bf30),
([w396,w0,w1,w2,w267,w4,w68,w210],0x106a06a006a00019a01900019a01d8000499019a01d0000001c302c86a02e6a075010),
([w396,w0,w1,w2,w3,w269,w68,w210],0x1068068006800019c01a00019c01d8000499019c01d0000001c301d01ac68075010),
([w0,w1,w2,w3,w4,w68,w556,w210],0x102b1c000010002e00002a01a0002a02a02a000002a1c20482a0000),
([w166,w0,w1,w25,w3,w4,w68,w210],0x1000003a049a00049a0059000004eb03a01b059059059002d002d90590590),
([w166,w0,w1,w147,w3,w4,w68,w210],0x10001d00001d00049a04c000005c8010104c04c04c0003f1d004c04c0),
([w427,w0,w2,w18,w3,w4,w68,w210],0x10002002c00018c00002c201d802c001d8060601802c065006002c02c02c0),
([w0,w25,w18,w3,w4,w68,w389,w210],0x100000020050285203ad00182018c1d900001c80520500002c0590059006),
([w0,w147,w18,w3,w4,w68,w389,w210],0x10000050120001000101d9000501c80520050001d804c00006),
([w0,w2,w18,w3,w4,w389,w212,w210],0x107001880012000182000018801a5000750051db075075000602c00002a5),
([w0,w18,w3,w4,w68,w389,w212,w210],0x101c0018801c3000012001c3001c3892001ce300018801930318c0000602c02a3000),
([w0,w18,w3,w4,w389,w212,w210],0x1012010188010120101803892038903901018801911a0101801d802a2c02c202a102a1802c),
([w0,w2,w261,w18,w3,w4,w68,w210],0x100030000103010180106b000001a301018005f000001d02c03b),
([w0,w2,w261,w3,w4,w68,w389,w210],0x10100001010018e101001005f00005019500506b002c03b0000),
([w0,w2,w261,w3,w4,w68,w210],0x101bc301043201802d04f01205f01018e101bc401951a04018e4205f01d03b303b103b1802c03b4),
([w0,w2,w18,w73,w3,w4,w68,w389,w210],0x10000003cc00002dd0050300004f018c000001db039003ad05000000000),
([w0,w2,w18,w77,w3,w4,w389,w210],0x10000000003000100301d9001c801028520320002c0006001a9),
([w0,w2,w18,w3,w81,w4,w389,w210],0x10000000003cc0300120301d90001db1c80120320200020060004d),
([w0,w1,w238,w18,w3,w4,w68,w210],0x10001ec000000001b01c1b200001da0500001b0000049a061b01da),
([w0,w1,w18,w3,w4,w68,w240,w210],0x101c01c0001c1201c001ce1c201dd1ff039001ce019180001ce01c801c200000602c001ce001ce),
([w0,w1,w25,w136,w3,w4,w68,w210],0x102d002d003028d02d0003f00191800018e018e018c1d900018e2d20000018e02d0018e),
([w0,w1,w25,w18,w73,w4,w68,w210],0x1001a803ad00300028d01b03f003901b018002803ad02801b000001b059049a0028),
([w0,w1,w25,w18,w77,w4,w68,w210],0x10000003003003f001dd1ff0018200280285200300003005903a0028),
([w0,w1,w25,w18,w3,w81,w4,w68,w210],0x1000490000003ad03002d0000001ec03df00002001b00000000000),
([w0,w1,w18,w3,w4,w68,w252,w210],0x100000120495b001801c000101a0001c01c801c20000060100001c),
([w0,w1,w147,w18,w3,w4,w68,w255],0x100010000003f0001001b001cf0500001c8000001d02fe01cf),
([w0,w1,w147,w18,w3,w81,w68,w210],0x100000000303f0010495b01201ec002da02da52030000030001d002da),
([w0,w1,w2,w18,w436,w4,w68,w210],0x1000000019f0301ea01800701ea0180028b03000028b000001d029f028b),
([w0,w1,w2,w18,w3,w4,w437,w210],0x10000001b019f0302bb1ea01b00704e1ea01b001fa0300001fa000001d02ce01fa),
([w0,w1,w2,w18,w3,w4,w438,w68],0x10000001a80307c02bb1ea01a807001ea01a800302af00002af000001d038f02af),
([w0,w1,w2,w18,w267,w4,w68,w210],0x1000000019a6a0301018010301018005a05a5200005a0030001d01805a),
([w0,w1,w2,w18,w3,w269,w68,w210],0x1000000019c68031a0101801031a010180058058520000580030001d018058),
([w0,w1,w2,w18,w3,w4,w68,w271],0x100000007c031a019f01a807c019d019f01a80019d05000019d000001d01dc019d),
([w0,w1,w18,w267,w3,w4,w68,w210],0x100001801ce3039001ce03900019001802805a05a3892005a01c80002c003c1806005a),
([w0,w1,w18,w267,w4,w68,w212,w210],0x101200001200000005a0191a0005a05a01c2000002c0300005a),
([w0,w1,w18,w267,w4,w68,w210],0x101c30101c301801c30390103190101805a05a205a05a0049903c3203c103c1802c05a),
([w0,w1,w18,w3,w269,w4,w68,w210],0x100101c3001c000039039001a0101005801205801c80000103e10600058),
([w0,w1,w18,w3,w269,w68,w212,w210],0x101200000001820000580191a0005805801c2000002c03000058),
([w0,w1,w18,w3,w269,w68,w210],0x101c30101c301801c303901031a0101805805820580580049903e3203e103e1802c058),
([w0,w1,w18,w3,w4,w68,w271,w212],0x1000012000182000019d00191a00019d019d01c200001dc003000019d),
([w0,w1,w2,w557,w3,w4,w68,w210],0x1003e904b058e0001b3801c3000002bb001da01da002bb01da01b200000061001da),
([w0,w1,w2,w558,w3,w4,w68,w210],0x10000000383001f300000018e018e01d900018e32000000630018e),
([w0,w1,w2,w3,w4,w68,w559,w210],0x102b1c00001c120002e201dd1ff01b001ce00001ce01ce0000001d0001ce00),
([w0,w1,w2,w168,w73,w4,w68,w210],0x1001a804b01a803002f01b02dd1b01f180001b0705d0280028018c2802800001b05901b0028),
([w0,w1,w2,w168,w77,w4,w68,w210],0x100003003001dd1ff0018200003f705d0280280018c2800003005900028),
([w0,w1,w2,w168,w399,w4,w68,w210],0x101a801a8000301a802ea0058e02ea02ea0007002800058f280001a80005900028),
([w0,w1,w2,w560,w3,w4,w68,w210],0x100000003830002d0000028c028c01d900028c32000000630028c),
([w0,w1,w2,w3,w4,w68,w561,w210],0x102b380000120495b002e0000500001c01c000000100000),
([w0,w1,w2,w170,w3,w4,w68,w562],0x1001cf0101cf00001001b0002bb001cf01cf002bb001cf0000002fe1001cf),
([w0,w1,w2,w170,w3,w81,w68,w210],0x10030000010495b01204b00303f2bb002da02da02da018c2bb000003000002da),
([w0,w1,w2,w170,w3,w400,w68,w210],0x101cf00303e90001cf001cf03e903e9002bb0001cf002bb00003e90000001cf),
([w563,w1,w2,w18,w3,w4,w68,w210],0x10000001b019f0301ea01b00701ea01b0038a03000038a000001d07038a),
([w0,w1,w2,w18,w564,w4,w68,w210],0x1000000019f0301ea01800701ea0180028b03000028b000001d029f028b),
([w0,w1,w2,w18,w3,w4,w565,w210],0x10000001b019f0302bb1ea01b00701ea01b001fa0300001fa000001d02ce01fa),
([w0,w1,w2,w18,w3,w4,w566,w68],0x10000001a80307c02bb1ea01a807001ea01a800302af00002af000001d038f02af),
([w0,w2,w136,w261,w3,w4,w68,w210],0x1030030000105f00031bc2004302d000191a002d005f000002c03b30),
([w0,w1,w2,w136,w3,w4,w68,w567],0x101bc00300000032dc02d00191a002d01bc01bc018c1d90001bc320000001e83001bc),
([w0,w1,w2,w136,w3,w81,w4,w210],0x10030002d0030495b01f300030191a02d02c902c90018c1d9002c9320000003002c9),
([w0,w1,w2,w136,w3,w4,w401,w210],0x1001bc03e803e80001bc01bc0003e801ee1a002d01bc01bc01d93e80003003e80000001bc),
([w568,w1,w2,w18,w3,w4,w68,w210],0x1000000010301018001fc01018001fc0500001fc000001d0701fc),
([w0,w1,w2,w18,w569,w4,w68,w210],0x1000000010301018005a01018005a0500005a000001d03c05a),
([w0,w1,w2,w18,w3,w570,w68,w210],0x100000001031a01018005801018005805000058000001d03e058),
([w0,w1,w2,w18,w3,w4,w68,w571],0x100000007c031a019f01a80019d019f01a80019d05000019d000001d01dc019d),
([w568,w0,w1,w2,w3,w4,w68,w210],0x1000000000001fc000001b02a302a102a1802a501fc02b3802a01f105d1802a01fc0),
([w568,w1,w2,w3,w4,w68,w423,w210],0x10120000120002e2000000001fc000000000000),
([w568,w1,w2,w3,w4,w68,w210],0x101c30101c301802e01b0750507507501fc01fc01fc01fc01fc01b01c301b02e1807501fc),
([w0,w1,w2,w569,w3,w4,w68,w210],0x100001802e01b02b3801ce01b000007501ce05a0005a05a000003c18061800),
([w0,w1,w2,w569,w4,w68,w423,w210],0x1012000012000000000005a00000001d200000),
([w0,w1,w2,w569,w4,w68,w210],0x101c30101c301802e01b0750507507505a05a05a05a05a01b03c303c103c1803c505a),
([w0,w1,w2,w3,w570,w4,w68,w210],0x100101c302b3801f1c00001b01b0007501f700580058058000003e1061000),
([w0,w1,w2,w3,w570,w68,w423,w210],0x101200000002e2000000005800000001d200000),
([w0,w1,w2,w3,w570,w68,w210],0x101c30101c301802e01b0750507507505805805805805801b03e303e103e1803e5058),
([w0,w1,w2,w3,w4,w68,w571,w423],0x10000120002e2000000000019d000001d2000000),
([w0,w2,w18,w3,w383,w4,w68,w210],0x10000050000000018c012018c4cd0010101db10280000019e00079),
([w0,w1,w2,w3,w572,w4,w68,w210],0x100002b380302eb0000691f0003f003f070000000001d000),
([w0,w1,w2,w18,w73,w3,w81,w68,w210],0x10000002d9004902d90002d01b04b04b0001f903ad01ec0003cc01b00001db00000000),
([w0,w2,w18,w3,w446,w4,w68,w210],0x1000006b000000018c0012018c4cd0030101db1c80280000019e0001a9),
([w0,w1,w18,w3,w283,w4,w68,w210],0x100000701000071ce20019001ce03f4cd070732001ce000030060007),
([w0,w1,w2,w3,w573,w4,w68,w210],0x100002b3801ce0100002e2000003f070000000001d000),
([w0,w2,w18,w3,w448,w4,w68,w210],0x107c07c00280500280019f003d0007c058f4cd03d018019f01db1c8028007c00019e001d04ba),
([w0,w1,w2,w3,w574,w4,w68,w210],0x100007c03019f00002fa38000001a8070000007c0001d0007),
([w0,w2,w18,w3,w4,w451,w68,w210],0x10006b00000001b02ec018c1d9012018c2bb000301db1c80101b000019e00004d),
([w0,w1,w18,w3,w4,w287,w68,w210],0x10070700012000718201f903af0191a06b703f2bb007073201db1c80000030600007),
([w0,w1,w2,w3,w4,w575,w68,w210],0x1002b7031f00012000718201b00003f007000000001d20000),
([w0,w1,w119,w18,w3,w4,w68,w210],0x1000495b00002901ee01f0180101c01ea018002ef0500001c8000001d0602ef),
([w0,w1,w2,w576,w3,w4,w68,w210],0x1000495b000013801c301ea018001ee001802ef02ef018c0002ef0000001002ef),
([w0,w1,w2,w3,w4,w577,w68,w210],0x10307c032019f002dc3807c0071a8201a807c070019f01a80703000007c0071d200007),
([w0,w2,w18,w3,w4,w68,w455,w210],0x103d03d06b03d0007c00007c07c01d9303007c01db1c803019f01a8007c019e00001d029a),
([w0,w1,w18,w3,w4,w68,w456,w210],0x107c0307019f019f007c01a80007c07c01ee1a0700701db1c80300007c0600001d07),
([w0,w1,w2,w3,w4,w68,w578,w210],0x107c030338019f0719f2007c071a820007c0000070000007c071d2000007),
([w0,w1,w2,w579,w3,w4,w68,w210],0x10000003a02a90301ab0180003f0001ab00001ab01ab000002a9048190),
([w0,w1,w2,w3,w4,w68,w580,w210],0x101fb00006f05b002e0000500006f06f06f000006f07b0000),
([w186,w0,w1,w2,w73,w3,w68,w210],0x1002902d80000001cc00790079000007907904f029802f02d02d807903a0790),
([w0,w2,w59,w3,w4,w145,w68,w210],0x1002de040000001db4028420004182018c2bb00001db0000001cc05905900),
([w0,w1,w581,w2,w3,w4,w68,w210],0x10000000000038405201da0001da00001da01da420000040640),
([w0,w1,w25,w2,w73,w145,w68,w210],0x1002f03a0000040403f0403902fd01f0028000028028420001cc05904040),
([w0,w1,w25,w2,w394,w4,w68,w210],0x100000305d004003f28e0401802dd02fd002800002801db2800005904040),
([w0,w1,w582,w2,w3,w4,w68,w210],0x1000000000003840028c02d0028c0000028c42000000640),
([w0,w1,w2,w3,w4,w68,w583,w210],0x1068000018a1c205b002e01c00018a01a0001c01c01c0001c001010000),
([w0,w1,w425,w2,w3,w4,w68,w584],0x10000000003f000501cf042fa001cf00001cf01cf00000402fe40),
([w0,w2,w261,w3,w4,w145,w68,w210],0x1002ba043200400001804f010012018c49000191a0400400001d03b000),
([w0,w1,w211,w2,w3,w4,w426,w210],0x10002c90002d00191a0040401df05b0002c9000002c94200000040),
([w0,w1,w2,w267,w4,w145,w68,w210],0x1002c86a02c8300000018039001902c850005a05a005a005a00101d02c8000),
([w0,w1,w2,w3,w269,w145,w68,w210],0x10068018a300000018039001a018a5000580580049005800101d06000),
([w0,w1,w2,w3,w4,w585,w68,w210],0x10068018a0005800018039001a018a00058058058049005800101018a000),
([w0,w1,w2,w73,w3,w426,w68,w210],0x1002d002906e06e00690280002d03a03a006e06e06e06e00002d02d04b000),
([w0,w1,w2,w3,w586,w4,w68,w210],0x1000049b0302eb000049b0003f003f28e07000700000018000),
([w0,w1,w2,w587,w3,w4,w68,w210],0x1000001dd00399002990000030306e06e0006e00030006300),
([w0,w1,w2,w3,w4,w68,w588,w210],0x1049c00002bc069002bc02e9000501c0002bc02bc000000100000),
([w0,w1,w2,w3,w4,w589,w68,w210],0x10068018a00018a72000718203a070191a003f0070707000700301d0000),
([w0,w1,w2,w590,w3,w4,w68,w210],0x100000002b3802a01018001900002a00002a02a000002a72048190),
([w427,w0,w1,w2,w591,w4,w68,w210],0x100039028902db0289002c0028902db018c002db02c04fb02db02db028902c029802f2fa02db0694b003a02db0),
([w427,w0,w1,w2,w3,w4,w212,w210],0x102c00392002c20000002a018c0002c201d802c02a018050298002a002c01a02a0),
([w427,w0,w1,w2,w77,w3,w4,w210],0x1000002c00002c02c01a900002c04fb01a9028901a9018029800028901a9001a90),
([w427,w0,w1,w2,w3,w81,w4,w210],0x1000003902c001d801f9004d0000204ec04d804d04b058c0298005b3904d0390404d0),
([w427,w0,w1,w2,w3,w400,w4,w68,w210],0x1004900000000000000000200038e029800600003802cd01f02b2dc038c000),
([w0,w2,w59,w3,w4,w68,w389,w210],0x102de0000404b001db1dd02804b00182018c1d900001db1c8050006b002c059005900),
([w0,w1,w2,w3,w4,w389,w240,w210],0x101c02fb01ce001c1201c002e201dd1ff039001ce01940001ce01ce00001ce5200602c001ce00),
([w0,w1,w592,w2,w3,w4,w68,w210],0x100000000000384018e0400018e00001c8018e42000000640),
([w0,w1,w2,w3,w4,w68,w593,w210],0x102b1c00001c120002e201ff01b001ce00001ce00000003a20001ce00),
([w0,w1,w25,w428,w3,w4,w68,w210],0x100040050404018e0018e0019400018e018e000018e4201db1c8000018e0400),
([w0,w1,w25,w2,w73,w4,w68,w389,w210],0x1000001b03cc0010100040003f001b03902dd01fd000018c0003ad04b00000000),
([w0,w1,w25,w2,w77,w4,w389,w210],0x10000001005003f28e001ff0052e200280000285205002c00590500),
([w0,w1,w25,w2,w429,w4,w68,w210],0x1000005d01005003f28e001dd1ff0052e2002800002801db1dd0000590500),
([w0,w1,w25,w2,w3,w81,w4,w389,w210],0x10000000003cc010040003f000503df00000000204b00000000),
([w0,w2,w434,w3,w4,w68,w389,w210],0x1000004939a01002b901001012018c1d900004050006b001d804c0000),
([w0,w1,w2,w3,w4,w389,w252,w210],0x10006b1c00120495b002e02aa000701a0001c018c1d900001c5200601d80000),
([w0,w1,w594,w2,w3,w4,w68,w210],0x100000000000384028c005d40028c00001c8028c42000000640),
([w0,w1,w2,w3,w4,w68,w595,w210],0x102b3800001205b002e0000500001c00000001d00000),
([w0,w1,w147,w2,w3,w81,w389,w210],0x100000000403f4e00505b01205002da00002da5205001d8000500),
([w0,w1,w147,w2,w3,w430,w68,w210],0x10002da0000003f4e0050495b01205002da00002da039a4900000500),
([w0,w1,w2,w436,w4,w68,w389,w210],0x1018f00001fd01fd0069101000740700028b0028b0003002c029f0000),
([w0,w1,w2,w3,w4,w437,w389,w210],0x1018f00001fd01fd0028f10104b00740704e001fa001d900030039060000),
([w0,w1,w2,w3,w4,w596,w68,w210],0x10018f01fa001fd01fd00105d104b00707404e001fa01d901fa0001db002ce010000),
([w0,w1,w2,w3,w4,w438,w68,w389],0x10078001fd01fd001e901e9001e907407000002af02af782000303c9038f00000),
([w0,w1,w2,w267,w4,w68,w389,w210],0x1019a6a01000101002e02e00051905190005a005a0005a52002c010000),
([w0,w1,w2,w3,w269,w68,w389,w210],0x1019c6801000101002e02e0005050005800580005852002c010000),
([w0,w1,w2,w3,w4,w68,w389,w271],0x107807800018f018f002e02e0005019d00019d0019d0005002c01dc0000),
([w0,w1,w2,w267,w3,w4,w389,w210],0x100001802e03900280390001900750705a0005a01d90182002c003c180600),
([w0,w1,w2,w267,w4,w389,w212,w210],0x1012005a001200000000191a0005a05a000072002c02c0000),
([w0,w1,w2,w267,w4,w389,w210],0x101010101802e039075051907507505a005a05a05a201d802c203c103c1803c505a),
([w0,w1,w2,w3,w269,w4,w389,w210],0x100101001000039039001a075070058005801d90012003903e106000),
([w0,w1,w2,w3,w269,w389,w212,w210],0x10120058000002e200000191a00058058000072002c02c0000),
([w0,w1,w2,w3,w269,w389,w210],0x101010101802e039075051a0750750580058058058201d802c203e103e1803e5058),
([w0,w1,w2,w3,w4,w389,w271,w212],0x10019d00120002e2000000191a00019d019d00007201dc002c0000),
([w0,w428,w2,w261,w3,w4,w68,w210],0x100040000100000191a00405f041bc205f04018e40000000003b4),
([w0,w1,w428,w2,w3,w4,w68,w597],0x1000400000191a004001bc04042fa001bc00001db1c801bc420000001e840),
([w0,w1,w428,w2,w3,w81,w4,w210],0x1000004f00040191a040405b0120002c900001db1c802c94200000040),
([w568,w1,w2,w3,w4,w68,w389,w210],0x1010000101002e02e000501fc0001fc001fc0005002c01c0000),
([w0,w1,w2,w569,w4,w68,w389,w210],0x1010000101002e02e00051905a0005a005a0005002c03c0000),
([w0,w1,w2,w3,w570,w68,w389,w210],0x1010000101002e02e00050580005800580005002c03e0000),
([w0,w1,w2,w3,w4,w68,w389,w571],0x1078000018f018f002e02e0005019d00019d0019d0005002c01dc0000),
([w0,w2,w444,w3,w4,w68,w389,w210],0x107807800780018f00501e9003d078018c1d90003d039a050006b001d8029b0000),
([w0,w1,w2,w3,w4,w389,w445,w210],0x1078078078078018f0002e01c0050701a0001c018c1d90000500601d80000),
([w0,w1,w2,w3,w4,w68,w598,w210],0x10780780078018f0002e00050500001c00000001d200000),
([w0,w1,w2,w95,w3,w4,w389,w210],0x10000000000000010706e00001d903002c0006100),
([w0,w1,w2,w599,w3,w4,w68,w210],0x1000001dd002b3806e000000107406e004901dd06e0000006100),
([w0,w1,w2,w3,w4,w68,w600,w210],0x102b3800002bc069002bc02e9000501c0002bc000005002c00000),
([w0,w1,w2,w73,w3,w81,w389,w210],0x1000018f06e06e006906e0004f01f903cc0506e0006e003cc0039004b000),
([w0,w1,w2,w73,w3,w430,w68,w210],0x1002f01f018f06e06e004906e00001b01b0506e006e06e04900001b01b000),
([w0,w1,w2,w3,w283,w4,w389,w210],0x100000280100002e200190003f28e070001d90072002c006000),
([w0,w1,w2,w3,w601,w4,w68,w210],0x100002b3801ce0100002e2000003f28e07000700000018000),
([w0,w1,w2,w3,w4,w68,w602,w210],0x10780780078018f018f002e02e9018f050501c0001c000005001cc200000),
([w0,w1,w2,w3,w4,w287,w389,w210],0x100701200012000718201f9070191a003f4e007001d900072001f9060000),
([w0,w1,w2,w3,w4,w603,w68,w210],0x1002b7031f00012000718201b00003f4e0070070000001d0000),
([w0,w2,w3,w4,w452,w68,w389,w210],0x103d03d003d078018c103d039a018f0078001e9001e907800103000780202cd0000),
([w0,w1,w2,w3,w4,w68,w604,w210],0x1078000018f05b002e0000500001c00000001d00000),
([w0,w25,w2,w59,w3,w4,w68,w397],0x100002de01801b02de0000018002802802de01801b00000005903a01805918),
([w0,w2,w59,w3,w4,w68,w397],0x102de02de04b02de028028202de01801b02802de01801b02802802de02c01b02802c2018),
([w0,w1,w238,w2,w3,w4,w68,w397],0x1003ab01ec03ab000004e003ab011b2000000001da01b2000001ec061b01da),
([w0,w1,w239,w2,w3,w4,w68,w397],0x1000000000003da001000000001200000061018e),
([w0,w1,w2,w3,w4,w68,w240,w397],0x102fb1c202fb0001c1201c001ce1c201dd1ff039001ce0191800001ce01ce0001ce002c02c001ce001ce),
([w0,w1,w25,w211,w3,w4,w68,w397],0x103ac004f03ac0104f03ac00018e00191800018e00000182018000018e0180018e),
([w0,w1,w25,w2,w73,w4,w68,w397],0x1003db04fc03db010004f01b03f28e03db03902dd1b02918000028002801b20001b05904f01b028),
([w0,w1,w25,w2,w77,w4,w68,w397],0x1000049d001001003f28e001dd1ff00182000280002801800100590180028),
([w0,w1,w25,w2,w3,w81,w4,w68,w397],0x1000490000004fc01004f0003f0001ec03df0000001b0004b00000000),
([w0,w1,w251,w2,w3,w4,w68,w397],0x1000000000003ba000288100000001200000061028c),
([w0,w1,w2,w3,w4,w68,w252,w397],0x103dc0000120495b001801c00072901a00001c01c0001c0010100001c),
([w0,w1,w147,w2,w3,w81,w68,w397],0x1003dd000000103f4e003dd0495b01201ec0002da01002da00010001ec002da),
([w435,w0,w1,w2,w3,w4,w68,w397],0x10000003c90003f0000000598001cb0048038a0385980101ab02881801ab038a0),
([w0,w1,w2,w73,w3,w148,w68,w397],0x1005c929204b205c902eb029000000001b04e0002eb02eb000003c901b0002eb),
([w0,w1,w2,w436,w3,w4,w68,w397],0x100003f902eb10290383f901c102eb000001802eb000028b028b0000029f1806180028b),
([w0,w1,w2,w436,w4,w68,w397],0x103f903f902903f901802903f9010290180028b028b028b028b03f901029029f18018028b),
([w0,w1,w2,w3,w4,w437,w68,w397],0x1039b03839b000290290013fd0288104b0010104e0001fa0120000010100001fa),
([w0,w1,w2,w3,w4,w437,w397],0x1039b039b029039b03fd10292039b010294e01b001fa201fa01fa01fa039b0102902ce1b02ce4f01fa),
([w0,w1,w2,w3,w4,w605,w68],0x10102902f8014ce01b02920102f80294e01b02af02af02af02af02af0101b029038f1b038f4f02af),
([w0,w211,w2,w261,w3,w4,w68,w397],0x10189001000018900000191a001800189001018e100000002c001),
([w0,w2,w261,w3,w4,w68,w397],0x1018901890120189018e104f018905f01018e1018901911a01018205f01890103b103b1802c2018),
([w0,w1,w211,w2,w3,w81,w4,w397],0x1003bb0004f00010191a04f03bb0495b029100000100012000000102c9),
([w266,w0,w1,w2,w3,w4,w68,w397],0x100000000000000004bb0480004801fc04bb02a04ef102881802a01fc0),
([w0,w1,w2,w267,w3,w4,w68,w397],0x1000019a01ce1039019a01ce03900019001801ce005a005a05a05a002c003c180618005a),
([w0,w1,w2,w267,w4,w68,w212,w397],0x1019a7200001200000000191a00005a05a0005a002c0100005a),
([w0,w1,w2,w267,w4,w68,w397],0x1019a019a01019a01c1039019a011901018005a05a05a05a019a01203c103c1801805a),
([w0,w1,w2,w3,w269,w4,w68,w397],0x10019c01019c01c29000039039001a01072900058058058005800103e106100058),
([w0,w1,w2,w3,w269,w68,w212,w397],0x1019c72000000018200000191a00005805800058002c01000058),
([w0,w1,w2,w3,w269,w68,w397],0x1019c019c01019c01c1039019c011a010180058058058058019c01203e103e18018058),
([w0,w1,w2,w3,w4,w68,w606,w212],0x1000012000182000000191a00019d019d019d00019d02c001000019d),
([w0,w1,w2,w3,w4,w68,w606],0x101aa010101801c104b01aa011a01018019d019d019d019d019d01dc4b01201dc101dc18018019d),
([w0,w1,w2,w3,w279,w4,w68,w397],0x100004db0102eb00007290003f003f28e00007000000180007),
([w0,w1,w2,w95,w3,w4,w68,w397],0x1000001dd0049e0000000101006e00012000100061006e),
([w0,w1,w2,w3,w4,w68,w281,w397],0x104bc04bc0002bc0491002bc02e9000101c00002bc0000001000002bc),
([w0,w1,w2,w73,w3,w81,w68,w397],0x10049f0049f06e06e00494b06e0004f01f904fc01ec006e04b206e000028d01b04b0006e),
([w0,w1,w2,w3,w283,w4,w68,w397],0x100004bd01ce01000071ce200190003f28e00700700700100180007),
([w0,w2,w3,w81,w4,w451,w68,w397],0x1002ec07f00495b002ec00000004b06e1001001010001039004d100),
([w0,w2,w3,w4,w451,w68,w397],0x102ec02ec07f02ec07f18f07f02ec06e106e101b202ec01010101b02ec01019e204d104d1b019e),
([w0,w1,w2,w3,w4,w287,w68,w397],0x1003af72072900012000718201f903af0191a003f4e00070700070010619e00007),
([w117,w0,w1,w2,w3,w4,w68,w397],0x10005b000000000000059904801cb0006f03859906f06f028810106f0),
([w0,w1,w119,w2,w3,w4,w68,w397],0x1000495b00004be01ee04ef0180384be010290180000002ef02ef00000180102ef),
([w0,w1,w2,w120,w3,w4,w68,w397],0x10004905ca02bc02dd0385ca02bc02bc000001801800002bc02bc0000018061002bc),
([w607,w0,w1,w2,w3,w4,w68,w210],0x100000019e00000595aa20001db0003a0059005902b3801c301f10590590590),
([w0,w1,w2,w608,w3,w4,w68,w210],0x1003e901000013801c3001da0002bb001da01da0018c2bb001200000061001da),
([w0,w1,w2,w609,w3,w4,w68,w210],0x10000000383001f3018e0000018e018e018c1d900018e32000000630018e),
([w0,w1,w2,w59,w73,w4,w68,w210],0x1001a804b00002f01b02dd1b0690001b005d028588204b0284201b001db0001b059019e0028),
([w0,w25,w2,w319,w3,w4,w68,w210],0x100000504018000004002b90180439805040018000002b900403ca4),
([w0,w1,w25,w2,w3,w4,w320,w210],0x1000500504004002aa043cb05040001800001801800002aa04043ea0),
([w1,w238,w2,w610,w3,w4,w68,w210],0x1000500000000004e001de041e82052000001b000001b01b2),
([w0,w1,w2,w319,w3,w4,w68,w210],0x1000000013801c301da02b9000001da01da398201da501da402b90010000019e003ca1da),
([w0,w238,w2,w319,w3,w4,w68,w210],0x1000500001b0000004e001b04398205200000000004043ca2),
([w0,w2,w319,w3,w4,w68,w210],0x103984bf03984bf0102b902b902b903984bf2010102b903984050402b90103984bf0103ca102b901f903ca4),
([w0,w1,w611,w2,w3,w4,w68,w210],0x1000000000003840000010000012000000640),
([w0,w1,w238,w2,w3,w4,w320,w210],0x100050000004e0043cb2000001b00001b0412000004043ea20),
([w0,w1,w2,w3,w4,w68,w320,w210],0x102b3803cb4c8000120149002aa02aa0005050001c01c01c0001c001010000),
([w0,w1,w2,w3,w4,w320,w210],0x103cb4c803cb4c801202aa02aa02aa03cb4050402aa03cb1c201c01c402aa01203cb4c80103ea102aa03ea403ea1c),
([w0,w1,w238,w2,w3,w4,w68,w612],0x100050000004e0005200003ab00001b0412000004041e820),
([w0,w1,w238,w2,w3,w81,w68,w210],0x100000000404e005049505120001ec050001ec05003aa0005050),
([w0,w1,w25,w2,w73,w188,w68,w210],0x1002f403a00000401ad03f02fd03a002fd001b004001b01b0001b00402dd40),
([w0,w1,w25,w2,w436,w4,w68,w210],0x100000305d004001ad02fd01804000180000180180000590405e40),
([w0,w25,w2,w322,w3,w4,w68,w210],0x1000005040180000019b0019b018043ae051ff0400180000019b00401ba4),
([w0,w1,w2,w322,w3,w4,w68,w210],0x10000000138018e01019b0000018e018e3ae2018e5018e4019b0018e30000019e001ba18e),
([w0,w239,w2,w322,w3,w4,w68,w210],0x10000000100000000043ae200400000000001ba4),
([w0,w2,w322,w3,w4,w68,w210],0x103ae303ae2ed043019b019b019b03ae2ed205301019b03ae40504019b04303ae2ed01ba301ba1019b019e01ba4),
([w0,w1,w239,w2,w3,w4,w68,w613],0x1000000000000040003da00000120000001e840),
([w0,w1,w25,w211,w3,w4,w240,w210],0x10500452005040400028e0191ee004004dc018000018201800004dc040190),
([w0,w1,w25,w2,w73,w4,w68,w240,w210],0x102f000020001f900005d04003f0001ff03a0180000000000000000),
([w0,w1,w25,w2,w267,w4,w68,w210],0x1000005d01f9005006d053fa05051000180500018018003a00590504a50),
([w0,w1,w25,w2,w3,w323,w4,w68,w210],0x10005b0040000201f90040003f00051043a00000000000000000),
([w0,w1,w25,w2,w3,w323,w68,w210],0x10005005020052001ac053fb05053a000180500018018003a001ac05029e50),
([w614,w0,w1,w2,w3,w4,w68,w210],0x1000001ff01d000002c00000048004a001c02b3804a01f104a04a0180),
([w0,w1,w211,w2,w3,w4,w240,w210],0x10500452005040191ee04dc0404dc02fb400401ff0018000018018200004dc019040),
([w0,w1,w2,w73,w4,w68,w240,w210],0x102f3905fa006a039039003901dd1cc0006d019403a003901b0390390039001d01cc03a04a00),
([w0,w1,w2,w267,w4,w68,w240,w210],0x101c6a203fa0001c1201c0006d039006d01950001c01c01c0001c001d03a004a00),
([w0,w1,w2,w267,w4,w68,w210],0x103fa303fa6a01c303fa6a06d03903fa5051907506d03fa7201c201072e07203fa6a04a3204a104a1804a504a7),
([w0,w1,w2,w3,w4,w240,w82,w210],0x102fb01c01c20005b1c001ff1c01c04001ee401c0001c01c00001c003a0002e00),
([w0,w1,w2,w3,w323,w4,w68,w210],0x1003fb1b9015b02b3801200001ac01ac00401074001010101001001029e1061000),
([w0,w1,w2,w3,w323,w68,w240,w210],0x101c1b9203fb00001c002e201dd1ff039001ac01950001c01c01c0001c003a03a001ac00),
([w0,w1,w2,w3,w323,w68,w210],0x103fb1b903fb1b901201ac01ac01ac03fb50520101ac03fb1c201c20101ac01203fb1b9012029e101ac029e5029e1c),
([w0,w1,w2,w3,w4,w68,w615,w240],0x10001c0392001c02e2001dd1ff03906a001950001c01c01c0001c01d003a002e00),
([w0,w1,w25,w2,w73,w148,w68,w210],0x1002f403a200002fd04003f0403a001ad001b004001b01b0003a004040),
([w0,w1,w25,w2,w3,w4,w437,w210],0x1000003028f4202fd0403f4e028f02fd03a044e0001b00001b01b000028f0402ce40),
([w0,w25,w2,w261,w3,w4,w68,w210],0x1000400504018000042fc051a04019b01801bf1890520400180000019b001ba403b4),
([w0,w1,w25,w261,w3,w4,w68,w210],0x10004f00104f018018e003f00191800028018e2fc2018e5018e4019b0018000019b02c001ba18e),
([w0,w25,w211,w261,w3,w4,w68,w210],0x1000400504018000042fc2004019b000194000019b000019b001ba40),
([w0,w25,w261,w3,w4,w68,w210],0x102fc2d02fc2ed042d2019b019b2019b202fc2ed2052d0418019b02fc40195204001802fc2ed01ba2d01ba3a019b02c01ba4),
([w0,w1,w25,w211,w3,w4,w68,w264],0x10004005040004039c0019400039c03ac00001820000039c0400),
([w0,w1,w25,w211,w73,w4,w68,w210],0x1002b8042d200300400403f28e00194040401b804f004004f200003a018d0400),
([w0,w1,w25,w211,w77,w4,w68,w210],0x1030030003050001b8001950019501b801050001200030018d0500),
([w0,w1,w25,w211,w3,w81,w4,w210],0x10000042d2030404904028e004019400404f00004f2000002d0400),
([w0,w1,w25,w2,w3,w269,w68,w210],0x100000501f9001a5001ac019c505051000180500018018003a001ac0503e50),
([w0,w1,w25,w2,w95,w4,w68,w210],0x1000000003003f28e001dd0018200101000300030059301800),
([w0,w1,w25,w2,w73,w81,w4,w68,w210],0x10005b00000001bd0040003f0002dd0201f0000000000000000),
([w0,w1,w25,w2,w73,w81,w68,w210],0x1002f0001cc05d0042d203a03f038b03904ab201f004fc03cc01b003ad04b001cc01b004ab04b0),
([w0,w1,w2,w77,w267,w4,w68,w210],0x1000006d0032e0032e00019005d030102e00072e030030004a300),
([w0,w1,w2,w3,w81,w4,w324,w68,w210],0x10038b00049010000000304ab01dd00190000000000000000000),
([w0,w1,w2,w3,w4,w324,w68,w210],0x1003a2b01f1c005b013a2001dd03a202bf20019402bf04e003df03df06b1b0003df003a061b002bf00),
([w0,w1,w616,w2,w3,w4,w68,w210],0x10004900000000384052040001800001804120000040640),
([w0,w1,w25,w119,w3,w4,w68,w210],0x1000495b005040404003bc0401ee401f003bc01800001801800003bc04040),
([w0,w1,w25,w2,w120,w4,w68,w210],0x100049005d05d004003f28e0401ff1c02dd02fd001800001801800005904040),
([w215,w0,w1,w2,w3,w4,w68,w255],0x1000000000005cb0000000000005003fc40010),
([w0,w1,w2,w433,w3,w4,w68,w255],0x10001d00001e80102fe103fc5ac0004e002fe2902fe00002fe02fe01cb001cb02fe001cb48b0),
([w0,w1,w2,w434,w3,w4,w68,w255],0x100000001cf0101cf018000001cf01cf05039a05fb0039a000001d001cf),
([w617,w0,w1,w2,w3,w4,w68,w210],0x1000000000004c0039a0000000029801d3801c304c05d104c04c0),
([w0,w1,w2,w618,w3,w4,w68,w210],0x1000058e000183801c301da0000001da01da0002b902b900000061001da),
([w0,w1,w2,w619,w3,w4,w68,w210],0x100000003830028c02d0000028c028c018c1d900028c32000000630028c),
([w0,w1,w2,w434,w3,w4,w68,w620],0x1001cf001cf0000101cf018000001cf001039a05fc0039a0000019e001cf),
([w1,w147,w2,w610,w3,w4,w68,w210],0x1000500000000003f4e004c041e8205001de04c004c000004c04c),
([w0,w147,w2,w319,w3,w4,w68,w210],0x10005000010000003f4e001045ad205002b902b90000000403ca4),
([w0,w1,w147,w2,w3,w4,w320,w210],0x100050000003f4e0045ae202aa002aa001000010100000403ea40),
([w0,w1,w238,w2,w3,w4,w68,w255],0x100050000003f4e0005200005cc00001b0412000004042fe20),
([w0,w147,w2,w330,w3,w4,w68,w210],0x10005000010000003f4e0010439f2055b0042d010000000401d),
([w0,w1,w251,w2,w3,w4,w68,w255],0x1000000000000003fc4003ba00000120000002fe40),
([w0,w1,w2,w330,w3,w4,w68,w210],0x10000000138028c028c05d10000028c028c39f2028c5028c4028c2d0028c30000019e0028c1),
([w0,w251,w2,w330,w3,w4,w68,w210],0x100000001000000000439f20002d0000000001d),
([w0,w2,w330,w3,w4,w68,w210],0x1039f302ba043039f2ba02d01b039f2ba20530102d1039f40504043043039f2ba05304102d18019e043),
([w0,w1,w251,w2,w3,w4,w68,w621],0x1000000000000002d003ba00000120000001e840),
([w0,w1,w2,w3,w4,w68,w252,w255],0x103dc05b000120495b001805000501a03f003dc02fe50500010010100050),
([w0,w1,w147,w2,w3,w269,w68,w210],0x10001f000001a03f4e0053cd2050052e00105000101001000501d0),
([w331,w0,w1,w2,w3,w4,w68,w210],0x10005b00000000100000048000002b38061c0105d1074010),
([w0,w1,w2,w622,w3,w4,w68,w210],0x10004902a802aa02dd02b3802aa03900000507401802e002aa06b2e018001cc001806100),
([w0,w1,w2,w3,w269,w4,w68,w210],0x10068018a3068018a000039039001a018a5018a00101018a701001001018a1061000),
([w0,w1,w2,w3,w269,w68,w252,w210],0x103cd6800000495b002e01c000501a0001c01c01c0001c001010000),
([w0,w1,w2,w3,w269,w68,w210],0x103cd303cd6801c303cd6802e03903cd5051a07507503cd7201c201072e07203cd6801c3201d02e18075071),
([w0,w1,w147,w2,w3,w81,w68,w255],0x100000000403f4e000495b01205003dd0500010001000501d0),
([w0,w147,w2,w261,w3,w4,w68,w210],0x1000452000010000401ee1a04e4040101894051a0019b4010000000403b4),
([w0,w1,w251,w2,w3,w4,w68,w210],0x1000000000003840002d0010000012000000640),
([w0,w1,w147,w211,w2,w3,w81,w210],0x10000404e3040404e1f000401a30400495b0100030120000040400),
([w0,w1,w147,w2,w267,w4,w68,w210],0x10005000001ee03f4e0019a505006d500105000101001000503c50),
([w0,w1,w2,w3,w623,w4,w68,w210],0x10004902b3802aa01001ff002aa00001f7028e0102e006b2e001001001000),
([w0,w1,w2,w3,w81,w269,w68,w210],0x1000495b035fd0000039032e00301f0300101001003003001d000),
([w0,w1,w624,w2,w3,w4,w68,w210],0x10000001b0003f001ed05c301ab01801ab038a0000000000038a038a),
([w0,w1,w2,w3,w4,w68,w625,w210],0x101fb00005c0002e0000500001c01c01c000005c07b0000),
([w435,w0,w1,w2,w73,w3,w68,w210],0x1002905e0000003a003c9005e000005e05e04805fe02f02d05d1d05e05e01b0),
([w0,w2,w261,w3,w4,w148,w68,w210],0x1002ba20320040000418204f01005f40000191a004e40400001d0000),
([w0,w1,w211,w2,w436,w4,w68,w210],0x1000400000191a040403f9400401ad4001000001200000029f40),
([w0,w1,w211,w2,w3,w4,w437,w210],0x100040002d00191a04e04039b400402d00100000120000002ce40),
([w0,w1,w211,w2,w3,w4,w438,w68],0x100400002b80191a00404007a2f840402b8000100001200000038f40),
([w0,w1,w2,w436,w4,w68,w212,w210],0x1068000018a7200018200000191a000707070007001d030000),
([w0,w1,w2,w267,w4,w148,w68,w210],0x1002a820320000002c818203a07019003f4e0070707000700301d0000),
([w0,w1,w2,w3,w269,w148,w68,w210],0x10068203200000018a18203a070191a0018a0070707000700301d0000),
([w0,w1,w2,w3,w4,w437,w212,w210],0x1068000018a720003a2003a01ee00191a03f4e00707070007001d030000),
([w0,w1,w2,w3,w4,w287,w68,w210],0x10068018a00018a72000718203a070191a003f4e0070707000700301d0000),
([w0,w1,w2,w3,w4,w438,w68,w212],0x1007e0018a7200076a20006a00191a07e00070707000701d0300000),
([w0,w1,w2,w73,w3,w437,w68,w210],0x102902d0029028f028f00692d0690003a03a03a04e04b04b04b028f00002cc2d02d04b000),
([w0,w1,w2,w73,w3,w437,w210],0x1029029028f0290692d002903a028f201b4e029204b028f03fd6901b02902cc2d028f202cc1b02cc4f02cc3fd),
([w0,w1,w2,w3,w626,w4,w68,w210],0x100004dd01c302eb00069028b00002eb0028b000028b0000019e029f00),
([w0,w1,w2,w627,w3,w4,w68,w210],0x10000028f0039900299000003030101000100030006300),
([w0,w1,w2,w3,w4,w68,w628,w210],0x1049c0000695d00049c01dd1ff0690055d00001c01c0000001d0006900),
([w0,w1,w2,w436,w77,w4,w68,w210],0x1000039900299001dd1ff002990000305d0101001000030029f3000),
([w508,w0,w1,w2,w436,w4,w68,w210],0x10000001cd0000018000000004829f00048d01801cd00740180),
([w0,w1,w2,w436,w629,w4,w68,w210],0x1000029f29029f3205c1ad00690000001ad29f01e029f00029f28b029f0000004829f00),
([w0,w1,w2,w436,w626,w4,w68,w210],0x100004dd036906900069000001ad70028b000028b0000019e029f00),
([w0,w1,w2,w436,w279,w4,w68,w210],0x1000049b0301ad00000003f001ad07000700000018000),
([w0,w1,w2,w627,w436,w4,w68,w210],0x1000001dd1ff00399002990000030301010001000300029f300),
([w0,w1,w2,w436,w4,w68,w628,w210],0x1049c0000691ad00001dd1ff069001ad69000018028b690000001d0006900),
([w0,w1,w2,w77,w3,w4,w437,w210],0x10000028f028f0399028f029900004e03030101000100030002ce300),
([w0,w1,w2,w3,w4,w630,w68,w210],0x10018f01fa001fd01fd00105d104b0070740001fa18f201fa0018c003002ce0390000),
([w540,w0,w1,w2,w3,w4,w437,w210],0x10001be00302d00304e001000000487b000001af001be02d28f03010),
([w0,w1,w2,w3,w4,w437,w631,w210],0x101fb00005c0002cc002cc002ce4004e002ce02ce1fa02ce000000487b0000),
([w0,w1,w2,w3,w4,w437,w630,w210],0x1018f00001fd01fd0028f10104b00740704e001fa18f2001fa018c003003902ce0000),
([w0,w1,w2,w3,w4,w437,w287,w210],0x1068000018a720003a2003a0700191a03f4e00707070007001d030000),
([w0,w1,w2,w627,w3,w4,w437,w210],0x10000028f028f03990029900004e03030101000100030002ce300),
([w0,w1,w2,w3,w4,w632,w68],0x10102902902f02f02f010102902f02af2002af02af02af01019e02902f038f4f02af),
([w0,w294,w211,w2,w3,w4,w68,w210],0x1000400000191a004045af200402d0010000015f0000003b40),
([w0,w1,w211,w2,w3,w482,w68,w210],0x1000400000191a004041df200402d00100000120000005c40),
([w217,w0,w2,w261,w3,w4,w68,w210],0x100040000100000191a004000000001894004202d19b000),
([w217,w0,w1,w2,w3,w4,w68,w264],0x1000400000191a00405cd00000000000004202d39c00120),
([w0,w2,w439,w261,w3,w4,w68,w210],0x100010000100001bf18903b30101ba05f3b00191a001ba003b400480002980048),
([w0,w1,w2,w439,w3,w4,w68,w264],0x100000001e804cb301039c4cb000001e8401e800001e83d00480480000480),
([w0,w1,w2,w261,w3,w4,w68,w264],0x10001000018901bc01039c100191a001801bc018901bc501bc401bc2d001bc3000002c001bc1),
([w340,w0,w1,w2,w3,w4,w68,w210],0x100039000001a002c03b3fe203b03b03b02c04980000029c2980382c03b01f2c02c5d03b02c20),
([w0,w1,w2,w342,w3,w4,w68,w210],0x10000000138018e0100000018e018e00019b019b000000610018e),
([w0,w1,w2,w344,w3,w4,w68,w210],0x1000000013804fd005d1000004fd04fd0018c49001200000061004fd),
([w0,w1,w2,w261,w3,w4,w68,w338],0x10189001000001bc0103ff100191a001801bc0010101bc3ff001018900002c001bc1),
([w0,w1,w2,w261,w3,w81,w4,w210],0x1000004f00105b0100010191a04f02c902c938d202c940102c92d002c930000039002c91),
([w0,w239,w2,w261,w3,w4,w68,w210],0x100040000100000191a0019b00189400400000000003b4),
([w0,w251,w2,w261,w3,w4,w68,w210],0x100040000100000191a0040018940002d0000000003b4),
([w0,w2,w261,w3,w4,w440,w68,w210],0x1002ba04320049400001804f01005f4049000191a0404e040000104000),
([w0,w441,w2,w261,w3,w4,w68,w210],0x10004000018900000191a0040000402d0000000001bf3b),
([w0,w211,w2,w261,w3,w4,w68,w264],0x10004000018900000191a0040000402d0000000001),
([w0,w2,w261,w3,w4,w68,w264],0x1018901890432018902d04f01890530102d1018901951a040432043018905304102d1802c043),
([w0,w211,w2,w261,w3,w4,w68,w338],0x10189001000000000191a00180000103ff100018900002c001),
([w0,w211,w2,w261,w3,w81,w4,w210],0x1000002d0010000040191a0400438d2044903202d0000000001),
([w340,w0,w2,w261,w3,w4,w68,w210],0x10003900003fe2c202c02c02c00191a002c02c0498000029c298001892c02c5f012c202c19b002c5f0),
([w0,w2,w261,w633,w3,w4,w68,w210],0x1000100001bf18903b30101ba01000000191a001ba03b4000000029c2980),
([w0,w211,w2,w261,w3,w4,w68,w210],0x10004000018900000191a0019b00189004019b0000000003b4),
([w0,w2,w261,w3,w4,w68,w212,w210],0x1051bf201a30001201a30018201a500105f501a5000191ee00191a0191ee01950193001d01a3000019),
([w0,w398,w2,w261,w3,w4,w68,w210],0x101bf01bf04000018900001890191a040400051a0402ed01000000001bf3b),
([w0,w2,w342,w261,w3,w4,w68,w210],0x100010000100019b0118905f3010000191a0019b005f4000002c03b10),
([w0,w2,w344,w261,w3,w4,w68,w210],0x10001000010018c4900118905f30019b1000191a0018005f4000002c03b10),
([w0,w2,w261,w3,w4,w634,w68,w210],0x1002ba043200400001804f0100018c49000191a0400400001d04000),
([w0,w2,w635,w261,w3,w4,w68,w210],0x10002ba0000189000005f1bf02ba02ed000191a002ed005f1bf0000001bf3b0),
([w0,w2,w261,w3,w4,w68,w338],0x101890189012018903ff104f0010103ff1018901911a01018201018901014f03ff1802c2018),
([w0,w2,w261,w73,w3,w4,w68,w210],0x1002ed02d4f202ba019b019b01bf1890530004f004f019b0100191a04f019b4204300003a01d03b100),
([w0,w2,w261,w77,w3,w4,w68,w210],0x1030030019b001bf189004300101000100191a0019b52031900030003b300),
([w0,w2,w261,w399,w3,w4,w68,w210],0x101bf01bf02ba019b002ba001bf502ba0018900001801890191a0019b01bf3001bf00001bf3b00),
([w0,w2,w261,w3,w81,w4,w68,w210],0x1038d30049401bf18900002d02d02d010100100031905031902d0001003b3000),
([w0,w2,w261,w3,w81,w4,w210],0x102ba038d30038d2ba04f202d038d2ba2010102d1038d404201931a0432043038d2ba04101d02d1d039043),
([w0,w2,w261,w3,w4,w68,w82,w210],0x102ba000004940018000105f40000040191a004000100000),
([w0,w2,w261,w3,w400,w4,w68,w210],0x10189018902ba001bf5001bf002ed02ed01890001001bf0191a001bf302ed001bf0001bf3b000),
([w0,w2,w261,w3,w4,w401,w68,w210],0x101890001890302ba01bf0302d0018903010001bf0193031ee002d001bf0101bf3b0000),
([w0,w211,w2,w322,w3,w4,w68,w210],0x100040000100000191a0019b0045b82004019b019b000000001ba4),
([w0,w1,w239,w2,w3,w4,w68,w264],0x1000000000000040005ce00000120000004cb40),
([w0,w211,w2,w330,w3,w4,w68,w210],0x100040000100000191a0040045b9200402d015f000000001),
([w0,w1,w251,w2,w3,w4,w68,w264],0x1000000000000002d005cf00000120000004cb40),
([w0,w1,w2,w3,w4,w440,w68,w264],0x1002dc04320490495b00001804f00190404e0402dc003d4000000104000),
([w0,w211,w2,w636,w3,w4,w68,w210],0x10004000018900000191a0040018900402d0189000000001),
([w0,w1,w211,w2,w3,w81,w4,w264],0x1000002d00040191a0400495b03202d003bb000001200000040),
([w0,w1,w211,w2,w267,w4,w68,w210],0x10300300500191ee0191a0191ee0195019a5002c8506d5001050001930120030001903c50),
([w0,w1,w211,w2,w3,w269,w68,w210],0x101a3001a3001a500190191a01905019c500101ac500101a50003012001a30001903e50),
([w0,w1,w211,w2,w3,w4,w68,w271],0x101a003001a001ee0191a01ee0507a1aa5001df02b800101a000012001a00001dc50),
([w0,w1,w2,w3,w637,w4,w68,w210],0x1000496902b3801c3069000069001a007403f28e010006b690000001000),
([w0,w1,w211,w2,w73,w3,w81,w210],0x1001df02d002d000191a042d20402d01f2d02d04969004f002d0004f20001d0002d0),
([w0,w1,w2,w3,w638,w4,w68,w210],0x107a07a01df039c07a01df039c001df039c02fa01a007a039c02fa0006b2fa0007a00018000),
([w0,w1,w2,w3,w4,w639,w68,w210],0x102dc02dc3807a0405b01df07a002b802b807a01907a002b802dc006b2dc00007a0010000),
([w266,w0,w1,w2,w267,w4,w68,w210],0x100000000191a0002c02c0002c001d004804807019a6a01d202c8106d18075010),
([w266,w0,w1,w2,w3,w269,w68,w210],0x100000000191a0002c02c0002c001d01cb004807019c1b901d201d01ac18075010),
([w266,w0,w1,w2,w3,w4,w68,w271],0x10000000000019e0000048048000480702b1aa01c3029102e18075010),
([w0,w1,w640,w2,w3,w4,w68,w210],0x1000000000002b3802a0101802a01fc000000000001fc01fc),
([w0,w1,w2,w267,w4,w68,w442,w210],0x103c6a200001200000000190003c03c5a03c0003c0003c0000),
([w0,w1,w2,w641,w4,w68,w212,w210],0x10120000120002e6d00000191a0002a02a02a0002a002a02a0000),
([w0,w1,w2,w3,w269,w68,w442,w210],0x103e1b92000000029e2000001a0003e03e5803e0003e0003e0000),
([w0,w1,w2,w3,w642,w68,w212,w210],0x10120000120002e200000191a0002a02a02a0002a002a02a0000),
([w0,w1,w2,w3,w4,w68,w271,w442],0x10000120002e20000001a0001dc19d01dc01dc0001dc0001dc0000),
([w0,w1,w2,w3,w4,w68,w212,w643],0x107e000076820002e200000191a0002a02a02a0002a002a02a0000),
([w568,w1,w2,w3,w4,w68,w212,w210],0x10120000120002e200000191a0001fc01fc01fc0001fc001fc030000),
([w0,w1,w2,w267,w4,w68,w423,w210],0x1076a200001200000000191a0005a005a0005a001d2030000),
([w0,w1,w2,w569,w4,w68,w212,w210],0x10120000120005a00000191a0005a05a05a0005a001d030000),
([w0,w1,w2,w3,w269,w68,w423,w210],0x1071b9200000002e200000191a00058005800058001d2030000),
([w0,w1,w2,w3,w570,w68,w212,w210],0x10120000580002e200000191a0005805805800058001d030000),
([w0,w1,w2,w3,w4,w68,w271,w423],0x10000120002e2000000000019d000001d2000000),
([w0,w1,w2,w3,w4,w68,w212,w571],0x1019d000076820002e200000191a00019d019d019d00019d001d030000),
([w0,w1,w398,w2,w267,w4,w68,w210],0x10506a0000019a0190000502a806d50019a0500010100100003c50),
([w0,w1,w398,w2,w3,w269,w68,w210],0x10501b90000019c0191a000050101b90019c0500010100100003e50),
([w0,w1,w2,w3,w4,w212,w281,w210],0x1001c01c2001c0120002e91c0001ee1a00001c01c00001c00100000),
([w0,w1,w2,w349,w3,w4,w68,w210],0x1001b903902a801ac01ac02b380392000003a01f907403903903901ac01039001cc03a01d039600),
([w0,w1,w2,w3,w4,w68,w644,w210],0x102b70000695d000691f000000007070000001d00000),
([w0,w1,w2,w73,w267,w4,w68,w210],0x1006a03902f06d02dd2e019a6a02e91c300391f001903a05d07503903903901b01039001cc03a01b03c100),
([w0,w1,w2,w73,w3,w269,w68,w210],0x1002f01f06801ac01ac019c1b901c31cc201ac0001a03a01f907503903901b01ac01039001cc01b01d03e100),
([w0,w1,w2,w77,w3,w269,w68,w210],0x1000001ac0019c30032e0001a005030102e000582e030030003e300),
([w0,w1,w2,w267,w3,w269,w68,w210],0x100001802e039019c1b901ac01ac000191a001ac501ac01802e001ac70582e018003a001ac1803e1800),
([w0,w1,w2,w267,w3,w4,w68,w271],0x100006a02e03906a02e039000191a007506a01802e0072e019d2e018003a002e1801dc1800),
([w0,w1,w2,w3,w645,w4,w68,w210],0x100002b3801ce010001b05a00001ce005a00005a0000019e03c00),
([w0,w1,w2,w267,w399,w4,w68,w210],0x106a06a0002e91c302a8019a002a8019a019a01900750019a0180018001806a01d003c6a000),
([w0,w1,w2,w267,w269,w4,w68,w210],0x100101c3019a6a01c300003903900191a07507500101010100100101d03c1000),
([w0,w1,w2,w267,w269,w68,w212,w210],0x1012000000000000191a000707070007001d030000),
([w0,w1,w2,w267,w269,w68,w210],0x104ee30101c301802e03904ee501951a075075074ee201c201072e07201d01c3201d02e18075071),
([w0,w1,w2,w267,w4,w68,w443,w210],0x102a8200000000000019000707070007001d030000),
([w0,w1,w2,w267,w4,w68,w271,w212],0x1000012000000000191a00070707000701d0030000),
([w0,w1,w2,w267,w4,w68,w271,w210],0x10019a3019a02a802a80019a6a019a00019a5019a0191a00019a701010001019a6a03c6a010000),
([w0,w1,w2,w267,w4,w68,w271],0x101c302a801c302e6a02e03907501951a07507501201c2072a8072e07206a101c3202a8102e18075071),
([w350,w0,w1,w2,w267,w4,w68,w210],0x10000001d00190001801800018001d00483c00019a6a01c302c8100750180),
([w0,w1,w2,w267,w646,w4,w68,w210],0x100003c6a202e6d0392004a000019006d3c01e03c03c003c5a03c03c003c03c00483c00),
([w0,w1,w2,w267,w645,w4,w68,w210],0x1000019a6a02e010003900019006d7005a05a0005a05a003a003a03c00),
([w0,w1,w2,w267,w283,w4,w68,w210],0x1000019a6a06d01000000190006d07070070070030018000),
([w0,w1,w2,w267,w4,w68,w212,w210],0x1019a7200001200000000191a0005a05a05a0005a001d030000),
([w0,w1,w2,w349,w267,w4,w68,w210],0x1003a03902a803902dd2e019a6a039200001903a01f907503903903903901039003903a01d039200),
([w0,w1,w2,w267,w4,w647,w68,w210],0x1002a8202e00000002dd2e001906d2c8000102e05a2c8000100101d0000),
([w0,w1,w2,w648,w267,w4,w68,w210],0x106a06a0019a002a8006a1c202a80019a01900075019a0180001801806a01d0003c6a00),
([w0,w1,w2,w267,w81,w4,w68,w210],0x1000495b019a3000003906d300193050300101001003003003c3000),
([w0,w1,w2,w267,w4,w68,w82,w210],0x102a800000495b002e01c00051ee0190001c01c01c0001c001010000),
([w0,w1,w2,w267,w400,w4,w68,w210],0x1019a019a0001c3006a003a02e6a06a019006a720019a0100100106a01003c6a000),
([w0,w1,w2,w267,w4,w401,w68,w210],0x1019a00019a002a806a006d300501930300019a0101000306a0303c30000),
([w0,w1,w2,w3,w4,w212,w450,w210],0x107e07e07e07e001c6820002e91c068050191a00001c01c00001c001d00000),
([w0,w1,w2,w3,w4,w68,w649,w210],0x107e000076820002e38000000007070000001d00000),
([w0,w1,w2,w399,w3,w269,w68,w210],0x101b901b9001ac001d001b91c2010019c01a00075019c0180001801801b901d0003e1b900),
([w0,w1,w2,w3,w269,w68,w82,w210],0x10680000018a002e01c000501a0001c01c01c0001c001010000),
([w0,w1,w2,w3,w4,w68,w252,w210],0x1068000018a1c20495b002e01c00018a01a0001c01c01c0001c001010000),
([w0,w1,w2,w3,w269,w68,w443,w210],0x1068200000002e200000191a000707070007001d030000),
([w0,w1,w2,w3,w269,w4,w68,w271],0x1006801c306806800003903900191a07506800101076801001001068101dc1000),
([w0,w1,w2,w3,w4,w650,w68,w210],0x1002b3801f1c000580001801b0001f70005800058000001d03e000),
([w0,w1,w2,w3,w269,w400,w68,w210],0x1019c001c3019c0019c01b9001b901b901b901a01b973bf00019c0101000101b90103e1b90000),
([w0,w1,w2,w3,w269,w68,w271,w212],0x100000002e2000000191a00070707000701d0030000),
([w0,w1,w2,w3,w269,w68,w271,w210],0x10019c3019c019c1b9019c001b901b900019c5019c0191a00019c701010001019c1b903e1b9010000),
([w0,w1,w2,w3,w269,w68,w271],0x101c30101c301b902e03907501951a07507501201c201072e07201b9101c3201d02e18075071),
([w312,w0,w1,w2,w3,w269,w68,w210],0x10000003a001a000101000100101cb1f8000019c1b901c3001ac1075010),
([w0,w1,w2,w3,w269,w651,w68,w210],0x1003e1b9203e3200000029e20001a03e520003e03e03e5803e003e003e001cb1f803e00),
([w0,w1,w2,w3,w269,w650,w68,w210],0x10019c1b901c300000018039001a075000580580058005800101d03e000),
([w0,w1,w2,w3,w269,w287,w68,w210],0x10071b92032000000718203a070191a003f4e0070707000700301d0000),
([w0,w1,w2,w3,w269,w68,w212,w210],0x1019c7200000002e200000191a0005805805800058001d030000),
([w0,w1,w2,w349,w3,w269,w68,w210],0x1001b903901d01ac01ac019c1b9039200001a03a01f907503903903901ac01039003903a01d039200),
([w0,w1,w2,w3,w652,w269,w68,w210],0x1019c019c0001c3001b9001b901b901b901a001b9720019c0100100101b901003e1b9000),
([w0,w1,w2,w3,w269,w401,w68,w210],0x1019c00019c00101b9001b9005030300019c0101000301b90303e30000),
([w0,w1,w2,w653,w4,w68,w212,w210],0x1068000018a720002e6d00000191a000707070007001d030000),
([w0,w1,w2,w3,w4,w68,w212,w654],0x107e000018a720002e200000191a000707070007001d030000),
([w0,w1,w3,w4,w453,w68,w212,w210],0x107e03007e07e019706803bf70007e076a20006a07007070007e0030000),
([w0,w1,w2,w3,w4,w68,w655,w210],0x107e00002dc380002e2000000007070000001d00000),
([w0,w1,w2,w3,w4,w68,w212,w656],0x1019d00001200018200000191a000019d019d00019d001dc19e01000019d),
([w0,w1,w2,w3,w4,w68,w656],0x10102902902f02f02f010102902f0019d019d019d019d019e0102902f018019d),
([w0,w1,w2,w3,w4,w68,w271,w212],0x1000076820002e2000000191a00019d019d019d00019d01d0030000),
([w657,w0,w1,w2,w3,w4,w68,w210],0x103bd03bd000003b9000029b0000001000029b029b01c301f4fe05d3bd029b029b0),
([w0,w1,w2,w658,w3,w4,w68,w210],0x100000001bc001f302d000001bc01bc018c1d90002b300000063001bc),
([w659,w0,w1,w2,w3,w4,w68,w210],0x101990199000004bb00004bb0000004800001c0199019901af02ab074010),
([w660,w0,w1,w2,w3,w4,w68,w210],0x100000000000790018c018c019e00000029802b3801c30790790740790),
([w0,w1,w661,w2,w3,w4,w68,w210],0x10000000000038405201da01da001da00001db1da01da420000040640),
([w0,w1,w2,w3,w662,w4,w68,w210],0x100002b38006e00006e00003006e06e006e000030063000),
([w0,w2,w319,w73,w3,w4,w68,w210],0x1004bf04b068802b902b904bf5ff010001b001b02b901b0001b0402b9100001b01b03ca100),
([w0,w1,w2,w73,w3,w4,w320,w210],0x1004c8039068a02aa02aa04c8689039000001b0402aa101b001b02aa0101b0001b01b03ea100),
([w663,w0,w1,w2,w3,w4,w68,w210],0x10000000003f03f01800000000048002b3801c305e05e05e010),
([w0,w1,w2,w3,w664,w4,w68,w210],0x10300302b38001f3002e90028f001a00303f28e0101001000030063000),
([w1,w2,w95,w3,w665,w4,w68,w210],0x100006c06c0001dd0001e830000000003030101006c0010),
([w0,w1,w2,w3,w666,w4,w68,w210],0x100002b3806e06e00006e000074006e68b2018c018c0018c03000019e000),
([w0,w1,w2,w3,w667,w4,w68,w210],0x100002b38030100002bf720701903f003f28e07070070070030018000),
([w0,w1,w2,w73,w3,w81,w281,w210],0x1000049c0690690490049690004f01cc01cc049504b069006904900028d004b0496900),
([w668,w0,w1,w2,w3,w4,w68,w210],0x10001002e90001000100000048000002b38019801980198074010),
([w0,w1,w669,w2,w3,w4,w68,w210],0x10004940000401ee1a03bf03bc03840520403bc001000010120000040640),
([w0,w1,w2,w3,w81,w4,w281,w210],0x10049069490000006902e9004049501001069049000001049690000),
([w0,w1,w2,w73,w3,w451,w68,w210],0x1002f01f018f06e06e0002800001b01b006e5892018c006e001b0003901b000),
([w0,w1,w2,w73,w3,w81,w287,w68,w210],0x10038b01f000000202bf004903902bf00019001900000000000000000),
([w0,w1,w2,w73,w3,w287,w68,w210],0x1002f3a01f3a06802bf03a001cc03a0068c0191a003a04e01f901f901b02bf001f9003a03a01d000),
([w670,w0,w1,w2,w3,w4,w68,w210],0x1000000000001a9018c0018c019e00000029802b3801a90101a907401a90),
([w0,w1,w671,w2,w3,w4,w68,w210],0x100000000000384018e04018e0018e00001db1c8018e42000000640),
([w0,w1,w2,w3,w672,w4,w68,w210],0x100002b3806e000006e000074006e004906e00000061000),
([w0,w2,w322,w77,w3,w4,w68,w210],0x10000019b00368d004300101000100005031900030001ba300),
([w673,w0,w1,w2,w3,w4,w68,w210],0x100000000003f01800000000048002b3804a01f104a04a010),
([w0,w1,w2,w3,w358,w4,w68,w210],0x1001b90302b3801c300001ac01ac000701f7028e0101010100100101061000),
([w674,w0,w1,w2,w3,w4,w68,w210],0x103bd03bd00004fe068e00004ba00058f019e0028d00004ba04ba01c304fe04ba07404ba0),
([w0,w1,w675,w2,w3,w4,w68,w210],0x105040000402ea00002ea0520402ea002ea00001db1c802b4000000640),
([w0,w1,w2,w3,w676,w4,w68,w210],0x100002df001f300002df00003002df02df004c90004c90300630002df),
([w677,w0,w1,w2,w3,w4,w68,w210],0x100000000003ec068f00000000048007d01c301bb03ec07d010),
([w0,w1,w2,w3,w678,w4,w68,w210],0x1000305d8001df00002d001a007a02d05d800010007a00063000),
([w679,w0,w1,w2,w3,w4,w68,w210],0x10199019901af002e901af05d901d0005d90000004800001c0199019901af04de0740180),
([w0,w1,w680,w2,w3,w4,w68,w210],0x107a07a040004059a0191a0404059a07a0402b80059a00000182000000640),
([w681,w0,w1,w2,w3,w4,w68,w210],0x100000039000004d5ab2018c018c0019e0004d80019e029802b3804d04d05d19e07404d0),
([w0,w1,w682,w2,w3,w4,w68,w210],0x10000000000038404ff04ff05d4004ff00001db1c8044ff2000000640),
([w0,w1,w2,w683,w3,w4,w68,w210],0x1000001dd002b3806e06e00000107406e0001dd06e0000006100),
([w0,w2,w330,w3,w81,w4,w68,w210],0x1000495b03698000002d02d0101001000405031900003001d000),
([w0,w1,w2,w360,w3,w81,w4,w68,w210],0x100049000000202bf30003902bf000190000000000000000000),
([w0,w1,w2,w360,w81,w4,w68,w210],0x1000495b034a8000002033a00193030300101001003003001d000),
([w359,w0,w1,w2,w3,w4,w68,w210],0x10000003a0003f0019e000000000480702b3801c301f105d18067010),
([w0,w1,w2,w360,w3,w4,w68,w210],0x100002bf2a802bf301f902b3801c301f3900019001802bf018018002bf7018018003a002bf18061800),
([w0,w1,w2,w360,w4,w287,w68,w210],0x10072a820320001200003a04a80191a003f4e0070707000700301d0000),
([w0,w1,w2,w360,w4,w68,w210],0x104a8302a802c8304a82a801801f904a82a803190101804a87201202c8701807204a82a801202c8103a018071),
([w0,w1,w2,w3,w4,w684,w287,w68],0x1068000076820003a2003a0191a00703f4e007070700070301d00000),
([w1,w2,w3,w665,w81,w4,w68,w210],0x1000495b01e830004d04d004d001dd06c06c0003030300304d04d004d04d00),
([w0,w1,w685,w2,w3,w4,w68,w210],0x10005b000000001ed06f06f0105c406f000000000006f029c),
([w0,w1,w2,w686,w3,w4,w68,w210],0x100000002a90305c01800000070000707000005c0190),
([w0,w1,w2,w687,w3,w4,w68,w210],0x10005b000013801c301ea018001ee001802ef02ef05039a05bb0039a000001d002ef),
([w0,w1,w119,w2,w3,w4,w68,w688],0x1000495b00004be01ee03bf0400504042fa004be000010100000401e840),
([w0,w1,w2,w3,w689,w4,w68,w210],0x100004dd02bc02bc00002bc000074002bc000018c01000019e000),
([w0,w1,w2,w3,w690,w4,w68,w210],0x1000049b03069000049b000003f28e07000700000018000),
([w691,w0,w1,w2,w3,w4,w68,w210],0x100003bd003bd000002cd0039a00000001d029802cd01c302cd03bd07402cd0),
([w0,w1,w692,w2,w3,w4,w68,w210],0x1000000000001cf0501cf05d4001cf00001c801cf000000640),
([w0,w1,w2,w3,w4,w693,w68,w210],0x102ff02ff002ff002ff04c9002d02d04c9030320002ff018c2ff04c900004c90306300002ff),
([w694,w0,w1,w2,w3,w4,w68,w210],0x100007d001fe0003bf01fe0598000000000480707d01c301bb01fe07d010),
([w0,w1,w2,w3,w4,w695,w68,w210],0x1039b039b0039b0301df07a0302d02d07a019707a002d039b0701200007a010630000),
([w696,w0,w1,w2,w3,w4,w68,w210],0x10005b000000005990000004800000199019901af02ab074010),
([w0,w1,w697,w2,w3,w4,w68,w210],0x10005b000001900404be07a0402b8004be000001000000640),
([w698,w0,w1,w2,w3,w4,w68,w210],0x100003bd000000029a029a00019e00000180298029a029a04fe03bd074029a0),
([w0,w1,w699,w2,w3,w4,w68,w210],0x1000000000001bc01bc0405d4001bc00001db1c802b4000000640),
([w700,w0,w1,w2,w3,w4,w68,w210],0x100007d00000004bb000000000480707d01c301bb01fe07d010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P 900 p.2 [])
noncomputable def b19_D7 : List StD := ([
([w0,w294,w2,w3,w4,w68,w210],0x10004000001a001ba010000000000),
([w0,w1,w403,w2,w267,w4,w210],0x1000000000003c0003c03c000003c029c),
([w0,w1,w403,w2,w3,w269,w210],0x100000000001a03e0003e03e000003e029c),
([w0,w1,w403,w2,w3,w4,w271],0x1000000000001d9000000000029c),
([w568,w1,w2,w3,w4,w68,w210],0x1000000000002a0000000000),
([w0,w471,w2,w3,w4,w68,w397],0x10000001b000002b00000000590059),
([w0,w701,w2,w3,w4,w68,w210],0x10000000000010000000000),
([w0,w1,w2,w3,w4,w702,w210],0x1000000000001c0000000000),
([w0,w703,w2,w3,w4,w68,w210],0x10000000000010000000000),
([w0,w704,w2,w3,w4,w68,w210],0x10000000000010000000000),
([w9,w0,w1,w147,w3,w480,w210],0x10000400401ec00000001cb003f03f03f01f010),
([w0,w294,w2,w483,w4,w68,w210],0x10004000001a001ba010000000000),
([w0,w294,w2,w3,w482,w68,w210],0x10004000001a004010000000000),
([w0,w294,w2,w3,w4,w68,w484],0x10004000001a004039e0000000000),
([w0,w294,w2,w3,w4,w68,w397],0x1039e001000001a0018039e0000039e000003b),
([w0,w294,w2,w3,w4,w68,w363],0x1039e001000001a001800000039e000002c),
([w0,w294,w25,w3,w4,w68,w210],0x100040050400400018000000001ba00),
([w0,w294,w2,w3,w81,w4,w210],0x1000002d000401a04010000000000),
([w0,w1,w2,w483,w482,w68,w210],0x10004000001a004010000000000),
([w0,w1,w2,w483,w4,w68,w484],0x10004000001a004cb02fa0000000000),
([w0,w1,w2,w3,w482,w68,w484],0x100040000000402dc0000000000),
([w0,w1,w2,w3,w4,w68,w705],0x1000000001a0002b01dc000001dc00001dc),
([w0,w1,w2,w267,w4,w68,w210],0x100000000190003c03c0003c003c0000),
([w0,w1,w2,w3,w269,w68,w210],0x1000000001a0003e03e0003e003e0000),
([w0,w1,w2,w408,w267,w4,w210],0x100000000001903c0003c03c00003c0190),
([w0,w1,w2,w408,w3,w269,w210],0x100000000001a03e0003e03e00003e0190),
([w0,w2,w261,w3,w4,w68,w210],0x100040000100000191a001ba0000000),
([w13,w0,w1,w2,w73,w437,w210],0x100000001b0000002cc0002902cc01f0402cc0),
([w0,w1,w2,w706,w4,w68,w210],0x1000000000007070007007b0000),
([w0,w518,w2,w3,w4,w68,w397],0x10000001b000002b00000000004d),
([w0,w2,w707,w3,w4,w68,w210],0x100040000100000191a001ba0000000),
([w0,w1,w2,w708,w4,w68,w210],0x100000000190003c03c0003c003c0000),
([w0,w409,w261,w3,w4,w68,w210],0x1000400001ec00000191a001ba0000000),
([w0,w1,w409,w267,w4,w68,w210],0x100000000190003c03c0003c003c0000),
([w0,w1,w409,w3,w269,w68,w210],0x1000000001a0003e03e0003e003e0000),
([w0,w409,w707,w3,w4,w68,w210],0x1000400001ec00000191a001ba0000000),
([w0,w1,w409,w708,w4,w68,w210],0x100000000190003c03c0003c003c0000),
([w0,w2,w709,w3,w4,w68,w210],0x1000400001004000191a001ba0000000),
([w0,w2,w261,w410,w4,w68,w210],0x1000400004f004000191a001ba00001f8000),
([w0,w2,w261,w3,w4,w411,w210],0x100040000100000191a001ba0000000),
([w0,w2,w261,w3,w4,w412,w68],0x10040000001000191a0001ba0000000),
([w0,w1,w2,w3,w4,w710,w68],0x10000000000001e8000000000),
([w0,w1,w2,w711,w4,w68,w210],0x100000000190003c03c02c8003c003c01f803c00),
([w0,w1,w2,w410,w269,w68,w210],0x1000000001a0003e03e03e003e003e01f8000),
([w0,w1,w2,w267,w4,w411,w210],0x100000000190003c03c0003c003c0000),
([w0,w1,w2,w267,w4,w412,w68],0x100000001900003c03c0003c03c00000),
([w0,w1,w2,w3,w269,w411,w210],0x1000000001a0003e03e0003e003e0000),
([w0,w1,w2,w3,w269,w412,w68],0x100000001a00003e03e0003e03e00000),
([w0,w1,w2,w712,w4,w68,w210],0x100000000190003c03c0003c003c0000),
([w0,w2,w707,w3,w4,w411,w210],0x100040000100000191a001ba0000000),
([w0,w1,w2,w712,w4,w411,w210],0x100000000190003c03c0003c003c0000),
([w0,w413,w18,w3,w4,w212,w210],0x10300120018200018c00001db0001a007b000302a),
([w0,w1,w413,w2,w267,w4,w210],0x1000000000003c0003c320000003c029c),
([w0,w1,w413,w2,w3,w269,w210],0x100000000001a03e0003e320000003e029c),
([w0,w294,w2,w393,w4,w68,w210],0x1000301ba01ba01ba003001ba010000000000),
([w0,w1,w2,w393,w482,w68,w210],0x10003069030690030069010000000000),
([w71,w0,w1,w2,w267,w4,w210],0x100000003c0003c000000004a003c0),
([w71,w0,w1,w2,w3,w269,w210],0x100000003e0003e0000000029e01a03e0),
([w0,w1,w2,w393,w81,w414,w210],0x100006906903003030690100000001cb000),
([w71,w0,w1,w2,w713,w4,w210],0x1001d03a0004a0100030000005dc01003010),
([w71,w0,w1,w2,w393,w269,w210],0x10029e029e00029e0100030000005dd01003010),
([w71,w0,w1,w18,w267,w4,w210],0x100000003c0000000303c0003003c320),
([w71,w0,w1,w18,w3,w269,w210],0x100000003e0000000303e000301a03e320),
([w71,w0,w1,w2,w267,w4,w397],0x100000000003c04e900003c0001003c0),
([w71,w0,w1,w2,w3,w269,w397],0x100000000003e04ea00003e000101a03e0),
([w71,w0,w1,w2,w3,w4,w606],0x100000000001c8000001dc000101a01dc0),
([w71,w0,w1,w2,w3,w323,w210],0x1000000010001001cb000001029e04010),
([w0,w1,w2,w714,w4,w68,w210],0x100006903069000069010000000000),
([w71,w0,w1,w2,w267,w269,w210],0x100000001000300000000301a010),
([w71,w0,w1,w2,w267,w4,w271],0x100000001000300000000301a010),
([w71,w0,w1,w2,w3,w269,w271],0x100000001000300000000301a010),
([w0,w1,w2,w3,w542,w81,w210],0x10004cc05a804cc04cc003a0401cc028d0004cc0001cb004cc00),
([w71,w0,w1,w2,w360,w4,w210],0x10000000100030000000030010),
([w0,w2,w261,w3,w4,w68,w418],0x10002ba0000100000191a001ba0000000),
([w0,w1,w2,w267,w4,w68,w418],0x100000000190003c03c0003c003c0000),
([w0,w1,w2,w3,w269,w68,w418],0x1000000001a0003e03e0003e003e0000),
([w0,w1,w2,w715,w4,w68,w210],0x10000000000029f029f00029f007b0000),
([w0,w1,w2,w716,w4,w68,w210],0x1000000000001e8070007007b0000),
([w0,w1,w2,w3,w717,w68,w210],0x1000000000001e8070007007b0000),
([w427,w0,w18,w3,w4,w212,w210],0x102c00392002c200018c0001d802c02a01802c002a002c01a0),
([w427,w0,w2,w18,w3,w81,w4,w210],0x10000000000001d801f9000007b00000060000),
([w0,w18,w3,w4,w389,w240,w210],0x101c001c8001c12000389201dd039001ce019180000602c001ce0),
([w0,w25,w261,w3,w4,w68,w210],0x100040050401800000194000000018e00),
([w0,w25,w18,w77,w4,w389,w210],0x100000030050000005320002c005900),
([w0,w25,w18,w3,w81,w4,w389,w210],0x10000000003ad03004000000503df000000000),
([w0,w18,w3,w4,w389,w252,w210],0x10001c800120490038900001d901a0000601d8000),
([w0,w147,w18,w3,w81,w389,w210],0x1000000003000500532050001d80000),
([w0,w2,w18,w267,w4,w389,w210],0x100000000500075050750750002c00003c5),
([w0,w2,w18,w3,w269,w389,w210],0x1000000001a500075051db0750750002c00003e5),
([w0,w18,w267,w4,w68,w389,w210],0x1001c300001c30003890001930318c00002c03c3000),
([w0,w18,w3,w269,w68,w389,w210],0x1001c300001c300038900030300002c03e3000),
([w0,w18,w267,w3,w4,w389,w210],0x10000180389039001c803900019001801d9002c003c18060),
([w0,w18,w267,w4,w389,w212,w210],0x1012005a001200000005a0191a00002c02c000),
([w0,w18,w267,w4,w389,w210],0x101010101803890390101190101801d802c203c103c1802c),
([w0,w18,w3,w269,w4,w389,w210],0x100101001c8000039039001a0101d90003903e10600),
([w0,w18,w3,w269,w389,w212,w210],0x101200580000038920000580191a00002c02c000),
([w0,w18,w3,w269,w389,w210],0x1010101018038903901011a0101801d802c203e103e1802c),
([w0,w18,w3,w4,w389,w271,w212],0x10019d00120003892000019d00191a0001dc002c000),
([w0,w2,w261,w3,w4,w68,w338],0x101bc001000000000191a0018001bc00002c0),
([w0,w2,w261,w3,w81,w4,w210],0x1000002d0010000040191a040000000),
([w0,w18,w3,w283,w4,w389,w210],0x1000001c801000038920019001d904cd002c00600),
([w0,w18,w3,w4,w287,w389,w210],0x100701db1c800012000718201f900191a01d902bb0001f906000),
([w0,w1,w18,w3,w4,w320,w210],0x10001c000000001c01c0000000001c),
([w0,w1,w18,w267,w4,w68,w210],0x10000000019000701c200000300007),
([w0,w1,w18,w3,w323,w68,w210],0x10001c0000010001c01c2010000100001c),
([w0,w1,w18,w3,w269,w68,w210],0x1000000001a000701c200000300007),
([w0,w1,w18,w267,w269,w68,w210],0x100000000191a000701c200000300007),
([w0,w1,w18,w267,w4,w68,w271],0x100000000191a000701c200000300007),
([w0,w1,w18,w3,w269,w68,w271],0x100000000191a000701c200000300007),
([w0,w2,w319,w3,w4,w68,w210],0x10000000100000000000000),
([w0,w2,w322,w3,w4,w68,w210],0x10000000100000000000000),
([w0,w1,w2,w569,w4,w68,w210],0x10000000000070000000000),
([w0,w1,w2,w3,w718,w68,w210],0x1000000000001c0000000000),
([w0,w2,w330,w3,w4,w68,w210],0x10000000100000000000000),
([w0,w1,w2,w3,w570,w68,w210],0x10000000000070000000000),
([w0,w2,w261,w3,w4,w68,w567],0x101bc00300001bc00000191a002d0000002c0),
([w568,w1,w2,w569,w4,w68,w210],0x10000000000070000000000),
([w568,w1,w2,w3,w570,w68,w210],0x10000000000070000000000),
([w568,w1,w2,w3,w4,w68,w571],0x10000000000070000000000),
([w0,w1,w2,w569,w570,w68,w210],0x10000000000070000000000),
([w0,w1,w2,w569,w4,w68,w571],0x10000000000070000000000),
([w0,w1,w2,w3,w570,w68,w571],0x10000000000070000000000),
([w0,w1,w18,w360,w4,w68,w210],0x100000000190007073200000300007),
([w719,w1,w2,w3,w4,w68,w210],0x10000001b0003f0070000000000),
([w0,w1,w2,w720,w4,w68,w210],0x10000000000070000000000),
([w721,w1,w2,w3,w4,w68,w210],0x100003c8004eb0003bf04eb070000000000),
([w0,w1,w2,w722,w4,w68,w210],0x1000000000007000001a8000007),
([w0,w1,w2,w3,w4,w723,w210],0x10302dc003e8002d03e807002d070300003e8000007),
([w724,w1,w2,w3,w4,w68,w210],0x100003c8000000070000000000),
([w0,w1,w2,w725,w4,w68,w210],0x1000000000007000001a8000007),
([w0,w1,w2,w3,w726,w68,w210],0x105a905a9003e9000700007000003e9000007),
([w0,w2,w59,w73,w145,w68,w210],0x10000000000000000001cc05900),
([w0,w1,w2,w3,w4,w727,w210],0x10001c000000001c00001c000000),
([w0,w2,w261,w3,w4,w426,w210],0x10002c90002d0100000191a0040000000),
([w0,w1,w2,w728,w4,w68,w210],0x1000000001900070700070030000),
([w427,w0,w1,w2,w267,w4,w210],0x100000003c0002c201d803c0180502980002c003c0),
([w427,w0,w1,w2,w3,w269,w210],0x100000003e0002c201d803e0180502980002c01a03e0),
([w427,w0,w2,w3,w4,w452,w68,w210],0x100018c000000000000038e02980000002cd00000),
([w0,w1,w2,w267,w4,w389,w210],0x100000000190007000072002c0000),
([w0,w1,w2,w3,w323,w389,w210],0x10001c0000040001c00001c52002c0000),
([w729,w1,w2,w3,w4,w68,w210],0x1000001ff01b000001c000000002e00),
([w0,w1,w2,w3,w730,w68,w210],0x1000000000001c0000000000),
([w0,w1,w2,w3,w269,w389,w210],0x1000000001a0007000072002c0000),
([w0,w2,w3,w4,w632,w68,w389],0x1002b010018f0001e9001e900700003c9038f0000),
([w0,w1,w2,w267,w269,w389,w210],0x100000000191a0007000072002c0000),
([w0,w1,w2,w267,w4,w389,w271],0x100000000191a0007000072002c0000),
([w0,w1,w2,w3,w269,w389,w271],0x100000000191a0007000072002c0000),
([w0,w2,w261,w3,w4,w68,w597],0x1000400001bc00000191a0040000000),
([w0,w1,w2,w3,w4,w731,w210],0x10000001b0004e00700001db1c8000000),
([w732,w1,w2,w3,w4,w68,w210],0x1038e038e00000500001c0000000000),
([w733,w1,w2,w3,w4,w68,w210],0x1038e038e04ec002e904ec0501c0001c0000500002e00),
([w0,w1,w2,w360,w4,w389,w210],0x100000000190007000072002c0000),
([w0,w1,w2,w734,w4,w68,w210],0x10000000000070000000000),
([w607,w0,w2,w3,w4,w68,w397],0x100000019e0000003a0059005aa000590590),
([w0,w2,w59,w73,w4,w68,w397],0x10058804b01dd000588001b00001b000001b059019e0),
([w0,w2,w319,w3,w4,w68,w397],0x10049001dd000398000000000000019e0),
([w0,w1,w2,w3,w4,w320,w397],0x10001c0000000000001c0000001c),
([w0,w2,w322,w3,w4,w68,w397],0x100000003ae000000000000019e0),
([w0,w1,w2,w267,w4,w68,w397],0x1000000001900007000700100007),
([w0,w1,w2,w3,w323,w68,w397],0x10001c00000100001c01001c00100001c),
([w0,w1,w2,w3,w4,w68,w735],0x102fb000004b00180002b01c0001c8002c00001c),
([w0,w25,w261,w3,w4,w68,w397],0x102fc004f02fc0104f02fc00000191800028000018e02c0),
([w0,w2,w330,w3,w4,w68,w397],0x1000000039f000000000000019e0),
([w0,w1,w2,w3,w269,w68,w397],0x1000000001a00007000700100007),
([w0,w1,w2,w73,w3,w437,w397],0x1005de03fd0000001b04e004b03fd000001b0003fd),
([w0,w1,w2,w73,w3,w605,w68],0x1004ce01b0000001b04e004ce04ce000001b0004ce),
([w0,w2,w3,w4,w630,w68,w397],0x104aa02b01fa0018f0001004b007000002ce039000),
([w0,w2,w3,w4,w437,w630,w397],0x104aa04aa000018f000104b000704e0003902ce000),
([w340,w0,w2,w3,w4,w68,w397],0x103fe0039000001a002c03fe000003fe03b02c02c03b0),
([w0,w2,w261,w3,w81,w4,w397],0x10038d0004f0038d00100010191a04f000000390),
([w0,w1,w2,w267,w269,w68,w397],0x100000000191a00007000700100007),
([w0,w1,w2,w267,w4,w68,w606],0x100000000191a000707000700100007),
([w0,w1,w2,w3,w269,w68,w606],0x100000000191a000707000700100007),
([w0,w2,w3,w666,w4,w68,w397],0x100002b00000000000000019e00),
([w0,w2,w73,w3,w451,w68,w397],0x1005890058906e06e000000001b00003901b00),
([w681,w0,w2,w3,w4,w68,w397],0x10000003900000004d0019e05ab04d04d019e00),
([w0,w1,w2,w360,w4,w68,w397],0x100000000190000700180700100007),
([w0,w1,w2,w3,w4,w736,w68],0x10000004b01a03af04e00702b0001c801000007),
([w2,w610,w319,w3,w4,w68,w210],0x1000500001b000000000004e001b03ca),
([w1,w2,w610,w3,w4,w320,w210],0x1000500000000004e003ea01b000001b),
([w1,w2,w610,w3,w4,w68,w612],0x1000500000000004e005ac01e8000001b),
([w0,w2,w319,w3,w4,w320,w210],0x10005000010000000010000004),
([w0,w2,w319,w3,w4,w68,w612],0x1000000039800000000000000),
([w0,w2,w319,w3,w4,w68,w368],0x10039800398000000000000000019e0),
([w0,w2,w737,w3,w4,w68,w210],0x10000000100000000000000),
([w0,w1,w2,w3,w4,w320,w612],0x10005000000003cb000010000040),
([w0,w1,w2,w3,w323,w68,w210],0x10001c0000040001c01c0001c0010000),
([w0,w1,w2,w3,w323,w320,w210],0x10000000040001c01c0001c0010000),
([w0,w2,w322,w3,w4,w68,w613],0x100000003ae00000000000000),
([w0,w2,w322,w3,w4,w68,w370],0x10000000000000000000019e0),
([w0,w25,w261,w3,w4,w240,w210],0x10500452005040180000191ee004001800004ed0019),
([w0,w1,w25,w211,w3,w323,w210],0x100039040028e0190190058a01800018201800058a040190),
([w0,w1,w25,w2,w73,w323,w68,w210],0x1000000004003f0003a0100000000000000),
([w0,w1,w25,w2,w349,w323,w68,w210],0x10000000039003f0003a01000000000002c000),
([w0,w2,w261,w3,w4,w240,w210],0x10500452005040180000191ee04ed0404ed01800004ed0019),
([w0,w1,w211,w2,w3,w323,w210],0x1000019019058a040100010001012000019040),
([w0,w1,w2,w267,w323,w68,w210],0x10001c000001950001c01c0001c0010000),
([w0,w1,w2,w267,w4,w68,w615],0x101c000001d001950001c01c0001c001d0000),
([w0,w1,w2,w3,w4,w320,w210],0x10001c000000001c00001c000000),
([w0,w1,w2,w3,w323,w68,w615],0x101c001c001dd039001950001c01c0001c003a002e00),
([w0,w1,w25,w2,w73,w437,w210],0x100002fd0403f0403a028f001b0001b01b00004040),
([w0,w25,w261,w3,w4,w68,w264],0x100040050402fc0000019400000002d00),
([w0,w25,w261,w3,w4,w68,w338],0x102fc004f02fc0104f00000019180001802fc0003ff02c0),
([w0,w25,w261,w73,w4,w68,w210],0x1002ed042d2003004f004000194040400003a01ba00),
([w0,w25,w261,w77,w4,w68,w210],0x103003000301050000195001950003001ba00),
([w0,w25,w261,w3,w81,w4,w210],0x10000042d20304f00000401940000002d00),
([w0,w1,w25,w211,w73,w81,w210],0x100004040493f0019400404f0004f200000400),
([w0,w1,w2,w360,w4,w68,w210],0x1000000001900070700070030000),
([w0,w1,w2,w73,w4,w324,w68,w210],0x1002f0005b02dd000000190000000000000000),
([w0,w1,w2,w73,w324,w68,w210],0x1002f3a0001cc03a001940003df03cc01b003ad003a01b000),
([w0,w2,w738,w3,w4,w68,w210],0x10000000100000000000000),
([w1,w2,w610,w3,w4,w68,w255],0x1000500000000004e002fe02fe000002fe),
([w0,w2,w319,w3,w4,w68,w255],0x100000005ad00000000000000),
([w0,w1,w2,w3,w4,w320,w255],0x100050000003f005ae000010000040),
([w0,w2,w330,w3,w4,w68,w255],0x1000000039f00000000000000),
([w0,w2,w330,w3,w4,w68,w621],0x1000000039f00000000000000),
([w0,w2,w330,w3,w4,w68,w372],0x10000000000000000000019e0),
([w0,w1,w2,w3,w269,w68,w255],0x1000000001a03f003cd05000100100050),
([w0,w147,w2,w261,w3,w81,w210],0x100001000404e304030401a304000000040),
([w0,w2,w261,w436,w4,w68,w210],0x100040000100000191a03bf040000000),
([w0,w2,w261,w3,w4,w437,w210],0x100040002d0100000191a04e040000000),
([w0,w2,w261,w3,w4,w438,w68],0x100400002ed001000191a003bf040000000),
([w0,w1,w2,w436,w269,w68,w210],0x100000000191a00070700070030000),
([w0,w1,w2,w267,w4,w437,w210],0x10000003a01ee01903f4e0070700070030000),
([w0,w1,w2,w267,w4,w438,w68],0x10000003a0190700070700070300000),
([w0,w1,w2,w3,w269,w437,w210],0x10000003a001a04e0070700070030000),
([w0,w1,w2,w3,w269,w438,w68],0x10000001b90191a03bf00070700070300000),
([w0,w1,w2,w436,w739,w4,w210],0x1000000300001e029f0000000000),
([w0,w1,w2,w360,w4,w437,w210],0x10000003a0701903f4e0070700070030000),
([w0,w294,w2,w3,w4,w68,w264],0x1000400000191a00405af0000000000),
([w0,w2,w261,w3,w482,w68,w210],0x100040000100000191a0040000000),
([w0,w1,w2,w3,w482,w68,w264],0x10004000001900402dc0000000000),
([w0,w2,w261,w3,w81,w4,w264],0x1000002d0038d0000040191a040000000),
([w0,w2,w261,w3,w740,w68,w210],0x1000400001004000191a0040000000),
([w340,w0,w2,w3,w4,w68,w338],0x103fe003900000191a002c03fe0000002c02c02c02c0),
([w0,w2,w261,w267,w4,w68,w210],0x10300300500105000191ee0191a0191ee01950193003000019),
([w0,w2,w261,w3,w269,w68,w210],0x101a3001a3001a500101a50001901a190190503001a3000019),
([w0,w2,w261,w3,w4,w68,w271],0x101a003001a00101a0001ee0191a01ee050001a0000),
([w0,w2,w261,w3,w4,w565,w210],0x100040002d0100000191a0040000000),
([w0,w2,w261,w3,w81,w4,w338],0x10038d0004f0000100010191a04f0038d0000390),
([w0,w2,w261,w73,w3,w81,w210],0x1002ba02d002d004f002d000191a042d20400001d000),
([w0,w2,w322,w3,w4,w68,w264],0x100000005b800000000000000),
([w0,w2,w330,w3,w4,w68,w264],0x100000005b900000000000000),
([w0,w1,w2,w3,w4,w437,w264],0x10000002d001904e0402dc0000000000),
([w0,w1,w2,w267,w642,w68,w210],0x100000000190003c03c0003c003c0000),
([w0,w1,w2,w267,w4,w68,w643],0x100000000190003c03c0003c003c0000),
([w0,w1,w2,w641,w269,w68,w210],0x1000000001a0003e03e0003e003e0000),
([w0,w1,w2,w641,w4,w68,w271],0x1000000001a0001dc01dc0001dc001dc0000),
([w0,w1,w2,w3,w269,w68,w643],0x1000000001a0003e03e0003e003e0000),
([w0,w1,w2,w3,w642,w68,w271],0x1000000001a0001dc01dc0001dc001dc0000),
([w568,w1,w2,w267,w4,w68,w210],0x100000000191a00070700070030000),
([w568,w1,w2,w3,w269,w68,w210],0x100000000191a00070700070030000),
([w568,w1,w2,w3,w4,w68,w271],0x10000000000070000000000),
([w0,w1,w2,w267,w570,w68,w210],0x100000000191a00070700070030000),
([w0,w1,w2,w267,w4,w68,w571],0x100000000191a00070700070030000),
([w0,w1,w2,w569,w269,w68,w210],0x100000000191a00070700070030000),
([w0,w1,w2,w569,w4,w68,w271],0x10000000000070000000000),
([w0,w1,w2,w3,w269,w68,w571],0x100000000191a00070700070030000),
([w0,w1,w2,w3,w570,w68,w271],0x10000000000070000000000),
([w0,w1,w2,w3,w269,w281,w210],0x10001c000001a0001c01c0001c0010000),
([w0,w1,w2,w267,w269,w68,w271],0x100000000191a00070700070030000),
([w0,w1,w2,w267,w4,w68,w654],0x1000000001900070700070030000),
([w0,w1,w2,w267,w4,w68,w656],0x100000000191a00007000700100007),
([w0,w1,w2,w267,w741,w68,w210],0x1000004a00019001e03c03c003c03c003c03c03c00),
([w0,w1,w2,w267,w742,w4,w68],0x100000001900003c003c003c03c00000),
([w0,w1,w2,w267,w269,w68,w210],0x100000000191a0004ee0700070030000),
([w0,w1,w2,w267,w4,w68,w271],0x100000000191a00070700070030000),
([w1,w2,w267,w743,w4,w68,w210],0x100003c03c03c004a003c0019003c01e03c03c03c03c03c03c),
([w0,w1,w2,w267,w4,w320,w210],0x10001c000001ee0001c01c0001c0010000),
([w0,w1,w2,w267,w4,w744,w68],0x10000002dd2e01900002e0100010100000),
([w0,w1,w2,w267,w4,w745,w210],0x101c06a00002a8050190001c01c0001c001d0000),
([w0,w1,w267,w4,w453,w68,w210],0x10307019702a80006a0003a0707070006a030000),
([w0,w1,w2,w3,w269,w450,w210],0x101c01b900001d050191a0001c01c0001c001d0000),
([w0,w1,w2,w3,w746,w68,w210],0x10000000000070000000000),
([w0,w1,w2,w653,w269,w68,w210],0x100000000191a00070700070030000),
([w0,w1,w2,w3,w269,w68,w654],0x100000000191a00070700070030000),
([w0,w1,w2,w3,w269,w68,w656],0x100000000191a00007000700100007),
([w0,w1,w2,w747,w269,w68,w210],0x1000000001a0003e03e03e003e003e01f803e00),
([w0,w1,w2,w3,w269,w748,w68],0x100000001a00003e03e0003e03e00000),
([w0,w1,w2,w360,w269,w68,w210],0x100000000191a00070700070030000),
([w0,w1,w2,w3,w269,w684,w68],0x10000001b90191a0700070700070300000),
([w0,w1,w2,w3,w269,w68,w271],0x100000000191a00070700070030000),
([w1,w2,w3,w743,w269,w68,w210],0x100003e03e03e0029e003e001a003e02c03e03e03e03e03e03e),
([w0,w1,w2,w3,w269,w320,w210],0x10001c000001a0001c01c0001c0010000),
([w0,w1,w3,w269,w749,w68,w210],0x105ba070705ba0001b90001b90707070001b9030000),
([w0,w1,w2,w750,w4,w68,w210],0x10000000000070000000000),
([w0,w1,w2,w3,w4,w751,w210],0x10001c000000001c00001db1c000000),
([w0,w2,w752,w3,w4,w68,w210],0x1000400001000001ee1a005bb0000000),
([w0,w1,w2,w73,w360,w81,w68,w210],0x10000002bf004902bf000190000000000000000),
([w0,w1,w2,w3,w4,w753,w210],0x101c04000040400001c00001db1c8000000),
([w0,w2,w754,w3,w4,w68,w210],0x101bf01bf04000405df000040191a04040000000),
([w0,w1,w2,w349,w360,w81,w68,w210],0x10000003a004901000190000000000000000),
([w0,w1,w2,w360,w4,w684,w68],0x10000003a0191a0704e0070700070300000),
([w0,w1,w3,w4,w755,w68,w210],0x105bc058b0705bc007058b00702d07018c7000058b0300007),
([w0,w2,w3,w4,w756,w68,w210],0x104aa04aa0304aa03001bf03002d01bf01970002d01bf010000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P 900 p.2 [])
noncomputable def b19_D6 : List StD := ([
([w0,w413,w18,w267,w4,w210],0x100000000000000303c),
([w0,w413,w18,w3,w269,w210],0x100000000001a0000303e),
([w427,w0,w18,w267,w4,w210],0x100000001d803c01802c0002c00),
([w427,w0,w18,w3,w269,w210],0x100000001d803e01802c0002c01a0),
([w0,w18,w267,w4,w389,w210],0x1000000001900002c000),
([w0,w18,w3,w323,w389,w210],0x10001c00000100002c000),
([w0,w18,w3,w269,w389,w210],0x1000000001a00002c000),
([w0,w18,w267,w269,w389,w210],0x100000000191a00002c000),
([w0,w18,w267,w4,w389,w271],0x100000000191a00002c000),
([w0,w18,w3,w269,w389,w271],0x100000000191a00002c000),
([w0,w18,w360,w4,w389,w210],0x1000000001900002c000),
([w0,w25,w261,w3,w323,w210],0x10003901800019019001800059f0019),
([w0,w2,w261,w3,w323,w210],0x10000100019019059f010000019),
([w0,w25,w261,w73,w81,w210],0x100004f00001940000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P 900 p.2 [])
def b19_D5 : List StD := []
theorem b19_I5 : LevelN false b19_T 5 b19_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C6x0 : levelOK false b19_T b19_t 5 (b19_D5.map Prod.fst) ((b19_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19_I6 : LevelN false b19_T 6 b19_D6 := levelStep b19_B b19_W b19_I5 (chunks 16 b19_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x0 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x1 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x2 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x3 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x4 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x5 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x6 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x7 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x8 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x9 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x10 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x11 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x12 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x13 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x14 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x15 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x16 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x17 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C7x18 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (18*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19_I7 : LevelN false b19_T 7 b19_D7 := levelStep b19_B b19_W b19_I6 (chunks 16 b19_D7 19 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C7x0
  · exact b19_C7x1
  · exact b19_C7x2
  · exact b19_C7x3
  · exact b19_C7x4
  · exact b19_C7x5
  · exact b19_C7x6
  · exact b19_C7x7
  · exact b19_C7x8
  · exact b19_C7x9
  · exact b19_C7x10
  · exact b19_C7x11
  · exact b19_C7x12
  · exact b19_C7x13
  · exact b19_C7x14
  · exact b19_C7x15
  · exact b19_C7x16
  · exact b19_C7x17
  · exact b19_C7x18
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x0 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x1 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x2 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x3 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x4 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x5 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x6 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x7 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x8 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x9 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x10 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x11 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x12 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x13 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x14 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x15 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x16 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x17 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x18 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (18*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x19 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (19*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x20 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (20*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x21 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (21*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x22 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (22*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x23 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (23*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x24 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (24*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x25 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (25*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x26 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (26*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x27 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (27*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x28 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (28*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x29 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (29*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x30 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (30*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x31 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (31*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x32 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (32*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x33 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (33*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x34 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (34*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x35 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (35*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x36 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (36*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x37 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (37*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x38 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (38*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x39 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (39*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x40 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (40*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x41 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (41*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x42 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (42*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x43 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (43*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x44 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (44*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x45 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (45*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x46 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (46*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x47 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (47*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x48 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (48*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x49 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (49*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C8x50 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (50*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19_I8 : LevelN false b19_T 8 b19_D8 := levelStep b19_B b19_W b19_I7 (chunks 16 b19_D8 51 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C8x0
  · exact b19_C8x1
  · exact b19_C8x2
  · exact b19_C8x3
  · exact b19_C8x4
  · exact b19_C8x5
  · exact b19_C8x6
  · exact b19_C8x7
  · exact b19_C8x8
  · exact b19_C8x9
  · exact b19_C8x10
  · exact b19_C8x11
  · exact b19_C8x12
  · exact b19_C8x13
  · exact b19_C8x14
  · exact b19_C8x15
  · exact b19_C8x16
  · exact b19_C8x17
  · exact b19_C8x18
  · exact b19_C8x19
  · exact b19_C8x20
  · exact b19_C8x21
  · exact b19_C8x22
  · exact b19_C8x23
  · exact b19_C8x24
  · exact b19_C8x25
  · exact b19_C8x26
  · exact b19_C8x27
  · exact b19_C8x28
  · exact b19_C8x29
  · exact b19_C8x30
  · exact b19_C8x31
  · exact b19_C8x32
  · exact b19_C8x33
  · exact b19_C8x34
  · exact b19_C8x35
  · exact b19_C8x36
  · exact b19_C8x37
  · exact b19_C8x38
  · exact b19_C8x39
  · exact b19_C8x40
  · exact b19_C8x41
  · exact b19_C8x42
  · exact b19_C8x43
  · exact b19_C8x44
  · exact b19_C8x45
  · exact b19_C8x46
  · exact b19_C8x47
  · exact b19_C8x48
  · exact b19_C8x49
  · exact b19_C8x50
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x0 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x1 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x2 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x3 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x4 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x5 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x6 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x7 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x8 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x9 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x10 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x11 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x12 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x13 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x14 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x15 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x16 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x17 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x18 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (18*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x19 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (19*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x20 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (20*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x21 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (21*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C9x22 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (22*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19_I9 : LevelN false b19_T 9 b19_D9 := levelStep b19_B b19_W b19_I8 (chunks 16 b19_D9 23 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C9x0
  · exact b19_C9x1
  · exact b19_C9x2
  · exact b19_C9x3
  · exact b19_C9x4
  · exact b19_C9x5
  · exact b19_C9x6
  · exact b19_C9x7
  · exact b19_C9x8
  · exact b19_C9x9
  · exact b19_C9x10
  · exact b19_C9x11
  · exact b19_C9x12
  · exact b19_C9x13
  · exact b19_C9x14
  · exact b19_C9x15
  · exact b19_C9x16
  · exact b19_C9x17
  · exact b19_C9x18
  · exact b19_C9x19
  · exact b19_C9x20
  · exact b19_C9x21
  · exact b19_C9x22
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C10x0 : levelOK false b19_T b19_t 9 (b19_D9.map Prod.fst) ((b19_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C10x1 : levelOK false b19_T b19_t 9 (b19_D9.map Prod.fst) ((b19_D10.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19_I10 : LevelN false b19_T 10 b19_D10 := levelStep b19_B b19_W b19_I9 (chunks 16 b19_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C10x0
  · exact b19_C10x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C11x0 : levelOK false b19_T b19_t 10 (b19_D10.map Prod.fst) ((b19_D11.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19_I11 : LevelN false b19_T 11 b19_D11 := levelStep b19_B b19_W b19_I10 (chunks 16 b19_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C11x0
  ))
theorem b19_L : LowN false b19_R b19_T 12 := lowSearch b19_B b19_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b19_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b19_T
theorem graph_proper : proper graph := (baseOK_ok b19_B).prop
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
  have b := baseOK_ok b19_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b19_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b19_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (443116697771787067320214156989658999 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.and, [15, 8]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.not, [18]⟩]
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
  exact excludes b19_L k (lt_of_le_of_lt (hk.trans le) small) run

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
    exact excludes b16_L k (lt_of_le_of_lt hk small) run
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

end PEqualNP.Outside.V_meta_96844__k13

theorem PEqualNP.Outside.V_meta_96844__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (443116697771787067320214156989658999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (443116697771787067320214156989658999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_96844__k13.wg, 19⟩, PEqualNP.Outside.V_meta_96844__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_96844__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_96844__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
