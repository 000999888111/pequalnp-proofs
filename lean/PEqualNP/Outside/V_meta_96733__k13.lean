import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96733__k13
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
  bif Nat.blt i 251 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 310 then (match t.seps[i-251]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 331 then (match t.kws[i-310]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-331]? with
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
      cases h1 : Nat.blt i 251
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 310
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 331
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-331]? with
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
            cases hg : t.kws[i-310]? with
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
          cases hg : t.seps[i-251]? with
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
def w148 : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def w149 : Nat := 0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w150 : Nat := 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w151 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w152 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w153 : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def w154 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w155 : Nat := 0x55550000555500005555000055550000
def w156 : Nat := 0xffffccccffffccccffffccccffffcccc
def w157 : Nat := 0x33330000333300003333000033330000
def w158 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w159 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w160 : Nat := 0x70707070707070707070707070707070
def w161 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w162 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w163 : Nat := 0xecececececececececececececececec
def w164 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w165 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w166 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def w167 : Nat := 0xcccc8888cccc8888cccc8888cccc8888
def w168 : Nat := 0x33332222333322223333222233332222
def w169 : Nat := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w170 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w171 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w172 : Nat := 0x54545454545454545454545454545454
def w173 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00
def w174 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w175 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w176 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w177 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w178 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w179 : Nat := 0xf030f030f030f030f030f030f030f030
def w180 : Nat := 0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w181 : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w182 : Nat := 0xffff3300ffff3300ffff3300ffff3300
def w183 : Nat := 0xccff0000ccff0000ccff0000ccff0000
def w184 : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w185 : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w186 : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w187 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w188 : Nat := 0x55554444555544445555444455554444
def w189 : Nat := 0xfffff000fffff000fffff000fffff000
def w190 : Nat := 0xfff00000fff00000fff00000fff0000
def w191 : Nat := 0xaaaafafaaaaafafaaaaafafaaaaafafa
def w192 : Nat := 0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w193 : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def w194 : Nat := 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w195 : Nat := 0xafafaaaaafafaaaaafafaaaaafafaaaa
def w196 : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w197 : Nat := 0xff0fff00ff0fff00ff0fff00ff0fff00
def w198 : Nat := 0xf000ff00f000ff00f000ff00f000ff00
def w199 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w200 : Nat := 0x55aa55aa55aa55aa55aa55aa55aa55aa
def w201 : Nat := 0x5555aaaa5555aaaa5555aaaa5555aaaa
def w202 : Nat := 0x33cc33cc33cc33cc33cc33cc33cc33cc
def w203 : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w204 : Nat := 0xffffffffffffffff0000000000000000
def w205 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w206 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w207 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def w208 : Nat := 0xff00ff00ff00ff000000000000000000
def w209 : Nat := 0xa000a000a000a000a000a000a000a000
def w210 : Nat := 0x5f005f005f005f005f005f005f005f00
def w211 : Nat := 0xa0a0a0a0a0a0a0a00000000000000000
def w212 : Nat := 0x5f5f5f5f5f5f5f5f0000000000000000
def w213 : Nat := 0xaa00aa00aa00aa000000000000000000
def w214 : Nat := 0x55ff55ff55ff55ff0000000000000000
def w215 : Nat := 0x5050505050505050f0f0f0f0f0f0f0f0
def w216 : Nat := 0x5500550055005500ff00ff00ff00ff00
def w217 : Nat := 0xf000f000f000f0000000000000000000
def w218 : Nat := 0xfff0fff0fff0fff0000000000000000
def w219 : Nat := 0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa
def w220 : Nat := 0xa0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa
def w221 : Nat := 0xf000f000f000f00ff00ff00ff00ff00
def w222 : Nat := 0xaa00aa00aa00aaaaaaaaaaaaaaaaaa
def w223 : Nat := 0xf000f000f000f0f0f0f0f0f0f0f0f0
def w224 : Nat := 0x5fff5fff5fff5fff0000000000000000
def w225 : Nat := 0xffffffffffffffffa000a000a000a000
def w226 : Nat := 0x5f005f005f005f00ff00ff00ff00ff00
def w227 : Nat := 0x50f050f050f050f0f0f0f0f0f0f0f0f0
def w228 : Nat := 0xa000a000a000a000f0f0f0f0f0f0f0f0
def w229 : Nat := 0xa000a000a000a00aa00aa00aa00aa00
def w230 : Nat := 0xaf00af00af00af000f000f000f000f00
def w231 : Nat := 0xaaa0aaa0aaa0aaaaaaaaaaaaaaaaaaa
def w232 : Nat := 0xa000a000a000a000aaaaaaaaaaaaaaaa
def w233 : Nat := 0xf500f500f500f5005500550055005500
def w234 : Nat := 0xf050f050f050f0505050505050505050
def w235 : Nat := 0xaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0a
def w236 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w237 : Nat := 0xcccccccc00000000cccccccc00000000
def w238 : Nat := 0xff00ff0000000000ff00ff0000000000
def w239 : Nat := 0xffff000000000000ffff000000000000
def w240 : Nat := 0xa0a00000a0a00000a0a00000a0a00000
def w241 : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def w242 : Nat := 0xaa00aa0000000000aa00aa0000000000
def w243 : Nat := 0xaaaa000000000000aaaa000000000000
def w244 : Nat := 0xf0000000f0000000f0000000f0000000
def w245 : Nat := 0xf000f00000000000f000f00000000000
def w246 : Nat := 0xf0f0000000000000f0f0000000000000
def w247 : Nat := 0xff00000000000000ff00000000000000
def w248 : Nat := 0xfcccfcccf000f000fcccfcccf000f000
def w249 : Nat := 0xffffffffffffffffaaaaaaaaaaaaaaaa
def w250 : Nat := 0xfffffffffffffffff0f0f0f0f0f0f0f0
def w251 : Nat := 0xffffffffffffffffff00ff00ff00ff00
def w252 : Nat := 0xffff0000ffff00000000000000000000
def w253 : Nat := 0xffffffffffffffffffff0000ffff0000
def w254 : Nat := 0xffffffff000000000000000000000000
def w255 : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w256 : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w257 : Nat := 0xffffffffffffffffa0a0a0a0a0a0a0a0
def w258 : Nat := 0xfafa0000fafa0000fafa0000fafa0000
def w259 : Nat := 0xfafafafa00000000fafafafa00000000
def w260 : Nat := 0xfafafafafafafafa0000000000000000
def w261 : Nat := 0xffffffffffffffffaa00aa00aa00aa00
def w262 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w263 : Nat := 0xffaaffaa00000000ffaaffaa00000000
def w264 : Nat := 0xffaaffaaffaaffaa0000000000000000
def w265 : Nat := 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w266 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w267 : Nat := 0xffffaaaaffffaaaa0000000000000000
def w268 : Nat := 0xaaaaaaaa000000000000000000000000
def w269 : Nat := 0xfafafafafafafafaf0f0f0f0f0f0f0f0
def w270 : Nat := 0xffaaffaaffaaffaaff00ff00ff00ff00
def w271 : Nat := 0xaaaa0000aaaa00000000000000000000
def w272 : Nat := 0xffffaaaaffffaaaaffff0000ffff0000
def w273 : Nat := 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
def w274 : Nat := 0xff00ff00ff00ff00aa00aa00aa00aa00
def w275 : Nat := 0xffff0000ffff0000aaaa0000aaaa0000
def w276 : Nat := 0xfffffffffffffffff000f000f000f000
def w277 : Nat := 0xfff00000fff00000fff00000fff00000
def w278 : Nat := 0xfff0fff000000000fff0fff000000000
def w279 : Nat := 0xfff0fff0fff0fff00000000000000000
def w280 : Nat := 0xfcfcccccfcfcccccfcfcccccfcfccccc
def w281 : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w282 : Nat := 0xff00f000ff00f000ff00f000ff00f000
def w283 : Nat := 0xfffff0f000000000fffff0f000000000
def w284 : Nat := 0xfffff0f0fffff0f00000000000000000
def w285 : Nat := 0xf0f0f0f0000000000000000000000000
def w286 : Nat := 0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w287 : Nat := 0xfff0fff0ff00ff00fff0fff0ff00ff00
def w288 : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def w289 : Nat := 0xfffffffffffffffff0f0f0f000000000
def w290 : Nat := 0xfafafafafafafafaaaaaaaaaaaaaaaaa
def w291 : Nat := 0xfff0fff0fff0fff0ff00ff00ff00ff00
def w292 : Nat := 0xfffff0f0fffff0f0ffff0000ffff0000
def w293 : Nat := 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
def w294 : Nat := 0xff00ff00ff00ff00f000f000f000f000
def w295 : Nat := 0xffff0000ffff0000f0f00000f0f00000
def w296 : Nat := 0xffffffff00000000f0f0f0f000000000
def w297 : Nat := 0xffffff0000000000ffffff0000000000
def w298 : Nat := 0xffffff00ffffff000000000000000000
def w299 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w300 : Nat := 0xff00ff00000000000000000000000000
def w301 : Nat := 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa
def w302 : Nat := 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0
def w303 : Nat := 0xff000000ff0000000000000000000000
def w304 : Nat := 0xffffff00ffffff00ffff0000ffff0000
def w305 : Nat := 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00
def w306 : Nat := 0xf0f0f0f0f0f0f0f0f000f000f000f000
def w307 : Nat := 0xffffffff00000000ff00ff0000000000
def w308 : Nat := 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000
def w309 : Nat := 0xf0f0f0f0f0f0f0f0f0f00000f0f00000
def w310 : Nat := 0xff00ff00ff00ff00ff000000ff000000
def w311 : Nat := 0xffffffff00000000ffff000000000000
def w312 : Nat := 0xa000a000a000a0000000000000000000
def w313 : Nat := 0xffa0ffa000000000ffa0ffa000000000
def w314 : Nat := 0xffa0ffa0ffa0ffa00000000000000000
def w315 : Nat := 0xffa0ffa0ffa0ffa0ff00ff00ff00ff00
def w316 : Nat := 0xffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0
def w317 : Nat := 0xffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0
def w318 : Nat := 0xa0a0a0a0a0a0a0a0a000a000a000a000
def w319 : Nat := 0xa0a0a0a0a0a0a0a0a0a00000a0a00000
def w320 : Nat := 0xfa00fa00fa00fa000000000000000000
def w321 : Nat := 0xfffffffffffffffffa00fa00fa00fa00
def w322 : Nat := 0xfffafffafffafffaff00ff00ff00ff00
def w323 : Nat := 0xfafafafafafafafafa00fa00fa00fa00
def w324 : Nat := 0xfaf00000faf00000faf00000faf00000
def w325 : Nat := 0xfaf0faf000000000faf0faf000000000
def w326 : Nat := 0xfaf0faf0faf0faf00000000000000000
def w327 : Nat := 0xfaf0aa00faf0aa00faf0aa00faf0aa00
def w328 : Nat := 0xaa00a000aa00a000aa00a000aa00a000
def w329 : Nat := 0xfaf0faf0aa00aa00faf0faf0aa00aa00
def w330 : Nat := 0xfaf0faf0faf0faf0aa00aa00aa00aa00
def w331 : Nat := 0xaa00aa00aa00aa00a000a000a000a000
def w332 : Nat := 0xaa00aa00aa00aa00aa000000aa000000
def w333 : Nat := 0xf0a0f0a000000000f0a0f0a000000000
def w334 : Nat := 0xf0a0f0a0f0a0f0a00000000000000000
def w335 : Nat := 0xf0a00000f0a00000f0a00000f0a00000
def w336 : Nat := 0xfffffffffffffffff0a0f0a0f0a0f0a0
def w337 : Nat := 0xffaaffaaffaaffaaf0a0f0a0f0a0f0a0
def w338 : Nat := 0xfffafffafffafffaf0f0f0f0f0f0f0f0
def w339 : Nat := 0xffaa0000ffaa00000000000000000000
def w340 : Nat := 0xffaaff00aaaa0000ffaaff00aaaa0000
def w341 : Nat := 0xffaaff00ffaaff00aaaa0000aaaa0000
def w342 : Nat := 0xf000a000f000a000f000a000f000a000
def w343 : Nat := 0xf0f0a0a0f0f0a0a00000000000000000
def w344 : Nat := 0xff00aa00ff00aa000000000000000000
def w345 : Nat := 0xfa00fa00fa00fa00f000f000f000f000
def w346 : Nat := 0xfafa0000fafa0000f0f00000f0f00000
def w347 : Nat := 0xfafafafa00000000f0f0f0f000000000
def w348 : Nat := 0xf0a0f0a0f0a0f0a0f000f000f000f000
def w349 : Nat := 0xffaaffaa00000000ff00ff0000000000
def w350 : Nat := 0xfaaafaaafaaafaaaf000f000f000f000
def w351 : Nat := 0xaaa0aaa0aaa0aaa00000000000000000
def w352 : Nat := 0xfafaaaaafafaaaaaf0f00000f0f00000
def w353 : Nat := 0xaaaaa0a0aaaaa0a00000000000000000
def w354 : Nat := 0xfafafafaaaaaaaaaf0f0f0f000000000
def w355 : Nat := 0xaaaaaa00aaaaaa000000000000000000
def w356 : Nat := 0xffaaffaaaaaaaaaaff00ff0000000000
def w357 : Nat := 0xf000f000f000f000a000a000a000a000
def w358 : Nat := 0xfff0fff0fff0fff0aaa0aaa0aaa0aaa0
def w359 : Nat := 0xfaaafaaa00000000faaafaaa00000000
def w360 : Nat := 0xfaaafaaafaaafaaa0000000000000000
def w361 : Nat := 0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaa
def w362 : Nat := 0xfcccfcccccccccccfcccfccccccccccc
def w363 : Nat := 0xfffff000ffff0000fffff000ffff0000
def w364 : Nat := 0xfffffffffffffffff000f00000000000
def w365 : Nat := 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaa
def w366 : Nat := 0xffffffff00000000f000f00000000000
def w367 : Nat := 0xf000f000f000f000f0000000f0000000
def w368 : Nat := 0xfffafffaaaaaaaaafffafffaaaaaaaaa
def w369 : Nat := 0xfffafffafffafffaaaaaaaaaaaaaaaaa
def w370 : Nat := 0xa8a88888a8a88888a8a88888a8a88888
def w371 : Nat := 0xfefeeeeefefeeeeefefeeeeefefeeeee
def w372 : Nat := 0xfc00cc00fc00cc00fc00cc00fc00cc00
def w373 : Nat := 0xfffcffccfffcffccfffcffccfffcffcc
def w374 : Nat := 0xfcfccccc00000000fcfccccc00000000
def w375 : Nat := 0xfcfcccccfcfccccc0000000000000000
def w376 : Nat := 0xfffffffffffffffffcfcccccfcfccccc
def w377 : Nat := 0xfff0ff00f0f00000fff0ff00f0f00000
def w378 : Nat := 0xfff0ff00fff0ff00f0f00000f0f00000
def w379 : Nat := 0xff00f000ff00f0000000000000000000
def w380 : Nat := 0xfcfcfcfccccccccccccccccccccccccc
def w381 : Nat := 0xfff0fff0ff00ff00f0f0f0f000000000
def w382 : Nat := 0xfa00fa00aa00aa00fa00fa00aa00aa00
def w383 : Nat := 0xfafafafaaaaaaaaa0000000000000000
def w384 : Nat := 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00
def w385 : Nat := 0xfff0fff0ff00ff000000000000000000
def w386 : Nat := 0xaaaaa0a0aaaa0000aaaaa0a0aaaa0000
def w387 : Nat := 0xff00f000ff000000ff00f000ff000000
def w388 : Nat := 0xfffff0f0ffff0000ffff0000ffff0000
def w389 : Nat := 0xaaaaaaaaaaaaaaaaa0a0a0a000000000
def w390 : Nat := 0xff00ff00ff00ff00f000f00000000000
def w391 : Nat := 0xf0f0f0f000000000f000f00000000000
def w392 : Nat := 0xfff0fff000000000ff00ff0000000000
def w393 : Nat := 0xf0f0f000f0f0f0000000000000000000
def w394 : Nat := 0xfff0fff0f0f0f0f0ff00ff0000000000
def w395 : Nat := 0xffaaffaaffaaffaafaaafaaafaaafaaa
def w396 : Nat := 0xf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0
def w397 : Nat := 0xffaa0000ffaa0000aaaa0000aaaa0000
def w398 : Nat := 0xfff00000fff00000f0f00000f0f00000
def w399 : Nat := 0xfff0fff000000000f0f0f0f000000000
def w400 : Nat := 0xffccccccffcccccccccccccccccccccc
def w401 : Nat := 0xffffffff00000000fa00fa0000000000
def w402 : Nat := 0xfffafffa00000000ff00ff0000000000
def w403 : Nat := 0xfcecccccfcecccccfcecccccfceccccc
def w404 : Nat := 0xffff0000ffff0000f0a00000f0a00000
def w405 : Nat := 0xfca8cc88fca8cc88fca8cc88fca8cc88
def w406 : Nat := 0xfffa0000fffa0000f0f00000f0f00000
def w407 : Nat := 0xfcfcccccfcfccccca8a88888a8a88888
def w408 : Nat := 0xffa8ff88ffa8ff88ffa8ff88ffa8ff88
def w409 : Nat := 0xffffffffffffffffa8a88888a8a88888
def w410 : Nat := 0xfefeeeeefefeeeee0000000000000000
def w411 : Nat := 0xfffffffffffffffffcfccccc00000000
def w412 : Nat := 0xaaaaaaaaaaaaaaaaa8a88888a8a88888
def w413 : Nat := 0xf000f000f000f000f000f00000000000
def w414 : Nat := 0xfffcccccfffcccccfcfcccccfcfccccc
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
def b0_P : List Nat := [251,252,253,254,255,256,257,258,331,259,260,261,263,262,264,265]
noncomputable def b0_D5 : List StD := ([
([w0,w1,w2,w3],0x105671a190347181903456190127181901256190123419)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D4 : List StD := ([
([w4,w0,w1,w2,w3],0x105607180560271805602419071b0560301),
([w0,w1,w5,w2,w3],0x1056071a056037180356040171801560201319),
([w6,w0,w1,w2,w3],0x1056071805601718015601419071805190302),
([w7,w0,w1,w2,w3],0x10560371803560271805603219071805190401),
([w8,w0,w1,w2,w3],0x1071a0340340271802619034071c0503401),
([w0,w1,w2,w9,w3],0x107180571a060340340340171802015190134),
([w10,w0,w1,w2,w3],0x1071a03403401718016190134071805031902),
([w11,w0,w1,w2,w3],0x10571a0340340271805219034071a06031901),
([w12,w0,w1,w2,w3],0x105603403401181e01560134070519031902),
([w0,w1,w2,w3,w13],0x101805190560319034034010271e056034),
([w14,w0,w1,w2,w3],0x10560340340218190560340705603401),
([w15,w0,w1,w2,w3],0x1056034034017190156013401805603402),
([w0,w16,w1,w2,w3],0x1071a071804619071d0503012012012012),
([w0,w1,w2,w17,w3],0x107180571a06037180403519012012012012),
([w18,w0,w1,w2,w3],0x1071a0371803619012012012071805040119),
([w19,w0,w1,w2,w3],0x10571a071805419012012012071a06030119),
([w0,w20,w1,w2,w3],0x10560371f03560180519040120120120119),
([w0,w1,w2,w3,w21],0x10705190560304181f0560119012012012),
([w22,w0,w1,w2,w3],0x10560741905601201201201805603012),
([w23,w0,w1,w2,w3],0x105603181903560120120120705604012),
([w0,w1,w24,w2,w3],0x10572801a0603403403190120120119012),
([w0,w1,w2,w3,w25],0x10705061a2803190340340119012012012),
([w26,w0,w1,w2,w3],0x10761903403401201201201a05034012),
([w27,w0,w1,w2,w3],0x1051a190340340120120120706034012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D3 : List StD := ([
([w4,w5,w2,w3],0x10560271a0560171b0156019),
([w0,w1,w28,w3],0x10560340340171801560134),
([w0,w1,w29,w3],0x105607180354012012012),
([w6,w7,w2,w3],0x1056014014032032019),
([w0,w1,w30,w3],0x1056037180356012012012),
([w0,w31,w1,w3],0x1034056034027180340152),
([w8,w1,w9,w3],0x1027180340340171c0190134),
([w0,w32,w2,w3],0x10560340340171801560134),
([w0,w33,w2,w3],0x1071a034034012012012),
([w10,w11,w1,w3],0x10340160160520352019),
([w0,w34,w2,w3],0x10571a034034012012012),
([w35,w0,w2,w3],0x1056027180560340340132),
([w0,w36,w2,w3],0x105603403401181b01560134),
([w37,w0,w2,w3],0x1056012012034034012),
([w0,w1,w38,w3],0x105603403401181c01560134),
([w39,w0,w1,w3],0x1034012012056034012),
([w0,w40,w2,w3],0x10560340340271a0560132),
([w41,w0,w2,w3],0x1056012012034034012),
([w0,w1,w42,w3],0x1056034034027180152034),
([w43,w0,w1,w3],0x1034012012056034012),
([w14,w15,w1,w2],0x103405603401701701e),
([w0,w16,w17,w3],0x107180371d019012012012),
([w44,w1,w2,w3],0x1056037180356012012012),
([w45,w1,w2,w3],0x1071a034034012012012),
([w18,w19,w0,w3],0x101203601360540154019),
([w46,w1,w2,w3],0x10571a034034012012012),
([w47,w1,w2,w3],0x10560718056012012012),
([w1,w48,w2,w3],0x10560120120371b0356012),
([w49,w1,w2,w3],0x1056034034012012012),
([w0,w1,w50,w3],0x10560371d0356012012012),
([w51,w0,w1,w3],0x1034012012056034012),
([w52,w1,w2,w3],0x105604181a056012012012),
([w53,w1,w2,w3],0x1056034034012012012),
([w0,w1,w54,w3],0x105607180354012012012),
([w55,w0,w1,w3],0x1034012012056034012),
([w22,w23,w0,w2],0x1012056012031801201f),
([w1,w2,w56,w3],0x10120571c012034012034),
([w57,w1,w2,w3],0x1056034034012012012),
([w0,w2,w58,w3],0x10340571d034012012012),
([w59,w0,w2,w3],0x1056012012034034012),
([w60,w1,w2,w3],0x10181a034034012012012),
([w61,w1,w2,w3],0x1056034034012012012),
([w0,w62,w2,w3],0x1071a034034012012012),
([w63,w0,w2,w3],0x1056012012034034012),
([w26,w27,w0,w1],0x1012034012034012028)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
noncomputable def b0_D2 : List StD := ([
([w64,w2,w3],0x1056012012),
([w65,w1,w3],0x1034012012),
([w66,w0,w3],0x10120340134)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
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
def b1_P : List Nat := [251,252,253,254,255,256]
noncomputable def b1_D3 : List StD := ([
([w0,w1,w2],0x1034560125601234)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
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
def b2_P : List Nat := [255,251,253,259,252,254,257,331,0,256,261,260,262,258,264,267,266,1,263,265,11,19,21,22,24,10,269,18,20,23,25,2,3,6,7,4,5,8,9,12,13,14,15,16,17,268,270,271,272,273,274,275,26]
noncomputable def b2_D7 : List StD := ([
([w0,w1,w2,w3,w67],0x101c71b1d1802a1402a14036191c180361971802a14025191e180251971802a11a0251936)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
noncomputable def b2_D6 : List StD := ([
([w12,w0,w1,w2,w3,w67],0x101c1d7180481404814019360193604819401951e18019718048191a0193601c2b180190142a4801936021918),
([w14,w0,w1,w2,w3,w67],0x101c1d7180491404914019360193604919401921e18019718049191a01923601c1e180190142a49019318051918),
([w68,w0,w1,w2,w3,w67],0x101b71e1d04c1404c14019360193604c1940191e18019271804c191a01923601901b1f180142a4c019318051918),
([w69,w0,w1,w2,w3,w67],0x101b71e1d04d1404d14019360193604d1940191e18019571804d191a0193601901b7180142a4d01936021918),
([w0,w20,w1,w2,w3,w67],0x101c1d71804a1404a140191c61801971804a19401c2c1801904a14031918019250192501921a4a0192501925),
([w22,w0,w1,w2,w3,w67],0x101c1d71804b1404b1401931c1801971804b194019250192504b191a0192501c1e18019011a2a4b061918019218),
([w0,w70,w1,w2,w3,w67],0x101b71c1d04e1404e140191c18019371804e19401901b291804e11a061918019250192501921a4e01925019218),
([w71,w0,w1,w2,w3,w67],0x101b71c1d04f1404f140191c18019671804f194019250192504f191a0192501901b7180142a4f03191801925),
([w0,w1,w2,w72,w3,w67],0x101b1c281801d18071803a1403a1403a1180361c1e0361b1803191803a140251c1e0251b180219180211a3a02536),
([w0,w1,w2,w3,w67,w73],0x101c1801b18071d281802d11802d1402d140319180361d2c03672902d140219180251d2b02571f0211a2d02536),
([w74,w0,w1,w2,w3,w67],0x101c71805814058140361c1e036729058140251c1e02571f05811a0253601d1801b180142a5803619180251918),
([w75,w0,w1,w2,w3,w67],0x101b1d1805914059140361d2c0361b18059140251d2b0251b1805911a0253601c1807180142a5903619180251918)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
noncomputable def b2_D5 : List StD := ([
([w14,w12,w1,w2,w3,w67],0x101c1d0140140360360314021c2b01902140236051c1e0190140351902a),
([w76,w0,w1,w2,w3,w67],0x101b701401403603603140250250211a02502b01f012a18031918018),
([w0,w1,w2,w3,w67,w77],0x101c01b719072b28012a18014014031918036036031402518052b180571f011a036),
([w78,w0,w1,w2,w3,w67],0x101c1d0140140360360314051c1e0571f011a03602b01b01403602),
([w79,w0,w1,w2,w3,w67],0x101b701401403603603140250250211a02501c01b7014036025),
([w12,w68,w1,w2,w3,w67],0x101e1d014014036036031401c0571801403519021e1801b0214023602518),
([w12,w0,w1,w2,w72,w67],0x101d01401748036037290314051c1e05719011a03601b1c2801b71901403602),
([w75,w12,w0,w1,w2,w67],0x10140360314051d2b011a03601b1d2b0140360201c0140360571901f),
([w14,w0,w80,w2,w3,w67],0x101c1d0140140360190314021c1e01970211a023601c1e01f01401905),
([w0,w80,w2,w3,w67],0x101c1d71805a1405a140361c1e01905a14019250192501921a5a01925),
([w81,w0,w1,w2,w3,w67],0x101b70140140360360314021e2b021b70211a023601c01f01403191805),
([w0,w1,w2,w3,w67,w82],0x101e01b71901c71801401401403603603603140250250250211a025),
([w83,w0,w1,w2,w3,w67],0x101e1d01401403603603140250250211a02501c01b012a18031918018),
([w0,w1,w2,w3,w84,w67],0x101e01b701b7014011a0140360360360314021c1802518021b70211a0236),
([w69,w14,w1,w2,w3,w67],0x101e1d0140140360360314051e1801b0140351901c027180214023602518),
([w14,w0,w1,w2,w72,w67],0x101d01401749036037290314021c1e027190211a023601b1c1e01f014031b1805),
([w14,w75,w0,w1,w2,w67],0x10140360314021d2b0211a023601c0140360271901b1d18014031b180501b719),
([w69,w68,w1,w2,w3,w67],0x101b7014014036036031401901b1f01403519019021b70214023602a),
([w85,w68,w0,w2,w3,w67],0x101b70140140191e021b70211a01c01b1f0140501903603140236019),
([w85,w0,w2,w3,w67],0x101b71c1d05b1405b14019250192505b191a0190361b703145b01925),
([w0,w1,w2,w3,w86,w67],0x101c1e1d01e1d01b014011a0140360360360314021e2b02518021f180211a0236),
([w87,w0,w1,w2,w3,w67],0x101c1d01401403603603140250250211a02501c1d01b014036025),
([w0,w1,w2,w3,w88,w67],0x101c1e1d01b1e1d0701401401403603603603140250250250211a025),
([w0,w1,w2,w89,w3,w67],0x101b1c1d01c1d07014014012a180360360319180314051c1e01b51802518011a036),
([w22,w0,w20,w2,w3,w67],0x101c1d014014031c2c01903140250250211a02501c1e019011a02a02619),
([w0,w90,w1,w2,w3,w67],0x101b7014014036036031402c029012a180180250250211a025021918),
([w0,w1,w2,w3,w67,w91],0x101c01b719072c5e012a1801401403618062c18067290140219180250250211a025),
([w92,w0,w1,w2,w3,w67],0x101c1d01401401c1e067290140250250211a02502c01b01403025),
([w93,w0,w1,w2,w3,w67],0x101b701401403603603140250250211a02501c01b7014036025),
([w0,w20,w70,w2,w3,w67],0x101c1d01401401e06718011a031c1801b0314036180250250211a02619025),
([w0,w20,w1,w2,w72,w67],0x101d0140174a01c1e0671901401b1c5e01b719014030250271f0211a025025),
([w75,w0,w20,w1,w2,w67],0x1014061d2c01401b1d2c014030250211a02502501c01406719029025),
([w22,w94,w1,w2,w3,w67],0x101c1d014014031c1e019703140250190211a02501c1e029011a06019),
([w94,w1,w2,w3,w67],0x101c1d71805c1405c14019360193605c1940251c1e0190211a5c01936),
([w95,w0,w1,w2,w3,w67],0x101b7014014031c2c031b703140250250211a02501e029011a06021918),
([w0,w1,w2,w3,w67,w96],0x101c01b71901e71801401401403603603603140250250250211a025),
([w97,w0,w1,w2,w3,w67],0x101c1d01401403603603140250250211a02501e01b012a18018021918),
([w0,w1,w2,w3,w98,w67],0x101c01b701b7014014014031e1803618031b703140250250250211a025),
([w71,w22,w0,w2,w3,w67],0x101c1d0140140250250211a01c61801b011a0261901e03718031402503618),
([w22,w0,w1,w2,w72,w67],0x101d0140174b031c1e0371903140250271f0211a02501b1c1e029011a06021b18),
([w22,w75,w0,w1,w2,w67],0x1014031d2c03140250211a02501c0140371902501b1d18011a06021b1801b719),
([w99,w70,w1,w2,w3,w67],0x101b70140140191c031b7031401e01b29011a060190250211a025019),
([w99,w1,w2,w3,w67],0x101b71c1d05d1405d14019360193605d1940190251b70211a5d01936),
([w71,w0,w70,w2,w3,w67],0x101b701401401901b29011a0250250211a02619019031b7031402a025),
([w0,w1,w2,w3,w100,w67],0x101c1d01c1d01b014014014031c2c0361803291803140250250250211a025),
([w101,w0,w1,w2,w3,w67],0x101c1d01401403603603140250250211a02501c1d01b014036025),
([w0,w1,w2,w3,w102,w67],0x101c1d01b1c1d0701401401403603603603140250250250211a025),
([w0,w1,w2,w103,w3,w67],0x101b1c1d01c1d07014014012a1801c1e01b618036180140250250219180211a025),
([w1,w2,w72,w3,w104,w67],0x102501b1c2802502b01801f0140211a014013c180360250360319180314),
([w105,w0,w1,w2,w3,w67],0x101b7014014036036031401c1e01b7011a03601c1e01b7011a03602),
([w105,w1,w2,w72,w3,w67],0x101b1c2801d07014014012e18036036031803140250250190211a025),
([w105,w1,w2,w3,w67],0x101b71c1d02e1402e140361c1e0361b702e140251c1e0251b702e11a02536),
([w0,w2,w72,w3,w106,w67],0x103601b1c2803602c0180290140314014013d180250250250219180211a),
([w107,w0,w1,w2,w3,w67],0x101b701401401c1e01b70140250250211a02501c1e01b701403025),
([w107,w0,w2,w72,w3,w67],0x101b1c2801d07014014012f1802502502180211a0360360190314025),
([w107,w0,w2,w3,w67],0x101b71c1d02f1402f140251c1e0251b702f11a0361c1e0361b702f1402536),
([w108,w0,w1,w72,w3,w67],0x101b1c2801d070360360318025025021802503a103a402a03140211a),
([w108,w0,w1,w3,w67],0x101b71c1d0361c1e0361b70251c1e0251b70253603a11d03a470314180211a18),
([w74,w0,w1,w2,w72,w67],0x10180140173b0360372903140250271f0211a02502802a014036025),
([w74,w0,w1,w2,w3,w67],0x101c71801401403603603140250250211a02501d01b014036025),
([w75,w0,w1,w2,w72,w3],0x1018014011d5f036031d2c0314025021d2b0211a02502802a014036025),
([w75,w0,w1,w2,w3,w67],0x101b1d1801401403603603140250250211a02501c07014036025),
([w0,w1,w2,w72,w3,w73],0x101b01807011c18014011d5f031c1e036031d2c0314021c1e025021d2b0211a025),
([w0,w1,w2,w72,w67,w73],0x101c01801d011b180140173b031b18036037290314021b180250271f0211a025),
([w109,w0,w1,w2,w3,w67],0x101e1d014014036036031401e2b071f011a03601c1e2b01b71f011a03602),
([w109,w1,w2,w3,w67,w73],0x101e018071d28013818014014031803603603140190250250211a025),
([w109,w1,w2,w3,w67],0x101e1d71803814038140361e1d036729038140251e2b02571f03811a02536),
([w110,w1,w2,w3,w67,w73],0x101c01b071d28013e1801401403191803603603140180250250211a025),
([w0,w111,w1,w2,w3,w67],0x101c1d01401401c2c072901401c2c01b729014030250250211a025025),
([w0,w111,w2,w3,w67,w73],0x101c018071d28013918014014019036036031402180250250211a025),
([w0,w111,w2,w3,w67],0x101c1d71803914039140361c2c036729039140251c1d02571f03911a02536),
([w112,w0,w2,w3,w67,w73],0x101e01b071d28013f180140140219180250250211a0180360360314025),
([w0,w1,w113,w3,w67,w73],0x1018018071d2802a02d402d10318036036031402180250250211a025),
([w0,w1,w113,w3,w67],0x1071d281802d41d02d170361d2c0367290314180251d2b02571f0211a1802536),
([w74,w0,w1,w2,w3,w73],0x1018011c18014031c1e0360314021c1e0250211a02502a028014036025),
([w75,w0,w1,w2,w67,w73],0x1018011b18014031b180360314021b180250211a02502a028014036025),
([w114,w0,w1,w2,w3,w67],0x101c1d0140140360360314021c1e0271f0211a023601c1e01b71f01403191805),
([w0,w115,w1,w2,w3,w67],0x101c1d014014031c1e03729031401c1e01b729011a060250250211a025021918),
([w0,w1,w2,w72,w3,w67],0x101b1c2801d07014014012a1803603603191803140250250219180211a025),
([w0,w1,w2,w3,w67,w73],0x101c01b071d28012a1801401403191803603603140219180250250211a025),
([w74,w75,w0,w1,w2,w3],0x101403603140250211a0250701403602501b014036025018),
([w74,w75,w0,w1,w2,w67],0x101403603140250211a02501c01403602501d014036025018),
([w74,w75,w0,w1,w2],0x106d140211a6d025360141c70361c1e0251c1e0141b1d0361b1d0251b1d02818),
([w116,w0,w1,w2,w3,w67],0x101b70140140360360314051e2b01b7011a03601c1e2b01b701403602),
([w0,w117,w1,w2,w3,w67],0x101b701401401c2c01b701401c2c01b7014030250250211a025025)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
noncomputable def b2_D4 : List StD := ([
([w105,w1,w2,w3,w67],0x101b701401403603603140250250211a025),
([w118,w0,w2,w3,w67],0x101b70140140250250211a0360360314025),
([w119,w0,w1,w3,w67],0x101b703603602502502501401403140211a),
([w68,w1,w2,w3,w77],0x1021e021d014021d036036901c052b01403568),
([w109,w1,w2,w3,w67],0x101e1d01401403603603140250250211a025),
([w0,w120,w2,w3,w67],0x101c1d0140140360360314051c1d0571f011a0235),
([w0,w1,w121,w3,w67],0x1071d280140140360360314051d2b0571f026a036),
([w12,w1,w2,w86,w67],0x10519014011a036036036b021f01b021f021f),
([w0,w80,w2,w72,w67],0x101d0140173b0360372903140250271f0211a025),
([w75,w0,w80,w2,w67],0x101403603140250211a02501c014036025),
([w0,w122,w2,w3,w67],0x101b701401403603603140250250211a025),
([w75,w0,w1,w2,w82],0x101403603140250211a02501e014036025),
([w0,w123,w2,w3,w67],0x101c1d01401403603603140250250211a025),
([w0,w1,w124,w3,w67],0x101e1d01401403603603140250250211a025),
([w69,w1,w2,w3,w84],0x101b7011a014036036031402b021c0214021c),
([w14,w1,w2,w89,w67],0x1027014027036027031401b501f014031b5),
([w125,w0,w2,w3,w67],0x101b7014014051c1e01b7011a03603603140235),
([w126,w0,w1,w3,w67],0x101b7036036051c1e01b70360140140314026a),
([w127,w1,w2,w3,w67],0x101b701401403603603140250250211a025),
([w107,w0,w2,w3,w67],0x101b70140140250250211a0360360314025),
([w128,w0,w1,w3,w67],0x101b703603602502502501401403140211a),
([w129,w1,w2,w3,w67],0x101e1d014014061e1d067290140250250211a025),
([w0,w70,w2,w3,w91],0x1031c031d01401e062c011a0231d025026902668),
([w0,w111,w2,w3,w67],0x101c1d01401403603603140250250211a025),
([w0,w1,w130,w3,w67],0x1071d5e014014061d2c06729036c0250250211a025),
([w0,w20,w2,w100,w67],0x101c1d014014032901b0329025025026b025),
([w94,w1,w2,w72,w67],0x101d0140173b0360372903140250271f0211a025),
([w75,w94,w1,w2,w67],0x101403603140250211a02501c014036025),
([w131,w1,w2,w3,w67],0x101b701401403603603140250250211a025),
([w75,w0,w1,w2,w96],0x101403603140250211a02501c014036025),
([w132,w1,w2,w3,w67],0x101c1d01401403603603140250250211a025),
([w0,w1,w133,w3,w67],0x101c1d01401403603603140250250211a025),
([w71,w0,w2,w3,w98],0x101b70140140250250211a02c031e0314025),
([w22,w0,w2,w103,w67],0x103701403702502370211a01b6029011a021b6),
([w134,w1,w2,w3,w67],0x101b701401401c1e01b70140250250211a025),
([w135,w0,w1,w3,w67],0x101b701c1e01b7025025025014014036c0211a),
([w107,w2,w3,w104,w67],0x102501b1f0250140211a0140360250360314),
([w108,w1,w3,w104,w67],0x102501b1f02503602503603c103c1a03c40314),
([w105,w2,w3,w106,w67],0x103601b2903601403140140250250250211a),
([w105,w107,w2,w3,w67],0x101b701401403603603140250250211a025),
([w105,w108,w1,w3,w67],0x101b703603602e102e4031402502502502e1),
([w108,w0,w3,w106,w67],0x103601b2903602502502503d103d403d40211a),
([w107,w108,w0,w3,w67],0x101b702502502f102f40211a03603602502f1),
([w136,w108,w1,w3,w67],0x101b703603602e1d02e1a031a1802502502501),
([w137,w108,w1,w3,w67],0x101b703603603c103c4031402502502501a),
([w138,w108,w0,w3,w67],0x101b702502502f1d02f40241803603602501),
([w139,w108,w0,w3,w67],0x101b702502503d103d1a0211a03603602504),
([w74,w75,w0,w1,w2],0x103140211a025014036025014036025028),
([w0,w1,w113,w72,w3],0x107014011d5f036031d2c0314025021d2b0211a025),
([w140,w0,w1,w2,w3],0x101403603140250211a02501b7011c1d031c1e021c1e),
([w109,w1,w2,w72,w67],0x101d0140173b0360372903140250271f0211a025),
([w0,w111,w2,w72,w67],0x101d0140173b0360372903140250271f0211a025),
([w0,w1,w113,w72,w67],0x101d0140173b0360372903140250271f0211a025),
([w140,w0,w1,w2,w67],0x101403603140250211a02501b7011b7031b7021b7),
([w109,w111,w2,w3,w67],0x1071d2801401403603603140250250211a025),
([w112,w109,w2,w3,w67],0x101e1d0140140250250211a0360360314025),
([w109,w1,w113,w3,w67],0x1071d280384038103603603140250250381025),
([w75,w109,w1,w2,w67],0x101403603140250211a02501e014036025),
([w110,w111,w2,w3,w67],0x101c1d01401403603603140250250211a025),
([w110,w1,w113,w3,w67],0x1071d2803e403e1036036031402502503e1a025),
([w0,w111,w113,w3,w67],0x1071d280394039103603603910250250211a025),
([w75,w0,w111,w2,w67],0x101403603140250211a02501c014036025),
([w112,w0,w113,w3,w67],0x1071d2803f403f10250250211a03603603f4025),
([w75,w0,w1,w113,w67],0x101403603140250211a02502802d1036025),
([w74,w0,w1,w113,w3],0x101403603140250211a02502802d4036025),
([w141,w1,w113,w3,w67],0x1071d280381a0387036036031a1802502501025),
([w142,w1,w113,w3,w67],0x1071d2803e403e1036036031402502501a025),
([w0,w143,w113,w3,w67],0x1071d28039403970360360102502502418025),
([w144,w0,w113,w3,w67],0x1071d2803f1a03f10250250211a03603604025),
([w145,w0,w2,w3,w67],0x101c1d0140140250250211a0360360314025),
([w146,w1,w2,w3,w67],0x101c1d01401403603603140250250211a025),
([w108,w0,w1,w3,w67],0x101b703603602502502501401403140211a),
([w0,w1,w113,w3,w67],0x1071d2801401403603603140250250211a025),
([w74,w140,w0,w1,w2],0x103140211a025011c7031c1e021c1e01403602501b),
([w75,w140,w0,w1,w2],0x103140211a025011b1d031b1d021b1d01403602501c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
noncomputable def b2_D3 : List StD := ([
([w136,w138,w3,w67],0x101b7036036025025025),
([w141,w143,w3,w67],0x1071d28036036025025025)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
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
def b3_T : Nat := 0xfcecf800a0000000fcecf800a0000000
def b3_R : List Nat := [0, 1, 2, 3, 4, 5]
def b3_E : List (Nat × Nat × Nat) := [(0,28,29),(1,41,43),(2,25,29),(3,21,29),(4,13,29),(5,11,43)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0xcccccccccccccccc,8,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b3_B b2_B b2_L (by decide +kernel)
def b3_Z : List SliceD := [(0xcccccccccccccccc,8,[0, 2, 3, 4, 5])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],[[]])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_P : List Nat := [0]
noncomputable def b3_D8 : List StD := ([
([w0,w1,w2,w3,w67,w147],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P 900 p.2 [])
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
def b4_P : List Nat := [251,253,256,258,252,254,255,257,259]
noncomputable def b4_D3 : List StD := ([
([w0,w1,w2,w3],0x102401319012407318026015)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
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
def b5_T : Nat := 0xfef08800fef08800fef08800fef08800
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xaaaaaaaa,4,[1, 2, 4, 3]) := mkSlice (w:=1) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xcccccccc,4,[0, 2, 4, 3]) := mkSlice (w:=2) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b5_B b1_B b1_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 4, 3]),(0xcccccccc,4,[0, 2, 4, 3]),(0xf000f00,4,[0, 1, 4])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[(11,10),(25,24),(26,24),(15,14),(20,16),(11,3),(26,18),(20,4),(22,18),(25,17),(11,9),(15,7),(23,19),(23,7),(25,9),(15,13),(26,10)],[],[[]])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_P : List Nat := [256,251,261,260,255,252,258,253,2,257,264,254,262,331,266,0,265,263,259,1,267]
noncomputable def b5_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x101914019571e01911d072c1831e0191401952b0262871e01911a0191c28502628182c1e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
noncomputable def b5_D5 : List StD := ([
([w4,w0,w1,w2,w3,w67],0x101405729011d071b014052b071b011a052a02818071b014052a0302),
([w68,w0,w1,w2,w3,w67],0x10140572d011d03180314031f02870211a021c0231801b014052a032c1e06),
([w69,w0,w1,w2,w3,w67],0x10140572d011d03180314031f0287011a052a031801b01405191e031802),
([w0,w70,w1,w2,w3,w67],0x101405729011d02c70314031f01b011a052b0180260211a021c02602281e),
([w71,w0,w1,w2,w3,w67],0x101405729011d02c7014052b0260211a021c02601b01405191e03026),
([w148,w0,w1,w3,w67],0x101914031871b0191402671b01911a02631801901914031852b02652a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
noncomputable def b5_D4 : List StD := ([
([w85,w0,w2,w3,w67],0x101405729011d0260211a021c03180314031f026),
([w0,w1,w149,w3,w67],0x1014051901403180314031801c6011a021c50318),
([w99,w1,w2,w3,w67],0x101405729011d03180314031f0260211a021c026),
([w0,w1,w150,w3,w67],0x1014051901401f18014031f50260211a026026)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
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
def b6_T : Nat := 0xfffafcf8ff880000fffafcf8ff880000
def b6_R : List Nat := [0, 1, 2, 3, 4, 5]
def b6_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,32,36),(3,16,24),(4,3,19),(5,3,35)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xff00ff00ff00ff,7,[1, 4, 2, 0, 5]) := mkSlice (w:=0) b6_B b5_B b5_L (by decide +kernel)
def b6_Z : List SliceD := [(0xff00ff00ff00ff,7,[1, 4, 2, 0, 5])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],[[]])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_P : List Nat := [0]
noncomputable def b6_D7 : List StD := ([
([w0,w1,w2,w3,w67,w147],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
def b6_D6 : List StD := []
theorem b6_I6 : LevelN true b6_T 6 b6_D6 := by intro s h; cases h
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
def b7_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b7_R : List Nat := [0, 1, 2, 3]
def b7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b7_B b1_B b1_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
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
def b8_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b8_R : List Nat := [0, 1, 2, 3, 4]
def b8_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S1 : SliceN true b8_R b8_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b8_B b1_B b1_L (by decide +kernel)
theorem b8_S2 : SliceN true b8_R b8_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b8_B b1_B b1_L (by decide +kernel)
def b8_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,b8_S1,b8_S2,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[(21,17),(14,12),(22,20),(14,10),(14,6),(24,16),(21,5),(24,8),(15,13),(15,7),(22,6),(21,13),(25,17),(25,9)],[],[[]])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_P : List Nat := [252,254,251,253,255,257,256,2,258,259,0,331,1,260,261,263,262,264]
noncomputable def b8_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x10576191c01d2301d3201814018140181d301b1801b1801b1801b1d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D5 : List StD := ([
([w0,w1,w2,w72,w3,w67],0x10562901907023023021d1c01401401181c0123061f051e01b18023011a),
([w0,w1,w2,w3,w67,w73],0x10605071929021d1c02302301181c014014012301b180192a0728023011a),
([w74,w0,w1,w2,w3,w67],0x10671c0230230140140123061f0728023011a0190502301401b18),
([w75,w0,w1,w2,w3,w67],0x105191c02302301401401230192a051e023011a060702301401b18)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D4 : List StD := ([
([w107,w0,w2,w3,w67],0x1057023023061f051e0230140140123011a),
([w108,w0,w1,w3,w67],0x1057014014061f051e011a0230230123023),
([w0,w111,w2,w3,w67],0x10619023023014014012306190728023011a),
([w0,w1,w113,w3,w67],0x107192902302301401401230192a0728023011a),
([w74,w75,w0,w1,w2],0x10123023011a023014061f023014051e029)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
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
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := levelStep b8_B b8_W b8_I5 (chunks 16 b8_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C6x0
  ))
theorem b8_L : LowN true b8_R b8_T 7 := lowSearch b8_B b8_I6 (by decide +kernel)
def b9_T : Nat := 0xfffffcf0ee000000fffffcf0ee000000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5]
def b9_E : List (Nat × Nat × Nat) := [(0,24,25),(1,24,26),(2,32,36),(3,17,25),(4,9,25),(5,4,36)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 5, 4]) := mkSlice (w:=0) b9_B b8_B b8_L (by decide +kernel)
def b9_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 5, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[[]])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_P : List Nat := [0]
noncomputable def b9_D7 : List StD := ([
([w0,w1,w2,w3,w67,w147],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P 900 p.2 [])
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
def b10_T : Nat := 0xfffef8f0ff000000fffef8f0ff000000
def b10_R : List Nat := [0, 1, 2, 3, 4, 5]
def b10_E : List (Nat × Nat × Nat) := [(0,42,43),(1,41,43),(2,32,36),(3,16,24),(4,8,24),(5,4,36)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xf0f0f0f0f0f0f0f,8,[0, 1, 5, 3, 4]) := mkSlice (w:=0) b10_B b2_B b2_L (by decide +kernel)
def b10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,8,[0, 1, 5, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],[[]])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_P : List Nat := [0]
noncomputable def b10_D8 : List StD := ([
([w0,w1,w2,w3,w67,w147],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
def b10_D7 : List StD := []
theorem b10_I7 : LevelN true b10_T 7 b10_D7 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C8x0 : levelOK true b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I8 : LevelN true b10_T 8 b10_D8 := levelStep b10_B b10_W b10_I7 (chunks 16 b10_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C8x0
  ))
theorem b10_L : LowN true b10_R b10_T 9 := lowSearch b10_B b10_I8 (by decide +kernel)
def b11_T : Nat := 0xeee0c000eee0c000eee0c000eee0c000
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b11_B b7_B b7_L (by decide +kernel)
theorem b11_S1 : SliceN true b11_R b11_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b11_B b1_B b1_L (by decide +kernel)
theorem b11_S2 : SliceN true b11_R b11_T (0xf0f0f0f0,4,[0, 3, 1, 4]) := mkSlice (w:=4) b11_B b4_B b4_L (by decide +kernel)
theorem b11_S3 : SliceN true b11_R b11_T (0xff00ff00,4,[0, 2, 1, 4]) := mkSlice (w:=8) b11_B b4_B b4_L (by decide +kernel)
def b11_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0xf0f0f0f0,4,[0, 3, 1, 4]),(0xff00ff00,4,[0, 2, 1, 4])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[(14,12),(26,24),(22,20),(14,10),(21,17),(25,17),(25,9),(14,6),(21,5),(15,13),(22,18),(26,18),(22,6),(29,13),(15,11),(26,10),(15,7)],[],[[]])
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_P : List Nat := [251,253,254,258,255,256,259,1,252,0,257,260,2,265,263,3,331,267,261,262,266,264]
noncomputable def b11_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x1062847290351d1b290351d62829018120181201811901a1801a1801a1801a118)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
noncomputable def b11_D5 : List StD := ([
([w0,w1,w24,w2,w3,w67],0x1071b0571b01d6072e04030120120119012071f062c052b01a18011c),
([w0,w1,w151,w2,w3,w67],0x104601d1b03460704282905012012011901201b2d046031e01a18011c),
([w152,w0,w1,w2,w3,w67],0x104601d1b046012012011901b2d046052b011c070460301201a18),
([w0,w1,w2,w72,w3,w67],0x1028701b06035035031d2901201201190119071f042a01a18031e011c),
([w74,w0,w1,w2,w3,w67],0x102870350350120120119071f062c031e011c01b0403501201a18)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
noncomputable def b11_D4 : List StD := ([
([w153,w0,w1,w2,w67],0x10350120119071f031e011c046035012042a),
([w108,w0,w1,w3,w67],0x1046012012071f042a011c0350350119031e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C5x0 : levelOK true b11_T b11_t 4 (b11_D4.map Prod.fst) ((b11_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I5 : LevelN true b11_T 5 b11_D5 := levelStep b11_B b11_W b11_I4 (chunks 16 b11_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C6x0 : levelOK true b11_T b11_t 5 (b11_D5.map Prod.fst) ((b11_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN true b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 16 b11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  ))
theorem b11_L : LowN true b11_R b11_T 7 := lowSearch b11_B b11_I6 (by decide +kernel)
def b12_T : Nat := 0xfefefcf0fe000000fefefcf0fe000000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,24,25),(1,24,26),(2,24,28),(3,17,25),(4,9,25),(5,4,36)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 5, 4]) := mkSlice (w:=0) b12_B b11_B b11_L (by decide +kernel)
def b12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 5, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],[[]])
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_P : List Nat := [0]
noncomputable def b12_D7 : List StD := ([
([w0,w1,w2,w3,w67,w147],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
def b12_D6 : List StD := []
theorem b12_I6 : LevelN true b12_T 6 b12_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C7x0 : levelOK true b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I7 : LevelN true b12_T 7 b12_D7 := levelStep b12_B b12_W b12_I6 (chunks 16 b12_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C7x0
  ))
theorem b12_L : LowN true b12_R b12_T 8 := lowSearch b12_B b12_I7 (by decide +kernel)
def b13_T : Nat := 0xfffffac0fffffac0fffffac0fffffac0
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0xffff,4,[0, 1, 2, 3]) := mkSlice (w:=0) b13_B b4_B b4_L (by decide +kernel)
def b13_Z : List SliceD := [(0xffff,4,[0, 1, 2, 3])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],[[]])
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_P : List Nat := [0]
noncomputable def b13_D4 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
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
def b14_T : Nat := 0xfffffe80fffffe80fffffe80fffffe80
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) b14_B b0_B b0_L (by decide +kernel)
def b14_Z : List SliceD := [(0xffff,6,[0, 1, 2, 3])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],[[]])
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_P : List Nat := [0]
noncomputable def b14_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
def b14_D5 : List StD := []
theorem b14_I5 : LevelN true b14_T 5 b14_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C6x0 : levelOK true b14_T b14_t 5 (b14_D5.map Prod.fst) ((b14_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I6 : LevelN true b14_T 6 b14_D6 := levelStep b14_B b14_W b14_I5 (chunks 16 b14_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C6x0
  ))
theorem b14_L : LowN true b14_R b14_T 7 := lowSearch b14_B b14_I6 (by decide +kernel)
def b15_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
def b15_Z : List SliceD := []
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  intro s h; cases h
def b15_C : List (Nat × List (Nat × Nat × Nat)) := []
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[(11,10),(21,20),(11,9),(18,16),(12,8),(13,9),(11,3),(12,4),(18,2),(19,3),(14,10),(22,20),(21,5),(21,17),(26,10),(28,20),(19,17),(13,5),(14,6),(28,24),(22,6),(26,24),(12,10),(11,25),(11,7),(12,20),(18,25),(12,7),(12,25)],[],[[]])
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_P : List Nat := [251,252,253,257,254,255,258,264,331,259,266,262,256,261,263,260,267,265,268,270,269,272,271,273,276,274,275,278,277,279]
noncomputable def b15_D6 : List StD := ([
([w0,w1,w2,w3,w67],0x1041a2a1b1906181a1f19047618190351a1f1903547190361e1c190121a2819012471901261d190123519)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P 900 p.2 [])
noncomputable def b15_D5 : List StD := ([
([w4,w0,w1,w2,w3,w67],0x1041b0618047051a1f047061e01a28047061d0521901a2804706190301),
([w0,w1,w5,w2,w3,w67],0x1041b061804701a19047061d032903290361e05011a2801470161d0201319),
([w6,w0,w1,w2,w3,w67],0x1041b0618047051a1f047061e011a2801470161d0151901a1f042b061d0302),
([w7,w0,w1,w2,w3,w67],0x1041b0618047032903290361e01a28047061d0321901a28042d061e0501),
([w8,w0,w1,w2,w3,w67],0x1041b062c047035035031c011a28014701619013501a1f042b01d031902),
([w0,w1,w2,w9,w3,w67],0x1041b01a28041901d1804706035035035031c01a280470101d219035),
([w10,w0,w1,w2,w3,w67],0x1041b062c047035035031c01a280470621903501a2804701d03501),
([w11,w0,w1,w2,w3,w67],0x1041b01d18047035035031c011a280147011d19013501a2f04706031c02),
([w12,w0,w1,w2,w3,w67],0x1071b06180618035035031c01a2807219061d03501a1904061d03501),
([w0,w1,w2,w3,w13,w67],0x101a28041a2a0706180619042b035035035031c011a2802014190161d0135),
([w14,w0,w1,w2,w3,w67],0x1071b06180618035035031c011a28017190161d013501a28040618032902),
([w15,w0,w1,w2,w3,w67],0x1041a2a0618042b035035031c01a2804219061d03501a2a07061d032e01),
([w68,w0,w1,w2,w3,w67],0x1041b0618047035035031c011a1901470161d013502804190618032902),
([w0,w1,w2,w3,w67,w154],0x101a047041b061d06180470319035035031c01028219047061d035),
([w69,w0,w1,w2,w3,w67],0x1041b0618047035035031c01a219047061d035028047061d03501),
([w155,w0,w1,w2,w3,w67],0x1041b0618047035035031c01281901470161d013501a041b062c03502),
([w0,w16,w1,w2,w3,w67],0x1041b06180470350350363801a2f042d01e01c0120120120120119),
([w0,w1,w2,w17,w3,w67],0x1041b01a19041901e1a1f0470601a1f0470301e1c380120120119012012),
([w18,w0,w1,w2,w3,w67],0x1041b061804701a1f047061c1901201201201201a1f04701e03012),
([w19,w0,w1,w2,w3,w67],0x1041b01e1a1f047035035031e1901201201201201a1f0470601c012),
([w0,w20,w1,w2,w3,w67],0x1071b06180618051a1f07519061e01a2a04061e03012012012012012),
([w0,w1,w2,w3,w21,w67],0x101a1f041a2a0706180618042d032e05034190361e012012012012012),
([w22,w0,w1,w2,w3,w67],0x1071b06180618032e037190361e01201201201201a1f040619050119),
([w23,w0,w1,w2,w3,w67],0x1041a2a0618042d051a1f04519061e01201201201201a1907061e030119),
([w0,w70,w1,w2,w3,w67],0x1041b0618047031f3a03470361e01a04190619050120120120120119),
([w0,w1,w2,w3,w67,w156],0x101f047041b061e061804703051a3a047061e0119012012012012),
([w71,w0,w1,w2,w3,w67],0x1041b0618047051f19047061e01201201201201a047061e03012),
([w157,w0,w1,w2,w3,w67],0x1041b0618047031a1903470361e01201201201201f041b061805012),
([w0,w1,w24,w2,w3,w67],0x1041a2a01a1f04183b01a190706035035031c03190120120120119012),
([w0,w1,w2,w3,w25,w67],0x101a1f071b04062c0180673b035035035031c0120119012012012),
([w26,w0,w1,w2,w3,w67],0x1041a2a062c04619035035031c01201201201201a1f07018031c012),
([w27,w0,w1,w2,w3,w67],0x1071b01a1f071819035035031c01201201201201a2a0406035012),
([w0,w1,w151,w2,w3,w67],0x1041b061a1904701f041b018035035031c031c012012012012012),
([w0,w1,w2,w3,w67,w158],0x101a047041b060181f19047035035035031c012012012012012),
([w152,w0,w1,w2,w3,w67],0x1041b01a1819047035035031c01201201201201f0470603190119),
([w148,w0,w1,w2,w3,w67],0x1041b061f19047035035031c01201201201201a04190180350119),
([w0,w1,w2,w72,w3,w67],0x1041a3902a01b0618047062c035035032e031c0120120119012012),
([w0,w1,w2,w3,w67,w73],0x101a0402a1b390619061806180319035035031c0119012012012012),
([w74,w0,w1,w2,w3,w67],0x101a1b1906180618035035031c01201201201202a040618035012),
([w75,w0,w1,w2,w3,w67],0x1042a190618047035035031c01201201201201a01b0618035012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P 900 p.2 [])
noncomputable def b15_D4 : List StD := ([
([w0,w1,w159,w3,w67],0x1041b061804618051a1f047033801a280470161d05219),
([w160,w0,w1,w3,w67],0x1041b0350350120120120618047031c012),
([w4,w5,w2,w3,w67],0x1041b0618047051a19047061d0129012901619019),
([w0,w1,w161,w2,w3],0x1047041a2a061803290361e032901470161d011a2801319),
([w162,w0,w1,w2,w3],0x1047035031c012012012047061d035012),
([w6,w7,w2,w3,w67],0x1041b0618047015015011c03290329032019),
([w0,w163,w2,w3,w67],0x1041b062c047035035031c011a280147016190135),
([w164,w0,w2,w3,w67],0x1041b0618047012012012035035031c012),
([w8,w1,w9,w3,w67],0x1041b012c0141903503501601d2042b019031d19),
([w0,w1,w2,w165,w67],0x1041b01d18047035035031c01a28014701d219035),
([w166,w0,w1,w2,w67],0x10618035031c012012012041b0470329012),
([w10,w11,w1,w3,w67],0x1041b035035062047031c01180118011d019),
([w0,w1,w2,w3,w77],0x10439061d0618031a1f035031c011a2807219061d035),
([w79,w0,w1,w2,w3],0x1047035031c012012012041b0618035012),
([w12,w1,w2,w13,w67],0x1072061806719035035031c011a19019012b012b),
([w0,w1,w42,w3,w67],0x1041a2a0618042b0350350361e011a28014190161d0135),
([w43,w0,w1,w3,w67],0x1041b0350350120120120618047035012),
([w14,w15,w1,w2,w67],0x10618035031c011b017017042042b0329019),
([w0,w1,w2,w86,w67],0x1041b0618047035035031c011a1901470161d0135),
([w87,w0,w1,w2,w67],0x10618035031c012012012041b047035012),
([w68,w1,w2,w3,w154],0x1011a012f04701319035031c01904281906180329),
([w0,w167,w2,w3,w67],0x1041b0618047035035031c028219047061d0135),
([w168,w0,w2,w3,w67],0x1041b0618047012012012035035031c012),
([w69,w155,w1,w2,w3],0x1047035031c041b062c0350128011f011f019),
([w1,w169,w2,w3,w67],0x1041b061804701201201203503503638012),
([w170,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w171,w1,w2,w3,w67],0x1041b062c047051a1f047061e012012012012),
([w172,w1,w2,w3,w67],0x1041b01d1804703290329031c012012012012),
([w0,w1,w2,w173,w67],0x1041b01e18047051a1f034701e18012012012012),
([w174,w0,w1,w2,w67],0x1062c031c031c012012012041b047031c012),
([w0,w1,w2,w175,w3],0x1041b047061a1f031c031c031c012012012012),
([w176,w0,w1,w2,w3],0x104704701e18012012012041b061e1a0351a012),
([w18,w19,w0,w3,w67],0x1041b0120120618047012035035012038),
([w0,w20,w2,w21,w67],0x107506180618032e019032d012012012012),
([w177,w1,w2,w3,w67],0x1041b0618047032903290361e012012012012),
([w94,w1,w2,w3,w67],0x1071b06180618035035031c012012012012),
([w0,w1,w178,w3,w67],0x1071b06180467031c031c031c012012012012),
([w0,w1,w179,w3,w67],0x1041b06180470350350361e012012012012),
([w22,w23,w0,w2,w67],0x10618012012032e0370137045042d0142d019),
([w180,w1,w2,w3,w67],0x1041a2a0618042b035035031c012012012012),
([w181,w1,w2,w3,w67],0x1041b0618047051a1f047061e012012012012),
([w0,w1,w2,w3,w182],0x1041b061e042d0351a041b061e012012012012),
([w0,w1,w183,w2,w3],0x1047041a2a0618035031c035012012012012),
([w1,w184,w2,w3,w67],0x1041b0618047012012012032903290361e012),
([w99,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w0,w1,w185,w3,w67],0x1041b0618047031c031c031c012012012012),
([w186,w0,w1,w3,w67],0x1041b03503501201201206180470361e012),
([w0,w1,w2,w100,w67],0x1041b0618047032e03470361e012012012012),
([w101,w0,w1,w2,w67],0x10618035031c012012012041b047035012),
([w187,w1,w2,w3,w67],0x1041b0618047051a3a047061e012012012012),
([w188,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w71,w157,w0,w2,w3],0x1047012012041b0618012031a032f01203a),
([w1,w2,w56,w3,w67],0x1041a2a01201201d18042b012035035012031c),
([w57,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w0,w2,w58,w3,w67],0x1041a2a03503501e18042d031c012012012012),
([w59,w0,w2,w3,w67],0x1041b0618047012012012035035031c012),
([w0,w1,w2,w3,w189],0x1041b061a18041b035035031c012012012012),
([w190,w0,w1,w2,w3],0x1047035031c012012012041a2a0618035012),
([w60,w1,w2,w3,w67],0x1071b062c0673b035035031c012012012012),
([w61,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w26,w27,w0,w1,w67],0x1035012012042c0350120718031c01203b),
([w0,w1,w151,w3,w158],0x1047019041b035035031c012012012012),
([w191,w1,w2,w3,w67],0x1041b01d18047035035031c012012012012),
([w192,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w0,w193,w2,w3,w67],0x1041b01e18047035035031c012012012012),
([w0,w194,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w152,w148,w0,w1,w3],0x1035012012041a2a035011a280470361e0161d019),
([w195,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w196,w1,w2,w3,w67],0x1041b062c047035035031c012012012012),
([w0,w1,w2,w197,w67],0x1041b062c047035031c031c012012012012),
([w0,w1,w198,w2,w67],0x10618041b047035031c035012012012012),
([w1,w2,w3,w104,w67],0x1012041a390120618012047035012035031c),
([w105,w1,w2,w3,w67],0x1041b0618047035035031c012012012012),
([w109,w1,w2,w3,w67],0x1071b06180618035035031c012012012012),
([w110,w1,w2,w3,w67],0x1041b0618042b035035031c012012012012),
([w0,w111,w2,w3,w67],0x1071b06180618035035031c012012012012),
([w112,w0,w2,w3,w67],0x1041b0618042d012012012035035031c012),
([w0,w1,w113,w3,w67],0x1041b0618041b035035031c012012012012),
([w199,w0,w1,w3,w67],0x1071b03503501201201206180467031c012),
([w74,w75,w0,w1,w2],0x1031c0120120618035012047035012039)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P 900 p.2 [])
noncomputable def b15_D3 : List StD := ([
([w5,w159,w3,w67],0x1041b01290129051a19047016),
([w64,w2,w3,w67],0x1041b0618047015015012),
([w4,w161,w2,w3],0x1047043d06180129016190129),
([w163,w9,w3,w67],0x1041b012c01419035035016),
([w65,w1,w3,w67],0x1041b035035012012016),
([w8,w1,w165,w67],0x1012c03501601d2012b031d19),
([w1,w2,w13,w77],0x1011a012b06719012b035031c),
([w200,w1,w2,w67],0x10618035031c012017017),
([w12,w1,w42,w67],0x1062035033c011a19012b012b),
([w1,w2,w86,w154],0x1011a012f04701319035031c),
([w201,w1,w2,w3],0x1047035031c011a012012),
([w68,w167,w2,w3],0x1047015011c04281906180129),
([w202,w0,w2,w67],0x10618012012035037013c),
([w203,w0,w1,w3],0x1035012012047035013e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P 900 p.2 [])
noncomputable def b15_D2 : List StD := ([
([w161,w159,w3],0x10129043d0129),
([w163,w165,w67],0x1012c035016),
([w1,w42,w77],0x1012b012b033c),
([w167,w2,w86],0x1047015011c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P 900 p.2 [])
def b15_D1 : List StD := []
theorem b15_I1 : LevelN true b15_T 1 b15_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C2x0 : levelOK true b15_T b15_t 1 (b15_D1.map Prod.fst) ((b15_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I2 : LevelN true b15_T 2 b15_D2 := levelStep b15_B b15_W b15_I1 (chunks 16 b15_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C3x0 : levelOK true b15_T b15_t 2 (b15_D2.map Prod.fst) ((b15_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I3 : LevelN true b15_T 3 b15_D3 := levelStep b15_B b15_W b15_I2 (chunks 16 b15_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C3x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C4x0 : levelOK true b15_T b15_t 3 (b15_D3.map Prod.fst) ((b15_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C4x1 : levelOK true b15_T b15_t 3 (b15_D3.map Prod.fst) ((b15_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C4x2 : levelOK true b15_T b15_t 3 (b15_D3.map Prod.fst) ((b15_D4.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C4x3 : levelOK true b15_T b15_t 3 (b15_D3.map Prod.fst) ((b15_D4.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C4x4 : levelOK true b15_T b15_t 3 (b15_D3.map Prod.fst) ((b15_D4.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := levelStep b15_B b15_W b15_I3 (chunks 16 b15_D4 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C4x0
  · exact b15_C4x1
  · exact b15_C4x2
  · exact b15_C4x3
  · exact b15_C4x4
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C5x0 : levelOK true b15_T b15_t 4 (b15_D4.map Prod.fst) ((b15_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C5x1 : levelOK true b15_T b15_t 4 (b15_D4.map Prod.fst) ((b15_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C5x2 : levelOK true b15_T b15_t 4 (b15_D4.map Prod.fst) ((b15_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 16 b15_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  · exact b15_C5x1
  · exact b15_C5x2
  ))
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
def b16_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b16_R : List Nat := [0, 1, 2, 3]
def b16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b16_B b1_B b1_L (by decide +kernel)
def b16_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],[[]])
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_P : List Nat := [0]
noncomputable def b16_D4 : List StD := ([
([w0,w1,w2,w3],0x1010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P 900 p.2 [])
def b16_D3 : List StD := []
theorem b16_I3 : LevelN true b16_T 3 b16_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C4x0 : levelOK true b16_T b16_t 3 (b16_D3.map Prod.fst) ((b16_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I4 : LevelN true b16_T 4 b16_D4 := levelStep b16_B b16_W b16_I3 (chunks 16 b16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C4x0
  ))
theorem b16_L : LowN true b16_R b16_T 5 := lowSearch b16_B b16_I4 (by decide +kernel)
def b17_T : Nat := 0xffa8c080ffa8c080ffa8c080ffa8c080
def b17_R : List Nat := [0, 1, 2, 3, 4]
def b17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,3,19)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0xaaaaaaaa,5,[3, 1, 2, 4]) := mkSlice (w:=1) b17_B b16_B b16_L (by decide +kernel)
def b17_Z : List SliceD := [(0xaaaaaaaa,5,[3, 1, 2, 4])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],[[]])
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_P : List Nat := [0]
noncomputable def b17_D5 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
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
theorem b17_L : LowN true b17_R b17_T 6 := lowSearch b17_B b17_I5 (by decide +kernel)
def b18_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b18_R : List Nat := [0, 1, 2, 3, 4]
def b18_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0xaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) b18_B b4_B b4_L (by decide +kernel)
def b18_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 3, 4])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],[[]])
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_P : List Nat := [0]
noncomputable def b18_D4 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P 900 p.2 [])
def b18_D3 : List StD := []
theorem b18_I3 : LevelN true b18_T 3 b18_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b18_C4x0 : levelOK true b18_T b18_t 3 (b18_D3.map Prod.fst) ((b18_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b18_I4 : LevelN true b18_T 4 b18_D4 := levelStep b18_B b18_W b18_I3 (chunks 16 b18_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C4x0
  ))
theorem b18_L : LowN true b18_R b18_T 5 := lowSearch b18_B b18_I4 (by decide +kernel)
def b19_T : Nat := 0xfefefc00fefefc00fefefc00fefefc00
def b19_R : List Nat := [0, 1, 2, 3, 4]
def b19_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN true b19_R b19_T (0x33333333,4,[0, 3, 2, 4]) := mkSlice (w:=0) b19_B b4_B b4_L (by decide +kernel)
def b19_Z : List SliceD := [(0x33333333,4,[0, 3, 2, 4])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN true b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b19_t : Tabs := (b19_C.map (mkCut true b19_Z),[],[],[[]])
theorem b19_W : TabsP true b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_P : List Nat := [0]
noncomputable def b19_D4 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P 900 p.2 [])
def b19_D3 : List StD := []
theorem b19_I3 : LevelN true b19_T 3 b19_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b19_C4x0 : levelOK true b19_T b19_t 3 (b19_D3.map Prod.fst) ((b19_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b19_I4 : LevelN true b19_T 4 b19_D4 := levelStep b19_B b19_W b19_I3 (chunks 16 b19_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C4x0
  ))
theorem b19_L : LowN true b19_R b19_T 5 := lowSearch b19_B b19_I4 (by decide +kernel)
def b20_T : Nat := 0xfaa8f8a8faa8c888f8a8f888a8a88888
def b20_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,36,44),(4,5,21),(5,12,44),(6,14,78)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN true b20_R b20_T (0x33333333333333333333333333333333,9,[6, 5, 4, 0, 3, 2]) := mkSlice (w:=0) b20_B b3_B b3_L (by decide +kernel)
theorem b20_S1 : SliceN true b20_R b20_T (0xff00ff00ff00ff00ff00ff00ff00ff00,8,[4, 6, 5, 1, 0, 2]) := mkSlice (w:=8) b20_B b6_B b6_L (by decide +kernel)
theorem b20_S2 : SliceN true b20_R b20_T (0xffff0000ffff0000ffff0000ffff0000,8,[5, 6, 1, 3, 2, 0]) := mkSlice (w:=16) b20_B b9_B b9_L (by decide +kernel)
theorem b20_S3 : SliceN true b20_R b20_T (0xffffffff00000000ffffffff00000000,9,[4, 6, 1, 3, 2, 0]) := mkSlice (w:=32) b20_B b10_B b10_L (by decide +kernel)
theorem b20_S4 : SliceN true b20_R b20_T (0xffffffffffffffff0000000000000000,8,[5, 4, 1, 3, 2, 0]) := mkSlice (w:=64) b20_B b12_B b12_L (by decide +kernel)
theorem b20_S5 : SliceN true b20_R b20_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[5, 6, 4, 2, 1]) := mkSlice (w:=9) b20_B b13_B b13_L (by decide +kernel)
theorem b20_S6 : SliceN true b20_R b20_T (0xaaaaaaaa00000000aaaaaaaa00000000,7,[3, 4, 6, 2, 1]) := mkSlice (w:=33) b20_B b14_B b14_L (by decide +kernel)
theorem b20_S7 : SliceN true b20_R b20_T (0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 5, 2, 4, 1]) := mkSlice (w:=65) b20_B b13_B b13_L (by decide +kernel)
theorem b20_S8 : SliceN true b20_R b20_T (0x30303030303030303030303030303030,7,[6, 0, 3, 5, 4]) := mkSlice (w:=4) b20_B b15_B b15_L (by decide +kernel)
theorem b20_S9 : SliceN true b20_R b20_T (0xf0f00000f0f00000f0f00000f0f0,7,[6, 0, 3, 5, 1]) := mkSlice (w:=4) b20_B b15_B b15_L (by decide +kernel)
theorem b20_S10 : SliceN true b20_R b20_T (0xff00ff0000000000ff00ff00,6,[4, 2, 6, 1, 0]) := mkSlice (w:=8) b20_B b17_B b17_L (by decide +kernel)
theorem b20_S11 : SliceN true b20_R b20_T (0xff00ff00ff00ff00,5,[4, 1, 5, 2, 0]) := mkSlice (w:=8) b20_B b18_B b18_L (by decide +kernel)
theorem b20_S12 : SliceN true b20_R b20_T (0xff00ff00ff00ff000000000000000000,5,[5, 1, 4, 0, 2]) := mkSlice (w:=72) b20_B b19_B b19_L (by decide +kernel)
theorem b20_S13 : SliceN true b20_R b20_T (0xffff00000000000000000000,5,[1, 2, 3, 0]) := mkSlice (w:=80) b20_B b16_B b16_L (by decide +kernel)
theorem b20_S14 : SliceN true b20_R b20_T (0xffffffff00000000,5,[4, 1, 3, 2, 0]) := mkSlice (w:=32) b20_B b18_B b18_L (by decide +kernel)
def b20_Z : List SliceD := [(0x33333333333333333333333333333333,9,[6, 5, 4, 0, 3, 2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[4, 6, 5, 1, 0, 2]),(0xffff0000ffff0000ffff0000ffff0000,8,[5, 6, 1, 3, 2, 0]),(0xffffffff00000000ffffffff00000000,9,[4, 6, 1, 3, 2, 0]),(0xffffffffffffffff0000000000000000,8,[5, 4, 1, 3, 2, 0]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[5, 6, 4, 2, 1]),(0xaaaaaaaa00000000aaaaaaaa00000000,7,[3, 4, 6, 2, 1]),(0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 5, 2, 4, 1]),(0x30303030303030303030303030303030,7,[6, 0, 3, 5, 4]),(0xf0f00000f0f00000f0f00000f0f0,7,[6, 0, 3, 5, 1]),(0xff00ff0000000000ff00ff00,6,[4, 2, 6, 1, 0]),(0xff00ff00ff00ff00,5,[4, 1, 5, 2, 0]),(0xff00ff00ff00ff000000000000000000,5,[5, 1, 4, 0, 2]),(0xffff00000000000000000000,5,[1, 2, 3, 0]),(0xffffffff00000000,5,[4, 1, 3, 2, 0])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN true b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,b20_S1,b20_S2,b20_S3,b20_S4,b20_S5,b20_S6,b20_S7,b20_S8,b20_S9,b20_S10,b20_S11,b20_S12,b20_S13,b20_S14,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(6,[]),(8,[]),(1,[]),(2,[]),(9,[]),(3,[]),(4,[]),(1,[(0,4,5)]),(4,[(0,4,5)]),(0,[(0,3,4)]),(5,[]),(8,[(0,1,2)]),(2,[(0,3,5)]),(9,[(0,1,2)]),(4,[(0,3,5)]),(0,[(0,0,3)]),(7,[]),(11,[]),(8,[(0,0,1)]),(9,[(0,0,1)]),(13,[]),(6,[(0,0,3)]),(3,[(0,3,4)]),(4,[(0,3,4)]),(10,[]),(6,[(0,2,3)]),(3,[(0,1,4)]),(0,[(0,0,4)]),(6,[(0,0,2)]),(8,[(0,0,2)]),(12,[]),(9,[(0,0,2)]),(3,[(0,1,3)]),(2,[(0,1,3)]),(6,[(2,0,3)]),(8,[(3,1,2)]),(9,[(3,1,2)]),(4,[(0,4,5),(2,3,6)]),(6,[(2,2,3)]),(8,[(2,0,1)]),(0,[(0,3,4),(0,0,6)]),(0,[(0,3,4),(2,0,6)]),(14,[]),(0,[(0,0,3),(2,4,6)]),(8,[(0,0,1),(2,2,5)]),(6,[(2,0,2)]),(9,[(0,0,1),(2,2,5)]),(0,[(0,0,3),(0,0,4)]),(8,[(2,1,2)]),(1,[(2,4,5)]),(4,[(0,3,4),(2,5,6)]),(8,[(2,0,2)]),(8,[(2,1,3)]),(4,[(3,4,5)]),(8,[(3,0,1)]),(8,[(3,0,2)]),(6,[(0,2,3),(2,0,5)]),(4,[(2,3,4)]),(0,[(0,0,4),(2,3,6)]),(8,[(0,0,2),(2,1,5)]),(6,[(0,0,3),(2,2,5)]),(8,[(0,1,2),(2,0,5)])]
def b20_t : Tabs := (b20_C.map (mkCut true b20_Z),[(3,2),(3,1),(78,76),(7,6),(44,40),(11,10),(44,36),(19,18),(92,76),(44,12),(45,13),(67,66),(78,14),(19,17),(21,17),(89,81),(89,73),(89,25),(21,5),(101,69),(101,37),(7,5),(45,37),(35,34),(60,56),(78,74),(11,9),(29,25),(78,70),(67,65),(85,81),(60,28),(92,28),(15,14),(101,97),(39,38),(39,37),(53,37),(71,70),(75,74),(108,76),(15,13),(29,13),(89,88),(71,69),(85,69),(45,41),(109,105),(75,73),(109,77),(21,20),(60,52),(121,57),(29,28),(101,105),(85,84),(92,84),(108,100),(92,88)],[],[[]])
theorem b20_W : TabsP true b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b20_P : List Nat := [252,251,269,265,260,18,257,255,270,331,279,263,272,264,276,293,258,296,267,280,1,266,277,22,287,2,288,262,274,30,254,268,261,11,12,271,284,19,273,256,7,26,25,8,21,278,285,17,29,3,5,301,31,253,292,43,24,281,32,14,259,20,9,15,0,290,299,291,61,282,4,286,298,60,35,294,49,55,36,39,6,56,289,57,52,53,45,295,40,38,302,50,54,304,62,51,23,33,300,41,42,48,59,10,16,27,28,58,47,46,297,44,13,305,37,283,303,34,306,307,308,309,275]
noncomputable def b20_D10 : List StD := ([
([w0,w1,w2,w3,w67,w147,w204],0x101a9519032b18f6b01a93518f072e6a4c591a01a9519072e6a318f6b04591c483a1a01a9451a04183a6b2b0183a42e6a1a018916e01891a91018911e018916e018916e022d3c1c591a01a92549022d297d18f6b022d5876a1a023f2d183a1a0189216e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P 900 p.2 [])
noncomputable def b20_D9 : List StD := ([
([w8,w0,w1,w2,w3,w67,w147,w204],0x102d51906b32b02d6b3072e5c4c7f1a02d51906b32b03a181f02d3a1f03a181fb03a182e1a03a16e02d3a103a6b1e03a16e03a11d02d23c02d23d02d6b2902d25802d3a02d3a201c4c597f1a02d54906b32b076a4f5c1a02d03a11d03a),
([w12,w0,w1,w2,w3,w67,w147,w204],0x102d519032b1e97c02d351e906a71b06a2d1906a371e9041f4b481881a02d451a04184b2b7c06a471a01d816e01d82d101d811e01d86a101d811d02d23c02d23d02d22906a2d02d23f01d82d201c48594a1881a02d549032b18f4a6b1e97c02d043a4a5e4b1a01d812f06a),
([w205,w0,w1,w2,w3,w67,w147,w204],0x10592d505931c1ec02d3518e05971c1a02d519032b7e2e65d05941c1a02d451a04184e2b7e045e72e64e1a01d959101d92d101d911e01d912f01d911d0592d02d23d02d22902d25802d23f01d92d202d02d519032b18f686b6072e66a1a043a6867a1a01d912c059),
([w0,w1,w24,w2,w3,w67,w147,w204],0x101c951906b32b01c96b306a2e4c1a06a1c92e06a6b303a47a01c93a403a45f06a3a01c48791a01c951906b37d03a06a03a12c01c93a103a6b1e06a3a103a11d03a16e023c381c791a01c9254906b2937d06a22e1a03a241a022d4d381a03a216e),
([w0,w1,w206,w2,w3,w67,w204],0x106b32b071b5b4c5d1a06b32b03a41f03a41f03a45e05195b4c5d06b33b071b5b51901a903a12c03a6b1e03a12f03a11d03a139023c2d1c5d1a06b2937d02582d75b1a03a241f022d51985d1a03a216e),
([w0,w1,w207,w2,w3,w67,w147,w204],0x101da5950596b301da6b30597481a01da51906b32b0593a01da3a403a41803a45e03a01da51906b37d071b66a1a0590593a101da3a103a6b1e03a12f03a11d03a16e0592481a01da254906b2937d02585a761a03a2418022d61ab5a1a03a216e),
([w0,w1,w2,w208,w3,w67,w147,w204],0x101ca59505934c1ee01ca3518e06a5906a1ca1906a375d06a01ca518c032b7b5d05905944c1a01ca451a04183e2b7b06a471a041f3e66d1a01db59101db1ca101db11e01db6a101db16e01db11d05924c1a01ca25490229697d5d7b06a274f026918a66d1a023f418693e1a01db216e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P 900 p.2 [])
noncomputable def b20_D8 : List StD := ([
([w209,w8,w0,w1,w2,w3,w67,w147,w204],0x10519032b033b071b071b03280181f0181f032b01872e012c0139011e012f011d023c023d0229025803818024b01c4c0549032b05c1a04011d03f01c7f1a0549032804f04a016f01a06a),
([w209,w0,w1,w2,w3,w67,w147,w204],0x103851907c32b0387c305c71b05c381b05c7c304b41f0384b404b41805c4b404b12c0384b104b7c1e05c4b104b11d03823c03823d0387c2905c3820384b20384b201c5961a03854907c32804f5c1a04a04b16f04d381a),
([w210,w8,w0,w1,w2,w3,w67,w147,w204],0x10519032b033b04f1c4c051903280181f0181f032b0184f1a012c0139011e012f011d023c023d02290258021819b0219c01c4c0549032b05c1a04011d03f01c4c0549032b0705c4a012f05c206a),
([w210,w0,w1,w2,w3,w67,w147,w204],0x1019b51901eb32b019b1eb305c4f4c1ba05c19b1905c34f1eb019f41f019b19f4019f41805c19f4019f12c019b19f1019f11e05c19f1019f11d019b23c019b23d019b22905c19b2019b19f2019b19f201c4c596019b549032b18f6b075c1a05c4a012f18919f05c219b),
([w211,w8,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b03280181f0181f032b01872e012c0139011e012f011d023c023d0229025805a180219c07f60549032b074f04011d03f04c0519032a075c1a068011b801a059),
([w211,w0,w1,w2,w3,w67,w147,w204],0x107f607f605a7e307f7605a61b07e6307f605a4e404e41804e6407f605a4e104e7e1e04e6104e11d07f605a23d05a7e2905a6205a4e205a4e2064c05a61907e62a0676a1a06804e61b801ab5a6),
([w212,w8,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b03280181f0181f032b01872e012c0139011e012f011d023c023d0229025802181a80219c07f60549032b074f04011d03f01c0518c032b071b07f18012c07f2059),
([w212,w0,w1,w2,w3,w67,w147,w204],0x107f607f601a83518e07f7601a861b06372e07f601a81b9401b941801b96407f601a81b9101b911e01b96101b911d07f601a823d01a822901a86201a81b9201a81b92061c01a8618c062b18f6b0671b07f1a8062c1891b907f6),
([w8,w0,w1,w24,w3,w67,w147,w204],0x103851906b32a0386b305c2e4c1a05c382e05c6b30181f1c4803851906b32803a03a12c0383a103a6b1e05c3a103a16f03823c03823d0386b2905c3820382181a0383a2047a1c4c038454906b432b05c42e1a05c4a03a11d03a),
([w8,w0,w1,w2,w208,w3,w67,w147,w204],0x10519032a033b05c4c07519032801c0518c032b01b0181f0181f032b01871a0181f012c0139011e012f016e011d023c023d022902580218a069180219c04c5960549032b074f066d04011d03f),
([w209,w12,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b0328041f041804180418012c0139011e012f011d023c023d022905c2023f024b01c480549032802e04a4012f05801c1881a0549032801a05e016f01a03a),
([w39,w0,w1,w2,w3,w67,w147,w204],0x105191c4c07c32a07c33b04a71b04a71b04a7c304b5e19904b5e1df04b5e1df04a4b2e04b12c04b13904b7c1e04a4b104b11d04a23c04a23d04a7c2904a25804a4b204a4b204a1c59604a51a95b04a7c304b2e4a044a4b04a4b1d04b26a),
([w213,w12,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b0328041f04180418045e012c0139011e012f011d023c023d02290697023f026c01884a0549032804f045e012f058048051cb032b068041990118b06d059),
([w213,w0,w1,w2,w3,w67,w147,w204],0x101886018860693518e01887606961b06371bb01886069451a041832b06471a01cc188101cc69101cc11e01cc6101cc11d0188606923d0692290696206923f01cc69204a06961cb062b18f6b068061993a1a0618b1891cc06d),
([w214,w0,w1,w2,w3,w67,w147,w204],0x101886018860783518e01887804a781b04a371bb0188604185781a041832b04a471a01cd188101cd13901cd11e01cd4a101cd11d0188604a23d04a22904a25804a23f01cd4a2061c04a191a95b04a2a18f6b01886804a1f3a1a04a2c1891cd01886),
([w12,w0,w1,w24,w2,w67,w147,w204],0x103851907c32a0387c304b47a0384b404b45f071b1c4803851907c32806a04b12c0384b104b7c1e04b11d04b16f03823c03823d0387c290384b2038271a0384b201c482e1a03854907c32804b42e4a0384b04b12f06a),
([w12,w0,w1,w206,w2,w3,w67,w204],0x107c32a05b71b07c5b304b41f04b41f04b5b405b51907c5b3b05b71b02d04b12c04b7c1e04b5b104b11d04b5b3902d23c02d7c2902d5b02d4b202d5b19802d4b201c485d1a07c32802d04b45e05b54904b12f05b),
([w12,w0,w1,w207,w2,w3,w67,w147,w204],0x10519032a033b071b071b03280188404180418045e01c0519032a071b01f012c0139011e012f011d011b8023c023d022905a7023f021ab026c0485960549032804f045e04a61a012f058),
([w215,w0,w1,w2,w3,w67,w147,w204],0x106851c1ed0687e307e33b06871c1a071b51907e3280684e4804e7a5f04e7a5f04e7a1990684e104e13904e7e1e04e12f04e11d06823c06823d0687e290682580684e20684e204e484a06851a95b0687e306876a1a060684e1d04e259),
([w216,w0,w1,w2,w3,w67,w147,w204],0x101de685068601de3518e0681c4c01de62e0632e1dd0686041851de1a041832b0642e1af01e868101e813901e811e0612e1e8011d41f06823c06823d0682290686206823f06826c0681c4c0686068607806860686068258),
([w205,w0,w1,w24,w2,w3,w67,w147,w204],0x10519032a033b01c2e1a05190328047a045f045f04e2e01c596051903280705e012c0139011e012f011d016f0792023d02290258023f024d026c0480519032a02e6a1a047a0686012c03c),
([w205,w0,w1,w206,w2,w3,w67,w204],0x107e32a05d71c1a07e5d04e5d404e5d1f04e45e05d51907e33b05d751902d04e5d104e7e1e04e12f04e11d04e5d3902d5d02d7e2902d25802d4e202d5d19802d4e202d07e5d072e5b1a04e47a05d51904e12c05d),
([w205,w0,w1,w207,w2,w3,w67,w147],0x105a7e305a61b07e6305a4e404e41804e6405a61c07e62a0671b05905a4e104e7e1e04e6104e11d04e61b805a23d05a7e2905a6205a4e205a61c05a4e205a64807e62a0672e04e64805a4e04e62c059),
([w205,w0,w1,w2,w208,w3,w67,w147],0x10693518e06961906371bb06961c061c1ec059069451a041832b06471a061f1c1a01ce69101ce11e01ce6101ce618b01ce11d06923d0692290696206961c06923f01ce692069619062a4c1ee0674c6a0694a067a4c1a062c4c1ce059),
([w209,w0,w1,w24,w2,w3,w67,w147,w204],0x10519032a033b01c4c05190328047a045f045f05c401c480519032807018012c0139011e012f011d016f023c023d02290258023f0381a026c01c791a0549032801a04a04a016f04d),
([w57,w0,w1,w24,w2,w3,w67,w147,w204],0x10519032a033b01c4c05190328047a045f045f042e1ea01c480519032807018012c0139011e012f011d016f04d1c4804d54904d1be04d2e1a04d41a0381a016e01c48051903280383a0386a04a016f02),
([w57,w0,w1,w2,w3,w67,w147,w204],0x1038519032a1c480383518e01bc71b01bc381b01bc371bb019d41f03819d4019d41801bc19d4019d12c03819d1019d11e01bc19d1019d11d0384d1c1c80384d5490384d1be0384d71bc03819d1803819d4d01c48596038519032818f6b03819d0384a016f18919d02381a),
([w0,w1,w217,w24,w2,w3,w67,w147,w204],0x10519032a033b02e484c05190328047a045f045f03e2e0796051903280705e01c0518c037d01a06d059012c0139011e012f011d016f016e023c023d02290258023f024d02381a026c),
([w0,w1,w217,w2,w3,w67,w147,w204],0x10796079607b7830797806782e07b63079603e78403e41803e64061c0618c7807b67d061b06d079603e78103e7b1e03e6103e11d03e66e0796078254907b2937d06274f03e2418062d1a03e216e),
([w218,w0,w1,w24,w2,w3,w67,w147,w204],0x10519032a033b01c2e1a05190328047a045f045f0640796051903280705e012c0139011e012f011d016f023c023d02290258023f024d026c0480519032a0793a0794059012c023c),
([w218,w0,w1,w2,w3,w67,w147,w204],0x1079607960783518e0797806782e06371bb079601ad78401ad41801ad64079601ad78101ad11e01ad6101ad11d07960782549022937d06274f01ad241801ad216e0648061978062a18f6b0791ad0796062c1891ad063c4a1a),
([w0,w1,w24,w2,w208,w67,w147,w204],0x107954c5b0797b307b33b06a0518c2e1c907b32b0793e403e45f03e45f03e42e6d07974c1a075d51907b3280793e06a0793e103e13903e7b1e03e118b03e11d03e16f07924c1a023d54907b2937d0218a2e1a03e241a024d74f03e216e),
([w219,w0,w1,w206,w2,w3,w67,w204],0x105d32a05b5d705b5d301ae5d401ae5d1f01ae5b405b518c05b518e05b71b02d01ae5d101ae5d101ae5b101ae11d01ae5b3902d5d19802d5d19802d5b19802d1ae1f02d5b02d1ae19805d1c4805d33b05b72e02d02d01393a1ae05b),
([w0,w1,w206,w2,w208,w3,w67,w204],0x107b32a05b5d07b5d05b07b5d05d03e5d403e5d1f03e5b403e41f05b51907b5b3b05b75d05b518c01ca03e5d103e7b1e03e5b103e118b03e11d03e5b3905d24c1a07b5d05b274f0218a2d1a03e241f05b19854903e216e),
([w220,w0,w1,w207,w2,w3,w67,w147,w204],0x10519032a033b071b071b032804481bd04180418045e01c0519032a071b01f012c0139011e012f011d011b801ab60549037d074f041805a6016e05a3a0549032a074f05a1804a011b802),
([w220,w0,w1,w2,w3,w67,w147,w204],0x101bd5a501bd31c4805a3518e01bd71c1a05a519032871bb01bd19e405a19e4019e418019e45e01bd19e105a19e1019e11e019e12f019e11d01bd5a1c05a54905a1ab1ef05a71ab605a19e1805a19e1ab05a19e05a549032a18f6b074f6a1a01bd5a011b818919e06),
([w221,w0,w1,w2,w3,w67,w147,w204],0x101dc601dc6033b518e01dc484c061b1f90631b1f801dc601aa41801aa41801aa6401dc601aa13901aa11e01aa6101aa11d063c481dc023d549022937d0621b1ac01aa241801aa216e01aa486a06191a95b06318f6b07801aa640611891aa0624a1a),
([w0,w1,w207,w2,w208,w3,w67,w147],0x107b78306781907b6306481ed07b62b05903e78403e41803e6403e64806197807b62a0674c6a03e486a05903e78103e7b1e03e6103e618b03e11d03e61b8078254907b2937d06274f0618a481a03e2418061ab4c1a03e216e),
([w222,w0,w1,w2,w3,w67,w147,w204],0x10696d506d31c1ec0693518e06d71b0696d1b06d371bb06d41c1a069451a041832b06d471a01cf6d101cf69101cf11e01cf6d101cf11d0696d1c06954906918a19c0696d70691818a19a01cf6918a0694a0696d4906d318f6b0696806d43a1a06d11891cf06),
([w223,w0,w1,w2,w3,w67,w147,w204],0x106d5484c07b6d307b33b06d72e06d72e07b6d303e6d4803e1f19903e1f1fa03e6d2e03e6d103e13903e7b1e03e6d103e11d06d2481a023d54907b2937d06d274f03e21f19903e216e03e486a06d51a95b07b6d303e2e590603e6d1d06d3f4a1a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P 900 p.2 [])
noncomputable def b20_D7 : List StD := ([
([w57,w8,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b03280181f0181f032b01872e012c0139011e012f011d04d1c4c04d3804d1be04d71a04011d023c023d0229038203820219c05c3f),
([w224,w8,w0,w1,w2,w3,w67,w147],0x1033b071b03280181f032b01872e0139011e012f011d023d02290258021818d0219c0549032b074f04011d03f0519032a071b0181f012c023c01c4c),
([w210,w209,w0,w1,w2,w67,w147,w204],0x10519032a033b041f04180418012c0139011e011d023c023d0229023f026c04f1ba0549032804a016f01a071b071b032b05c4012f05c20189),
([w57,w209,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b0328041f041804180418012c0139011e012f011d04d1c1a04d3804d1be01a04a016f023c023d022903820382026c0189),
([w209,w0,w1,w2,w3,w67,w147,w225],0x105490328033b071b071b0328041f041804180418016f0139011e012f011d023c023d02290258023f026c060549032801a0199016f01a),
([w224,w209,w0,w1,w2,w3,w67,w147],0x1033b071b03280418041804180139011e012f011d023d02290258023f026c0549032804f05e016f04d0519032a071b041f012c023c059),
([w224,w0,w1,w2,w3,w67,w147],0x1018d3518e018d61b06371bb018d1bf401bf41801bf64018d1bf1011e31bf06171b011d41f018d23d018d229018d62018d23f018d26c018d61c061c480671b061f1c48062c1c48018d63c),
([w210,w8,w0,w1,w24,w67,w147,w204],0x10519032a033b0181f0181f0328012c0139011e016f023c023d022902184f0219c047a045f045f05c4011d03f01c4c0549032b05c4f012f05c201ea),
([w220,w8,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b03280181f0181f032b01872e012c0139011e012f011d01ab60549032b074f04011d05a2023d0229025805a20219c07f3f),
([w226,w8,w0,w1,w2,w67,w147,w204],0x10519032a033b0181f0181f032b012c0139011e011d023c023d022901ac180219c01c4c0549032b04011d03f071b071b032801872e012f025801ba4f),
([w226,w0,w1,w2,w67,w147,w204],0x101ba601ba601ac1dd301ba601ac1af401af41801ba601ac1af101af1dd1e01af11d01ba601ac23d01ac1dd2901ac1af201ac1af201ba7801ac61b01dd6301af6401af6101ac62),
([w57,w8,w1,w24,w3,w67,w147,w204],0x10519032a033b01c4c051903280181f0181f032807012c0139011e012f016f04d7a04d5f04d404d40384d011d023c023d0229038204a0219c01bc2),
([w8,w0,w1,w24,w208,w67,w147,w204],0x10519032a033b01c0518c032b0181f0181f032803e1f012c0139011e0118b016f023c023d02290218a02184f0219c047a045f045f046d05c4011d03f),
([w57,w12,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b0328041f041804180418012c0139011e012f011d04d1c4804d3804d1be02e04d44a012f023c023d0229038204a026c0382),
([w210,w12,w0,w1,w2,w67,w147,w204],0x10519032a033b041f04180418012c0139011e011d023c023d0229023f026c04f1c4805490328044a012f058071b071b032b04a012f05c205c7),
([w224,w12,w0,w1,w2,w3,w67,w147],0x1033b071b032804180418045e0139011e012f011d023d0229018d7023f026c0549032804f045e012f0580519032a071b041f012c023c01bf48),
([w227,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b032801c48051991a032b072e012c0139011e012f011d023c023d02290258023f026c01c48051cb032b072e04011d023f),
([w213,w0,w1,w24,w2,w67,w147,w204],0x10519032a033b047a045f045f071b071b032805e012c0139011e011d016f023c023d0229023f024d026c048051cb032b042e1ea07680118b018a),
([w213,w0,w1,w206,w2,w3,w67,w204],0x1032a071b0328041f041f045e0519033b071b018012c011e012f011d0139023c02290258023f02198026c048032b02e043a1a051cb0118b018a),
([w228,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b032801f6051f5f032b072e012c0139011e012f011d023c023d02290258023f026c01bf1c0519032a071b04011d023f),
([w214,w0,w1,w24,w2,w67,w147,w204],0x10519032a033b047a045f045f071b071b032805e012c0139011e011d016f023c023d0229023f024d026c01c0519032a047a071b012c023c),
([w214,w0,w1,w206,w2,w3,w67,w204],0x1032a071b0328041f041f045e0519033b071b018012c011e012f011d0139023c02290258023f02198026c01c032a071b041f0519012c023c),
([w57,w12,w1,w24,w2,w67,w147,w204],0x10519032a033b047a045f045f071b071b0328018012c0139011e011d016f04d2e04d3804d1be04d2e0384d012f023c023d022901bc3f04a026c01bc2),
([w229,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b0328041f04180418045e012c0139011e012f011d023c023d0229026023f026c01c480549032804f045e012f058),
([w0,w230,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b0328047a045f045f04199012c0139011e012f011d01c48051cb032b02e06012f023c023d02290258023f026c0258),
([w215,w0,w1,w2,w208,w3,w67,w147],0x1033b0751903280518c032b01b057a5f032b077a19901c480139011e012f0118b011d023d022902580218a023f026c0519032a076801c4804011d023f),
([w216,w0,w1,w206,w2,w3,w67,w204],0x1032a01c4c0328041f041f045e0519033b0519018012c011e012f011d0139023c02290258023f02198026c01de1c032807045e0519012f0258),
([w205,w0,w1,w24,w2,w208,w67,w147],0x1033b0518c032b045f045f041c2e075d0328079705e0139011e0118b011d016f023d0229021c2e023f024d026c0519032a01c2e047a0768012c03c),
([w205,w0,w1,w206,w2,w208,w3,w67],0x10328032b01b041f045e041f033b075d0518c018011e012f0118b011d013902290258021c2d023f02198026c032a074c5b0691c047a0519012c03c),
([w223,w205,w0,w1,w2,w3,w67,w147],0x1033b072e0328051f199032b072e0139011e012f011d023d02290258023f026c0519032a072e01f199012c03c0518c032b072e04011d023f01c68),
([w210,w0,w1,w24,w2,w67,w147,w204],0x10519032a033b047a045f045f04f1c4805190328018012c0139011e011d016f023c023d0229023f024f1a026c01c4c0549032b05c405c4f012f05c2),
([w224,w0,w1,w24,w2,w3,w67,w147],0x1033b05190328045f045f01bf2e051903280705e0139011e012f011d016f023d02290258023f024d026c0519032a01c4c047a018d1c012c023c),
([w231,w1,w24,w2,w3,w67,w147,w204],0x10519032a033b01c4c05190328047a045f045f019a2e01c48051903280705e012c0139011e012f011d016f023c023d02290258023f01c84d026c),
([w221,w0,w1,w24,w2,w67,w147,w204],0x10519032a033b047a045f045f01b60519032805e012c0139011e011d016f023c023d0229023f024d026c01c2e48051903280460797012f0258),
([w231,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b0328041f04180418045e012c0139011e012f011d01c480549037d074f0418016e01c480549037d074f0418016e02),
([w231,w1,w2,w3,w67,w147,w204],0x101c8601c860783518e01c87806781b06371bb01c86019a784019a418019a6401c86019a781019a11e019a61019a11d01c860782549022937d06274f019a2418019a216e),
([w218,w0,w1,w24,w2,w208,w67,w147],0x1033b0518c032b045f045f041c2e075190328079705e0139011e0118b011d016f023d02290218a023f024d026c0519032a0791c0794059012c023c),
([w232,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b0328041f04180418045e012c0139011e012f011d03c60549037d074f0418016e018d1c0549032a074f0418012c02),
([w222,w0,w1,w24,w2,w67,w147,w204],0x10519032a033b047a045f045f071b071b032805e012c0139011e011d016f018a1c4c0549037d0418a19a074f016e01c4c0549032b046d074f0118b02),
([w222,w0,w1,w206,w2,w3,w67,w204],0x1032a071b0328041f041f045e0519033b071b018012c011e012f011d0139018a1c4c037d074f041f0549016e0691c032b0697041f05490118b02),
([w0,w1,w2,w233,w3,w67,w147,w204],0x10519032a033b04f2e0519032801c480549037d07041f04180418045e0418012c0139011e012f016e011d023c023d022902606023f026c),
([w220,w0,w1,w2,w208,w3,w67,w147],0x1033b0751903280518c032b01b04180418045e041f0139011e012f0118b011d0549037d074f01ab1c480418016e0549032a074f01c4801bd4011b802),
([w222,w0,w1,w207,w2,w3,w67,w147],0x1033b071b032804180418045e0519032a071b01f0139011e012f011d011b80549037d074f0418018a1c4c016e0549032b074f041801c4c0118b02),
([w0,w1,w234,w2,w3,w67,w147,w204],0x10519032a033b071b071b0328047a041df041df045e01c480549037d074f018012c0139011e012f011d016e023c023d022902580219a019a20219c),
([w235,w0,w1,w2,w3,w67,w147,w204],0x10519032a033b071b071b03280181f0181f032b01872e012c0139011e012f011d03f1ab03f19803f6c03f4d03f18199016e01c48051cb032b072e0418199011d02)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P 900 p.2 [])
noncomputable def b20_D6 : List StD := ([
([w57,w210,w1,w2,w67,w147,w204],0x10519032a033b041f04180418012c0139011e011d04d1b04d704d1be04d2e012f023c023d0229023f026c05c2),
([w57,w1,w2,w3,w67,w147,w225],0x104d4c04d1be033b04d4c071b032804d48041804180418016f0139011e012f011d023c023d02290258023f026c),
([w210,w0,w1,w2,w67,w147,w225],0x105490328033b041f04180418016f0139011e011d023c023d0229023f026c071b071b032b0418012f0258),
([w227,w0,w1,w206,w3,w67,w204],0x1032a071b03280519033b071b012c011e012f0139023c0229025802198026c041f041f045e078011d023f)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P 900 p.2 [])
def b20_D5 : List StD := []
theorem b20_I5 : LevelN true b20_T 5 b20_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C6x0 : levelOK true b20_T b20_t 5 (b20_D5.map Prod.fst) ((b20_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I6 : LevelN true b20_T 6 b20_D6 := levelStep b20_B b20_W b20_I5 (chunks 16 b20_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x0 : levelOK true b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x1 : levelOK true b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C7x2 : levelOK true b20_T b20_t 6 (b20_D6.map Prod.fst) ((b20_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I7 : LevelN true b20_T 7 b20_D7 := levelStep b20_B b20_W b20_I6 (chunks 16 b20_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C7x0
  · exact b20_C7x1
  · exact b20_C7x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x0 : levelOK true b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x1 : levelOK true b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C8x2 : levelOK true b20_T b20_t 7 (b20_D7.map Prod.fst) ((b20_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I8 : LevelN true b20_T 8 b20_D8 := levelStep b20_B b20_W b20_I7 (chunks 16 b20_D8 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C8x0
  · exact b20_C8x1
  · exact b20_C8x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C9x0 : levelOK true b20_T b20_t 8 (b20_D8.map Prod.fst) ((b20_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I9 : LevelN true b20_T 9 b20_D9 := levelStep b20_B b20_W b20_I8 (chunks 16 b20_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C9x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b20_C10x0 : levelOK true b20_T b20_t 9 (b20_D9.map Prod.fst) ((b20_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b20_I10 : LevelN true b20_T 10 b20_D10 := levelStep b20_B b20_W b20_I9 (chunks 16 b20_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C10x0
  ))
theorem b20_L : LowN true b20_R b20_T 11 := lowSearch b20_B b20_I10 (by decide +kernel)
def b21_T : Nat := 0xfcecf800a0000000fcecf800a0000000
def b21_R : List Nat := [0, 1, 2, 3, 4, 5]
def b21_E : List (Nat × Nat × Nat) := [(0,28,29),(1,41,43),(2,25,29),(3,21,29),(4,13,29),(5,11,43)]
theorem b21_B : baseOK b21_T b21_R b21_E = true := by decide +kernel
theorem b21_S0 : SliceN false b21_R b21_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b21_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b21_S1 : SliceN false b21_R b21_T (0xcccccccccccccccc,8,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b21_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b21_S2 : SliceN false b21_R b21_T (0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]) := mkSlice (w:=4) b21_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b21_S3 : SliceN false b21_R b21_T (0xffff0000ffff0000,7,[0, 3, 1, 2, 5]) := mkSlice (w:=16) b21_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b21_S4 : SliceN false b21_R b21_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) b21_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b21_S5 : SliceN false b21_R b21_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S6 : SliceN false b21_R b21_T (0x2020202020202020,4,[3, 4, 5]) := mkSlice (w:=5) b21_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b21_S7 : SliceN false b21_R b21_T (0xaa00aa00aa00aa00,4,[1, 4, 2, 5]) := mkSlice (w:=9) b21_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b21_S8 : SliceN false b21_R b21_T (0xaaaa0000aaaa0000,4,[1, 3, 2, 5]) := mkSlice (w:=17) b21_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b21_S9 : SliceN false b21_R b21_T (0xc0c0c0c0c0c0c0c0,5,[0, 3, 4, 5]) := mkSlice (w:=6) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S10 : SliceN false b21_R b21_T (0xcc00cc00cc00cc00,6,[0, 2, 4, 5]) := mkSlice (w:=10) b21_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b21_S11 : SliceN false b21_R b21_T (0xf0f00000f0f00000,5,[1, 0, 3, 5]) := mkSlice (w:=20) b21_B b16_B (lower_down b16_L) (by decide +kernel)
def b21_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,8,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]),(0xffff0000ffff0000,7,[0, 3, 1, 2, 5]),(0xffffffff00000000,7,[0, 1, 2, 3, 4]),(0x8888888888888888,5,[2, 3, 4, 5]),(0x2020202020202020,4,[3, 4, 5]),(0xaa00aa00aa00aa00,4,[1, 4, 2, 5]),(0xaaaa0000aaaa0000,4,[1, 3, 2, 5]),(0xc0c0c0c0c0c0c0c0,5,[0, 3, 4, 5]),(0xcc00cc00cc00cc00,6,[0, 2, 4, 5]),(0xf0f00000f0f00000,5,[1, 0, 3, 5])]
theorem b21_Y : ∀ s ∈ b21_Z, SliceN false b21_R b21_T s := by
  unfold b21_Z
  simp only [List.forall_mem_cons]
  exact ⟨b21_S0,b21_S1,b21_S2,b21_S3,b21_S4,b21_S5,b21_S6,b21_S7,b21_S8,b21_S9,b21_S10,b21_S11,by simp⟩
def b21_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[]),(4,[]),(6,[]),(11,[]),(4,[(0,0,2)]),(10,[]),(7,[]),(3,[(0,0,1)]),(5,[]),(8,[]),(1,[(0,0,3)]),(4,[(0,0,4)]),(3,[(0,0,4)]),(3,[(0,2,4)]),(4,[(0,2,3)]),(9,[]),(1,[(0,1,3)]),(0,[(0,2,4)]),(2,[(0,3,4)]),(3,[(0,1,4)]),(1,[(0,3,4)]),(10,[(0,2,3)]),(10,[(0,0,1)]),(1,[(0,0,1),(0,3,5)]),(1,[(0,0,1),(0,4,5)]),(4,[(0,0,3)]),(1,[(0,0,3),(0,3,4)]),(0,[(0,3,4)]),(4,[(0,2,4)]),(10,[(0,1,3)]),(4,[(0,3,4)]),(10,[(0,1,2)]),(4,[(0,2,3),(1,1,5)]),(10,[(1,1,3)])]
def b21_t : Tabs := (b21_C.map (mkCut false b21_Z),[(50,52),(44,57),(43,42),(44,39),(53,52),(50,39),(44,15),(29,30),(43,57),(43,39),(53,57),(29,57),(43,15),(44,52),(50,42),(50,27),(29,23),(43,27),(29,15),(50,57),(44,42),(53,23),(53,39),(50,23),(29,27),(44,30)],[(43,52,57,50,39,44),(53,42,57,44,39,50),(50,15,39,29,23,43),(44,27,42,29,15,43),(53,27,57,29,23,50),(50,15,39,29,23,44),(43,52,42,53,57,50),(29,42,23,43,15,50),(29,42,23,44,15,50)],[[]])
theorem b21_W : TabsP false b21_R b21_T b21_t := ⟨cutsGood b21_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b21_P : List Nat := [5,256,331,259,257,253,270,258,310,252,260,254,269,251,8,255,263,264,265,262,261,266,268,6,267,274,271,312,4,2,3,1,275,17,272,31,14,33,7,316,28,0,315,276,25,16,22,314,273,32,9,11,311,313,24,34,13,23,18,10,15,12,35,20,21,26,317,318,29,36,27,30,19]
noncomputable def b21_D9 : List StD := ([
([w0,w1,w2,w3,w67,w147],0x102f3d1d302e1b393d302a2b3f302c4829301a248301b2d48305a5305a405a1e05a1e0563e183026283e301c6283e301a486305a1e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P 900 p.2 [])
noncomputable def b21_D8 : List StD := ([
([w8,w0,w1,w2,w3,w67,w147],0x102f4f1d1902e391b4f302a2b38190482930481a0481b30140140140481a03e5303e603e1c303e03e1e1012930123011b300145a0),
([w12,w0,w1,w2,w3,w67,w147],0x102f1d27c6e01f2e301f1c02c2913c01a21301f2d301f5301f401f1c01f403e5303e2303e03e1a303e28056d3d301d23f6d6b3001a16d301f1e0),
([w68,w0,w1,w2,w3,w67,w147],0x103f29302e391b4d6803f202c291903f201b2d130795307940791e079403e5303e03e1c303e603e1e7902f193d300391b1f197e301a11930415a6c0),
([w236,w0,w1,w2,w3,w67,w147],0x103d503d2e02a2b197d03d2e01a21901b2d15b03d501d46c103976c101e6c2c103e03e2303e1c303e1a303e18002193f301c6d1f302c1193076c10),
([w0,w237,w2,w3,w67,w147],0x103d503d4b02a2b5e303d2c301a25e301b2d13004125e01c711f01e13b03d5021861301c1f28301a1186071186),
([w0,w1,w24,w2,w3,w67,w147],0x102f4a1d5801f2e301f1b048293048230480293d3c4a301d2385830001f5301f401f70482d01f4055b18602386301f28304863018613c301f1e),
([w0,w1,w151,w2,w3,w67,w147],0x103f29302e58391b03f20482930480481b303829300381b3005199303f41039717b0483b03841051918603f201c1828130483b0386301871),
([w0,w1,w206,w2,w3,w67,w147],0x103d2903d2e02a2b3819048048230481b30023819301b3c1f3003d1301d417b039717b0482c01e17b03d2e023861901c3c18280486301828119301871),
([w0,w1,w2,w72,w3,w67,w147],0x103f29301f2e303f02f193d30002c291903f201f1b01a3819301f5303f6901f1c01f401f4051918603f201f1c0186193e301a3861901f1e),
([w0,w1,w2,w238,w3,w67,w147],0x103d1d303d01f23002b3f6d5f3003d2e01a25801f2d302c4868189303d4b01f401f3901f1e01f403d2e026818601f28301861886d301a186188301f1e),
([w0,w1,w2,w3,w239,w67,w147],0x103f0003d39303f1b302a1f196f303d2903f3b302c3819301b2d5807a53d07a407a407a1e07a403d503f6301828193e301c6e182801a3861901877a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P 900 p.2 [])
noncomputable def b21_D7 : List StD := ([
([w209,w0,w1,w2,w3,w67,w147],0x102f1d202e1902a2b0291901a201b2d054101d401c703b1e05190262801c5d01a1071029190191d200015a5d0),
([w240,w0,w1,w2,w3,w67,w147],0x102f1902e391b02a2b0291901a201b3b305410418a039703b1e0519023801c6301a10718a0193a00191f1b0015a18a0),
([w241,w0,w1,w2,w3,w67,w147],0x102f4f02e4f02a2b02c2901a201b3c054f01d4039703b1e054f0218601c3c01a101870021901b6b190015a18f0),
([w8,w12,w1,w2,w3,w67,w147],0x102f1d202e1c18b02a2b0293c01a2015d3054101d401c703b1e0565b01d6238001a10710293c0228301c5d00141f05d),
([w8,w236,w1,w2,w3,w67,w147],0x104f502e4f02a2b03a4f01a201b5b054f01d4039703b1e00263801c5b01a1071054f021901b18190018104f),
([w8,w0,w1,w24,w3,w67,w147],0x102f1d202e1b18c02b1b5d0293b3c01a1d20054101d407103b45d055b0261015d301a610710293c022d301b2d05d0141f0),
([w8,w0,w1,w206,w3,w67,w147],0x102f4f02e4f02a2b001a201b3c04f101d4039703b1e03a4f026101c3c01a6107102c29021901b491904f01490),
([w8,w0,w1,w2,w238,w3,w67,w147],0x101d3a02e02b002b003a01a018c03c04b01d0390703b03a02018b05b01a0703a020391901190041f0),
([w76,w0,w1,w2,w3,w67,w147],0x102f1902e1902a2b02c2901a201b2d0519046901c70491e0519027c01c62801a6280762802f190001a19045a10),
([w242,w0,w1,w2,w3,w67,w147],0x1059502e5902a2b02c3a01a202d5b0545901d403970491e051828026801c182801a5b0187006d3f1d002c19075a10),
([w12,w68,w1,w2,w3,w67,w147],0x102f26e02e1c6802a2b02c2901a202d1c30543042101c70491e02f283c007c1f7e01a28304286c0566807c2001a61076107c),
([w12,w236,w1,w2,w3,w67,w147],0x1059502e5902a2b02c3a01a202d5b055901d401c70491e002283c01c286b02c3c07286c055901d21819001a190187059),
([w12,w0,w237,w2,w3,w67,w147],0x105950594b02a2b02c101a202d10046901c703b1e0559022830101a1071055901d25e19001a10710),
([w12,w0,w1,w24,w2,w67,w147],0x102f1d20293c022d30291c3c02a1d20054101d401e101c41f055b022830128301c281071051b5b01d1b23801b2d010710),
([w12,w0,w1,w151,w2,w3,w67,w147],0x102f02e02a02901a01c303a002a0050401c03b01e050201c01a02830705023f001a06b19070),
([w12,w0,w1,w2,w238,w67,w147],0x10591d6e002a2b02c3a01a202c3c04b5901d401c70491e03a59026801c2818801a2818b071f02e5901d23919018801a1903970),
([w243,w0,w1,w2,w3,w67,w147],0x102f4d02e4d02a2b02c2901a201b2d054d01d403970491e054d027d01c3c01a1860187000191f3902c19045a10),
([w68,w236,w1,w2,w3,w67,w147],0x107d54d02e4d02a2b02c3a01a201b2d054d042103970491e0027d01c66802c61076103a4d0019181b01a19018407d),
([w68,w0,w237,w2,w3,w67,w147],0x105e54d04d4b02a2b02c101a201b2d004101c703b1e054d05e01c6301a107104d500191f1b01a10410),
([w68,w0,w1,w24,w2,w3,w67,w147],0x102f02e02b0290201b029023f0005040701e0479050201b3062d063e0702f001b1f02d307e19040),
([w68,w0,w1,w2,w3,w239,w147],0x1004d396e02a2b02c2902c201b2d054d0418d03970491e054d02619801c6e01a63807618d02f4d04d0191d1b01a1901d40),
([w0,w237,w24,w2,w3,w67,w147],0x104a504a4b02b1b1f04a1302580104a4b01d219000046907101e101583054a02186012801186016071),
([w0,w237,w151,w2,w3,w67,w147],0x105c4c04c4b02a2b04c1305e01b5805c3d4c002a1f190004101c703b1e01e105186025e01c182801a1016071),
([w0,w237,w206,w2,w3,w67],0x102a2b196a0123011b305c21901b3c54b0012f01290129011e0160128014960118013a),
([w0,w237,w2,w72,w3,w67,w147],0x105c4e04e4b05e05c3d4e0002c1901a201b2d01a190046901c7046d03b1e05186025e01c1f01918601a18607186),
([w0,w1,w244,w2,w3,w67,w147],0x102f1902e1902a2b0291901a201b2d05c190000519046901c703b1e045a17805186023801c182801a380191860187),
([w0,w1,w245,w2,w3,w67,w147],0x102f4a02e4a02b391b02c29026801b2d003c3f1d0004b4a01d403970491e06a403a4a0218606a283c018963c03c183e0187),
([w0,w1,w24,w151,w3,w67,w147],0x102f5802e5802b3805c2d3c002d380293b6801a238007805580478077801e7803b4780518602380782830386301a1860187),
([w0,w1,w24,w206,w3,w67,w147],0x102f4a02e4a02b1b6a0022d3c01b2d02c2901d219004a04a1301d4076a01e6a04946a03a4a0218606a283c03c1828049618190187),
([w0,w1,w24,w2,w238,w67,w147],0x104a1d58002b1b3803a4a025801b2d04a3a01d2190189004b4a01d4071f01e1f03941f03a4a021860181b65b0189618c039618190187),
([w0,w1,w246,w2,w3,w67,w147],0x102f4c02e4c02a2b02c2901a201b3c0002a6b190054c01d403970491e01e5a1054c023801c182801a3801918280187),
([w0,w1,w151,w206,w3,w67,w147],0x102f4c02e4c02a2b001a201b3b6802c3a002a491904c04c130421039703b1e0491e03a4c023801c182801a18280386190187),
([w0,w1,w151,w2,w3,w239,w147],0x1004c395802a2b0294c01a201b5805c4c04c02a1d190054c0421039703b1e01d1e054c02182801c182801a380386190187),
([w0,w1,w2,w247,w3,w67,w147],0x102f4e02e4e02a2b00002c2901a201b2d02c19054e01d40397046f0491e054e025f01c6f019183e01a1860187),
([w0,w1,w2,w72,w238,w67,w147],0x105f4e3002a2b02e4e005f02c3a01a202c1b01a1904b4e046901c703940491e03a4e025f01c18601939601a1860187),
([w0,w1,w2,w72,w3,w239,w147],0x1004e6f302a2b02f4e04e002c2902c201b2d01a19054e046901c701d40491e054e02182801c6f0191d601a1860187),
([w0,w1,w2,w238,w3,w239,w67],0x1005f6f302e396f02f1d5f05f001a5802c3a02d5802c2901d4044b03970570491e05f66e03a182806f286e0518601a1860187)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P 900 p.2 [])
noncomputable def b21_D6 : List StD := ([
([w240,w12,w1,w2,w3,w67,w147],0x102f02e02a02901a01c3050401c03b050638001a0703a001c6b0046c066b),
([w240,w0,w1,w24,w3,w67,w147],0x102f02e02b02901a005040703b050201b301a0703a002d03b6b047b0),
([w8,w12,w1,w24,w67,w147],0x102f1d20291c3c02a1d2054101d401c45d051b5b01d1b238010710293c0228305d0141f05d),
([w12,w68,w237,w2,w3,w67,w147],0x105c054b02a02c01a02d00401c03b054b001c1f01a0405065e001a07065e),
([w12,w68,w1,w24,w2,w67,w147],0x102f0290202902a0050401e01c02f0028301c7e040501b3801b010701b1f),
([w12,w0,w1,w24,w151,w67,w147],0x102f05c002902a02a050401e01c0502028301c070501b3802d01a070),
([w0,w2,w248,w3,w67,w147],0x105c7f07f4b02b1b18e07f4b0469010293b7f023b2d01b2d01e3b2d051860218601c182807182801186),
([w0,w237,w24,w206,w3,w67],0x102b1b6a05c201b2d01d219004a02f6902e106a029102186012805182801603a1),
([w0,w237,w151,w206,w3,w67],0x102a2b05c201b54b002a491904c02f101c2e03b1e03a10218601c182805182801603a1),
([w0,w1,w2,w72,w238,w239],0x105f04e05f02c3a02c2901a19044b05701d40491e03a1828051860191d601a1860187)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P 900 p.2 [])
noncomputable def b21_D5 : List StD := ([
([w240,w12,w1,w24,w67,w147],0x102f02902a050401c0501b3801a0703a001c6b041f02d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P 900 p.2 [])
def b21_D4 : List StD := []
theorem b21_I4 : LevelN false b21_T 4 b21_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C5x0 : levelOK false b21_T b21_t 4 (b21_D4.map Prod.fst) ((b21_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b21_I5 : LevelN false b21_T 5 b21_D5 := levelStep b21_B b21_W b21_I4 (chunks 16 b21_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C6x0 : levelOK false b21_T b21_t 5 (b21_D5.map Prod.fst) ((b21_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b21_I6 : LevelN false b21_T 6 b21_D6 := levelStep b21_B b21_W b21_I5 (chunks 16 b21_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C6x0
  ))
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
theorem b21_I8 : LevelN false b21_T 8 b21_D8 := levelStep b21_B b21_W b21_I7 (chunks 16 b21_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C8x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b21_C9x0 : levelOK false b21_T b21_t 8 (b21_D8.map Prod.fst) ((b21_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b21_I9 : LevelN false b21_T 9 b21_D9 := levelStep b21_B b21_W b21_I8 (chunks 16 b21_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C9x0
  ))
theorem b21_L : LowN false b21_R b21_T 10 := lowSearch b21_B b21_I9 (by decide +kernel)
def b22_T : Nat := 0xfffafc00fffafc00fffafc00fffafc00
def b22_R : List Nat := [0, 1, 2, 3, 4]
def b22_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b22_B : baseOK b22_T b22_R b22_E = true := by decide +kernel
theorem b22_S0 : SliceN true b22_R b22_T (0x55555555,5,[1, 2, 4, 3]) := mkSlice (w:=0) b22_B b16_B b16_L (by decide +kernel)
def b22_Z : List SliceD := [(0x55555555,5,[1, 2, 4, 3])]
theorem b22_Y : ∀ s ∈ b22_Z, SliceN true b22_R b22_T s := by
  unfold b22_Z
  simp only [List.forall_mem_cons]
  exact ⟨b22_S0,by simp⟩
def b22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b22_t : Tabs := (b22_C.map (mkCut true b22_Z),[],[],[[]])
theorem b22_W : TabsP true b22_R b22_T b22_t := ⟨cutsGood b22_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b22_P : List Nat := [0]
noncomputable def b22_D5 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b22_P 900 p.2 [])
def b22_D4 : List StD := []
theorem b22_I4 : LevelN true b22_T 4 b22_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b22_C5x0 : levelOK true b22_T b22_t 4 (b22_D4.map Prod.fst) ((b22_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b22_I5 : LevelN true b22_T 5 b22_D5 := levelStep b22_B b22_W b22_I4 (chunks 16 b22_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b22_C5x0
  ))
theorem b22_L : LowN true b22_R b22_T 6 := lowSearch b22_B b22_I5 (by decide +kernel)
def b23_T : Nat := 0xffecf000ffecf000ffecf000ffecf000
def b23_R : List Nat := [0, 1, 2, 3, 4]
def b23_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b23_B : baseOK b23_T b23_R b23_E = true := by decide +kernel
theorem b23_S0 : SliceN true b23_R b23_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b23_B b16_B b16_L (by decide +kernel)
def b23_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b23_Y : ∀ s ∈ b23_Z, SliceN true b23_R b23_T s := by
  unfold b23_Z
  simp only [List.forall_mem_cons]
  exact ⟨b23_S0,by simp⟩
def b23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b23_t : Tabs := (b23_C.map (mkCut true b23_Z),[],[],[[]])
theorem b23_W : TabsP true b23_R b23_T b23_t := ⟨cutsGood b23_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b23_P : List Nat := [0]
noncomputable def b23_D5 : List StD := ([
([w0,w1,w2,w3,w67],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b23_P 900 p.2 [])
def b23_D4 : List StD := []
theorem b23_I4 : LevelN true b23_T 4 b23_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b23_C5x0 : levelOK true b23_T b23_t 4 (b23_D4.map Prod.fst) ((b23_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b23_I5 : LevelN true b23_T 5 b23_D5 := levelStep b23_B b23_W b23_I4 (chunks 16 b23_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b23_C5x0
  ))
theorem b23_L : LowN true b23_R b23_T 6 := lowSearch b23_B b23_I5 (by decide +kernel)
def b24_T : Nat := 0xfaa8f8a8faa8c888f8a8f888a8a88888
def b24_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,36,44),(4,5,21),(5,12,44),(6,14,78)]
theorem b24_B : baseOK b24_T b24_R b24_E = true := by decide +kernel
theorem b24_S0 : SliceN false b24_R b24_T (0x33333333333333333333333333333333,10,[6, 5, 4, 0, 3, 2]) := mkSlice (w:=0) b24_B b21_B b21_L (by decide +kernel)
theorem b24_S1 : SliceN false b24_R b24_T (0xff00ff00ff00ff00ff00ff00ff00ff00,8,[4, 6, 5, 1, 0, 2]) := mkSlice (w:=8) b24_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b24_S2 : SliceN false b24_R b24_T (0xffff0000ffff0000ffff0000ffff0000,8,[5, 6, 1, 3, 2, 0]) := mkSlice (w:=16) b24_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b24_S3 : SliceN false b24_R b24_T (0xffffffff00000000ffffffff00000000,9,[4, 6, 1, 3, 2, 0]) := mkSlice (w:=32) b24_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b24_S4 : SliceN false b24_R b24_T (0xffffffffffffffff0000000000000000,8,[5, 4, 1, 3, 2, 0]) := mkSlice (w:=64) b24_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b24_S5 : SliceN false b24_R b24_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[5, 6, 4, 2, 1]) := mkSlice (w:=9) b24_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b24_S6 : SliceN false b24_R b24_T (0xaaaaaaaa00000000aaaaaaaa00000000,7,[3, 4, 6, 2, 1]) := mkSlice (w:=33) b24_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b24_S7 : SliceN false b24_R b24_T (0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 5, 2, 4, 1]) := mkSlice (w:=65) b24_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b24_S8 : SliceN false b24_R b24_T (0x30303030303030303030303030303030,7,[6, 0, 3, 5, 4]) := mkSlice (w:=4) b24_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b24_S9 : SliceN false b24_R b24_T (0x33003300330033003300330033003300,7,[0, 6, 5, 4, 2]) := mkSlice (w:=8) b24_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b24_S10 : SliceN false b24_R b24_T (0x33330000333300003333000033330000,7,[5, 6, 3, 0, 2]) := mkSlice (w:=16) b24_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b24_S11 : SliceN false b24_R b24_T (0x33333333000000003333333300000000,8,[4, 6, 0, 3, 2]) := mkSlice (w:=32) b24_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b24_S12 : SliceN false b24_R b24_T (0x33333333333333330000000000000000,7,[5, 4, 0, 3, 2]) := mkSlice (w:=64) b24_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b24_S13 : SliceN false b24_R b24_T (0xf0f00000f0f00000f0f00000f0f0,7,[6, 0, 3, 5, 1]) := mkSlice (w:=4) b24_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b24_S14 : SliceN false b24_R b24_T (0xff000000ff000000ff000000ff00,5,[6, 0, 5, 2, 1]) := mkSlice (w:=8) b24_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b24_S15 : SliceN false b24_R b24_T (0xff000000ff000000ff000000ff000000,6,[1, 5, 6, 2, 0]) := mkSlice (w:=24) b24_B b22_B (lower_down b22_L) (by decide +kernel)
theorem b24_S16 : SliceN false b24_R b24_T (0xff00ff0000000000ff00ff00,6,[4, 2, 6, 1, 0]) := mkSlice (w:=8) b24_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b24_S17 : SliceN false b24_R b24_T (0xff00ff00ff00ff00,5,[4, 1, 5, 2, 0]) := mkSlice (w:=8) b24_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b24_S18 : SliceN false b24_R b24_T (0xff00ff00ff00ff000000000000000000,5,[5, 1, 4, 0, 2]) := mkSlice (w:=72) b24_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b24_S19 : SliceN false b24_R b24_T (0xffff000000000000ffff000000000000,6,[6, 1, 3, 2, 0]) := mkSlice (w:=48) b24_B b23_B (lower_down b23_L) (by decide +kernel)
theorem b24_S20 : SliceN false b24_R b24_T (0xffff00000000000000000000,5,[1, 2, 3, 0]) := mkSlice (w:=80) b24_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b24_S21 : SliceN false b24_R b24_T (0xffffffff00000000,5,[4, 1, 3, 2, 0]) := mkSlice (w:=32) b24_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b24_S22 : SliceN false b24_R b24_T (0xffffffff000000000000000000000000,6,[4, 1, 3, 2, 0]) := mkSlice (w:=96) b24_B b23_B (lower_down b23_L) (by decide +kernel)
def b24_Z : List SliceD := [(0x33333333333333333333333333333333,10,[6, 5, 4, 0, 3, 2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[4, 6, 5, 1, 0, 2]),(0xffff0000ffff0000ffff0000ffff0000,8,[5, 6, 1, 3, 2, 0]),(0xffffffff00000000ffffffff00000000,9,[4, 6, 1, 3, 2, 0]),(0xffffffffffffffff0000000000000000,8,[5, 4, 1, 3, 2, 0]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[5, 6, 4, 2, 1]),(0xaaaaaaaa00000000aaaaaaaa00000000,7,[3, 4, 6, 2, 1]),(0xaaaaaaaaaaaaaaaa0000000000000000,5,[3, 5, 2, 4, 1]),(0x30303030303030303030303030303030,7,[6, 0, 3, 5, 4]),(0x33003300330033003300330033003300,7,[0, 6, 5, 4, 2]),(0x33330000333300003333000033330000,7,[5, 6, 3, 0, 2]),(0x33333333000000003333333300000000,8,[4, 6, 0, 3, 2]),(0x33333333333333330000000000000000,7,[5, 4, 0, 3, 2]),(0xf0f00000f0f00000f0f00000f0f0,7,[6, 0, 3, 5, 1]),(0xff000000ff000000ff000000ff00,5,[6, 0, 5, 2, 1]),(0xff000000ff000000ff000000ff000000,6,[1, 5, 6, 2, 0]),(0xff00ff0000000000ff00ff00,6,[4, 2, 6, 1, 0]),(0xff00ff00ff00ff00,5,[4, 1, 5, 2, 0]),(0xff00ff00ff00ff000000000000000000,5,[5, 1, 4, 0, 2]),(0xffff000000000000ffff000000000000,6,[6, 1, 3, 2, 0]),(0xffff00000000000000000000,5,[1, 2, 3, 0]),(0xffffffff00000000,5,[4, 1, 3, 2, 0]),(0xffffffff000000000000000000000000,6,[4, 1, 3, 2, 0])]
theorem b24_Y : ∀ s ∈ b24_Z, SliceN false b24_R b24_T s := by
  unfold b24_Z
  simp only [List.forall_mem_cons]
  exact ⟨b24_S0,b24_S1,b24_S2,b24_S3,b24_S4,b24_S5,b24_S6,b24_S7,b24_S8,b24_S9,b24_S10,b24_S11,b24_S12,b24_S13,b24_S14,b24_S15,b24_S16,b24_S17,b24_S18,b24_S19,b24_S20,b24_S21,b24_S22,by simp⟩
def b24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(0,[(0,3,5)]),(1,[]),(13,[]),(2,[]),(6,[]),(4,[]),(8,[]),(0,[(0,3,4)]),(9,[]),(15,[]),(0,[(0,2,3)]),(10,[]),(11,[]),(16,[]),(20,[]),(0,[(0,0,3)]),(12,[]),(0,[(0,4,5)]),(3,[(0,3,4)]),(3,[(1,3,4)]),(0,[(0,2,5)]),(3,[(0,0,4)]),(19,[]),(0,[(0,1,5)]),(0,[(0,0,5)]),(3,[(0,1,4)]),(22,[]),(0,[(0,2,4)]),(3,[(0,0,3)]),(0,[(0,0,4)]),(3,[(0,1,3)]),(0,[(0,0,2)]),(3,[(0,0,1)]),(0,[(0,3,5),(0,4,6)]),(2,[(0,4,5)]),(1,[(0,4,5)]),(6,[(0,0,3)]),(13,[(0,1,2)]),(9,[(0,0,4)]),(14,[]),(6,[(1,0,3)]),(17,[]),(18,[]),(10,[(0,3,4)]),(11,[(0,2,4)]),(13,[(0,1,3)]),(0,[(0,3,5),(0,0,6)]),(21,[]),(6,[(0,2,3)]),(13,[(0,0,1)]),(4,[(0,4,5)]),(12,[(0,2,4)]),(13,[(1,0,1)]),(0,[(0,3,5),(0,3,4)]),(0,[(0,3,5),(0,0,3)]),(4,[(0,3,4)]),(0,[(0,3,5),(0,4,5)]),(13,[(0,2,3)]),(0,[(0,3,5),(0,0,4)]),(13,[(0,0,2)]),(13,[(0,0,3)]),(6,[(0,0,2)]),(8,[(0,0,2)]),(5,[]),(8,[(1,0,2)]),(6,[(1,0,2)]),(0,[(0,3,4),(0,5,6)]),(8,[(0,1,2)]),(0,[(0,3,4),(0,2,6)]),(4,[(0,3,5)]),(11,[(0,2,3)]),(0,[(0,3,4),(0,0,6)]),(12,[(0,2,3)]),(0,[(0,3,4),(0,2,3)]),(0,[(0,3,4),(0,0,3)]),(0,[(0,3,4),(0,4,5)]),(0,[(0,3,4),(0,2,5)]),(0,[(0,3,4),(0,1,5)]),(0,[(0,3,4),(0,0,5)]),(0,[(0,3,4),(0,0,2)]),(13,[(1,1,2)]),(9,[(0,3,4)]),(9,[(0,2,4)]),(15,[(0,1,3)]),(9,[(0,1,4)]),(7,[]),(8,[(1,1,2)]),(9,[(0,1,3)]),(0,[(0,2,3),(0,0,3)]),(11,[(0,0,2)]),(0,[(0,2,3),(0,0,4)]),(9,[(0,0,3)]),(13,[(1,0,2)]),(10,[(0,2,4)]),(8,[(1,1,4)]),(10,[(0,1,4)]),(10,[(0,1,2)]),(11,[(0,1,2)]),(11,[(0,3,4)]),(6,[(0,1,3)]),(11,[(0,0,4)]),(11,[(0,1,4)]),(6,[(0,0,1)]),(11,[(0,0,3)]),(11,[(0,1,3)]),(0,[(0,0,3),(0,5,6)]),(8,[(0,0,1)]),(0,[(0,0,3),(0,4,6)]),(9,[(0,0,1)]),(0,[(0,0,3),(0,2,6)]),(6,[(0,1,2)]),(0,[(0,0,3),(0,4,5)]),(0,[(0,0,3),(0,2,5)]),(0,[(0,0,3),(0,1,5)]),(0,[(0,0,3),(0,0,5)]),(0,[(0,0,3),(0,2,4)]),(0,[(0,0,3),(0,0,4)]),(12,[(0,3,4)]),(8,[(1,0,1)]),(12,[(0,1,4)]),(12,[(0,0,4)]),(12,[(0,1,3)]),(0,[(0,4,5),(0,3,6)]),(0,[(0,4,5),(1,3,6)]),(0,[(0,4,5),(0,0,6)]),(0,[(0,4,5),(0,0,4)]),(3,[(0,3,4),(0,1,3)]),(3,[(1,3,4),(0,0,6)]),(3,[(1,3,4),(0,1,6)]),(0,[(0,2,5),(0,0,4)]),(0,[(0,1,5),(0,3,6)]),(0,[(0,1,5),(1,3,6)]),(13,[(1,1,3)]),(0,[(0,1,5),(0,4,6)]),(8,[(1,2,3)]),(13,[(1,2,3)]),(10,[(0,0,4)]),(0,[(0,1,5),(0,0,6)]),(8,[(1,0,3)]),(0,[(0,1,5),(0,0,4)]),(0,[(0,0,5),(0,3,6)]),(0,[(0,0,5),(1,3,6)]),(0,[(0,0,5),(0,4,6)]),(3,[(0,1,4),(1,3,6)]),(0,[(0,0,5),(0,0,4)]),(8,[(0,2,3)]),(0,[(0,0,4),(0,3,6)]),(9,[(1,0,1)]),(0,[(0,0,4),(1,3,6)]),(0,[(0,0,4),(0,5,6)]),(0,[(0,0,4),(0,2,6)]),(0,[(0,3,5),(0,4,6),(1,0,7)]),(13,[(0,1,2),(1,0,5)]),(0,[(0,3,5),(0,4,6),(0,0,7)]),(0,[(0,3,5),(0,0,6),(1,4,7)]),(0,[(0,3,5),(0,0,6),(0,0,4)]),(0,[(0,3,5),(0,3,4),(0,4,5)]),(0,[(0,3,5),(0,4,5),(0,0,4)]),(11,[(0,2,4),(1,3,5)]),(0,[(0,3,5),(0,0,4),(1,6,7)]),(9,[(1,0,4)]),(8,[(1,0,2),(0,3,5)]),(0,[(0,3,4),(0,5,6),(1,0,7)]),(0,[(0,3,4),(0,0,6),(0,4,5)]),(0,[(0,3,4),(0,0,6),(0,1,5)]),(0,[(0,3,4),(0,0,6),(0,0,5)]),(0,[(0,3,4),(0,2,5),(1,6,7)]),(20,[(1,0,1)]),(11,[(0,2,3),(1,4,5)]),(0,[(0,3,4),(0,1,5),(1,6,7)]),(0,[(0,3,4),(0,0,5),(1,6,7)]),(13,[(1,1,2),(0,3,5)]),(8,[(1,1,2),(0,0,5)]),(9,[(1,1,4)]),(13,[(1,1,2),(0,0,5)]),(11,[(0,0,2),(1,3,5)]),(0,[(0,2,3),(0,0,4),(1,6,7)]),(6,[(0,1,3),(1,4,5)]),(8,[(0,0,1),(1,2,5)]),(0,[(0,0,3),(0,4,5),(1,6,7)]),(13,[(0,0,1),(1,2,5)]),(0,[(0,0,3),(0,4,5),(0,0,7)]),(0,[(0,0,3),(0,4,5),(0,0,4)]),(6,[(1,0,3),(0,1,5)]),(0,[(0,0,3),(0,2,5),(1,6,7)]),(6,[(1,2,3)]),(0,[(0,0,3),(0,1,5),(1,6,7)]),(0,[(0,0,3),(0,1,5),(0,0,4)]),(11,[(0,1,2),(0,1,3)]),(0,[(0,4,5),(0,3,6),(1,0,7)]),(0,[(0,4,5),(1,3,6),(0,1,7)]),(0,[(0,4,5),(1,3,6),(0,0,7)]),(11,[(0,3,4),(1,2,5)]),(13,[(0,2,3),(1,1,5)]),(6,[(0,0,3),(1,4,5)]),(13,[(0,2,3),(1,4,5)]),(6,[(0,0,3),(1,1,5)]),(13,[(0,2,3),(1,0,5)]),(3,[(0,3,4),(1,1,6)]),(0,[(0,4,5),(0,0,6),(1,3,7)]),(8,[(0,0,2),(1,1,5)]),(13,[(0,0,2),(1,1,5)]),(13,[(1,0,2),(0,3,5)]),(11,[(0,3,4),(0,1,3)]),(8,[(1,1,3)]),(13,[(0,1,4)]),(0,[(0,2,5),(0,3,6)]),(13,[(1,1,4)]),(0,[(0,2,5),(1,3,6)]),(13,[(0,2,4)]),(0,[(0,2,5),(0,4,6)]),(13,[(1,2,4)]),(13,[(0,3,4)]),(13,[(0,0,4)]),(0,[(0,2,5),(0,0,6)]),(13,[(1,0,4)]),(11,[(0,0,4),(1,3,5)]),(0,[(0,2,5),(0,0,4),(1,6,7)]),(6,[(1,1,3),(0,2,5)]),(8,[(0,0,3)]),(3,[(0,1,3),(1,4,6)]),(0,[(0,1,5),(1,3,6),(0,4,7)]),(0,[(0,1,5),(1,3,6),(0,0,7)]),(0,[(0,1,5),(0,4,6),(1,3,7)]),(8,[(1,2,3),(0,0,5)]),(13,[(1,2,3),(0,0,5)]),(8,[(1,0,3),(0,2,5)]),(0,[(0,1,5),(0,0,4),(1,6,7)]),(0,[(0,0,5),(0,4,6),(1,3,7)]),(6,[(0,2,3),(1,4,5)]),(6,[(0,2,3),(1,1,5)]),(11,[(0,1,4),(1,3,5)]),(11,[(0,1,4),(0,1,3)]),(9,[(1,0,1),(0,3,5)]),(0,[(0,0,4),(1,3,6),(0,2,7)]),(0,[(0,0,4),(0,5,6),(1,3,7)]),(9,[(0,0,4),(1,1,5)]),(9,[(1,1,4),(0,3,5)]),(13,[(1,1,2),(0,4,5)]),(0,[(0,0,3),(0,4,5),(1,6,7),(0,0,4)]),(13,[(1,0,1),(0,4,5)]),(12,[(0,3,4),(1,2,5)]),(13,[(0,1,4),(1,2,5)]),(13,[(0,1,4),(1,0,5)]),(13,[(1,1,4),(0,0,5)]),(0,[(0,2,5),(1,3,6),(0,0,7)]),(13,[(0,3,4),(1,0,5)]),(13,[(1,0,4),(0,1,5)]),(18,[(1,1,2)])]
def b24_t : Tabs := (b24_C.map (mkCut false b24_Z),[(3,37),(3,30),(44,57),(44,37),(92,77),(3,118),(44,77),(78,30),(89,57),(3,57),(3,77),(21,57),(89,113),(89,77),(21,113),(21,77),(44,118),(101,77),(101,37),(21,37),(44,30),(78,122),(44,105),(21,30),(78,118),(21,118),(78,77),(101,113),(89,105),(3,122),(3,113),(44,122),(92,30),(92,122),(101,105),(89,122),(3,105),(92,118),(101,118)],[(89,118,122,3,113,44),(21,105,57,101,37,89),(89,30,122,3,57,78),(78,57,77,3,122,44),(78,37,77,3,118,44),(101,30,118,3,77,44),(89,37,113,44,77,21),(21,122,30,3,57,44),(21,105,113,44,37,89),(21,122,30,3,57,78),(78,113,77,3,118,89),(78,105,77,3,122,44),(89,37,77,21,57,101),(78,37,77,3,30,101),(78,57,77,3,30,89),(78,57,77,3,122,21),(78,37,77,3,122,44),(78,37,77,3,122,101),(78,113,77,3,30,89),(101,122,118,89,105,44),(101,57,37,89,105,44)],[[]])
theorem b24_W : TabsP false b24_R b24_T b24_t := ⟨cutsGood b24_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b24_P : List Nat := [252,257,251,266,267,260,258,271,256,262,261,331,16,259,254,6,253,15,264,270,268,8,4,263,255,277,269,265,275,274,3,311,282,43,310,7,61,283,273,272,64,65,5,84,280,87,314,11,313,39,51,108,63,69,10,83,279,122,312,38,138,86,50,82,49,59,285,315,1,98,14,37,66,32,110,278,95,57,88,286,62,120,13,44,28,106,119,40,179,121,18,94,54,284,20,24,97,316,101,169,100,103,67,0,71,102,41,47,281,27,89,174,163,176,46,99,276,42,85,72,112,22,319,93,104,17,45,139,35,48,9,31,126,287,52,36,134,21,175,204,25,23,26,19,154,74,322,73,30,173,317,147,135,2,91,29,228,53,329,201,207,140,33,328,288,318,211,215,152,12,289,136,324,321,58,77,79,115,116,118,127,132,141,146,326,327,194,206,217,131,225,55,56,60,133,180,245,248,249,78,114,187,130,191,202,128,213,214,234,325,68,70,92,105,113,124,125,238,162,226,227,153,158,159,177,181,192,193,199,137,209,222,229,233,237,75,80,81,34,90,96,123,142,143,144,148,151,240,244,246,160,165,171,182,184,129,188,190,203,205,208,320,218,223,230,145,76,107,109,111,117,239,241,243,155,156,157,161,164,166,167,170,172,178,183,185,330,189,195,196,197,200,212,216,220,221,224,236,323,150,242,247,250,168,186,198,210,219,231,232,235,149]
noncomputable def b24_D11 : List StD := ([
([w0,w1,w2,w3,w67,w147,w204],0x1021e18d1c0471c02c1818d1c0573b1c0382d18d1c0451c03c71e1c01a218d1c0292b1c01a1f381c01d81b01d8301d8601d8601d8301971e1c019218d1c01391c011f1c01291c01d83)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P 900 p.2 [])
noncomputable def b24_D10 : List StD := ([
([w8,w0,w1,w2,w3,w67,w147,w204],0x1021e281c0472f1c02c18282f0573b1c0382d281c0452f1c04f2f1e1c0582f1c0292b2f01f38292f1c02ba1b02ba302ba602ba602ba30192871c0192280139282f011f281c012802ba3073b4c1c0218d281c02b2f5b1c01f3f1c0032ba0),
([w0,w1,w2,w9,w3,w67,w147,w204],0x10281802f4028180573b1c0282d02f40281c028181c0282f1c0281c02e1a0281a2e02e2902e1a002e1b0281802e60652e0281d802f1a02810281902810281001280283e),
([w12,w0,w1,w2,w3,w67,w147,w204],0x1021e281c0471c02c18281c053f3b1c02d283d1c0453f1c03c71e1c01a18281c0292b1c01a1f3f1c028b1b028b3028b6028b6028b30192871c0192280139281c01280129281c028b3071e4c1c02281c045b2f1c001a2e1c0628b0),
([w0,w1,w2,w3,w13,w67,w147,w204],0x102818047681c0281803f1c03f281c03f2f1c03f1f03f3803f1f003c71e1c0281a1c0292b681c03f1c03f3806f1b0281806f603f1d803f1f036f0281028202810012802810283e),
([w68,w0,w1,w2,w3,w67,w147,w204],0x1021e281c02f3902f18280573b1c03d2d281c02f3902f1a02f1a02f2902f1a02da1b02da302da602da602da30192871c0192280128011f281c02f2902da302f1e4c02f18d002f383f02f2902f62da0),
([w0,w1,w2,w3,w67,w154,w147,w204],0x10281805b71c05b182805b2c05b2c005683b1c0282d05b1f1c05b2c03c2f1e1c0281a1c05b291c05b2b01a2f381c01ab1b0281805b1d805b2c01ab6031ab02810281900128028102810283e),
([w236,w0,w1,w2,w3,w67,w147,w204],0x1018d180471d018d18052a3b1c018d3d1c0452a1c03c71e1d1c018d1a1c0292b1d1c01a1f382a1c018f1b018d18018f6018f60318f0281018d0281028102810283e02871c00282c2f0281f1c0281a1c0281d80),
([w205,w0,w1,w2,w3,w67,w147,w204],0x1022871c0474c1c02c18281c0574c1c03d2d281c0451c03c74c1c01a18281c0292b1c01a1f381c01fe1b01fe301fe601fe601fe3019280192280139281c011f281c0129281c01fe3002281c045b2f1c01f383f1c03c2e1c01b1fe0),
([w0,w1,w2,w3,w67,w147,w204,w249],0x1004c182804c1e04c2f1c04c3b0281804c1f1c04c3b0282d0451d1c04c291c04c1e0281a1c0292b1d1c01a1f381c04c1d804c1e0281801bb601bb6031bb001928028190281902819028190281ed),
([w0,w1,w24,w2,w3,w67,w147,w204],0x1021e1bf1c0472f1c02c181bf2f073b383f1c0382d3f1c042f383f03c2e1e1c01a2e1c02b2f19c01a2e071e4c1c02d1bf1c042f5b1c0002a81b02a8302a8602a8602a8302a81b01971e1c01921bf1c01392f1c01383f1c011a2e1c01281c03e3a2e2a8),
([w0,w1,w2,w3,w25,w67,w147,w204],0x1021e29a2a02f402f2c03f1c03f1c03f2f1c03f1f03f3d03f1f002e1a02e1a02e29001a2e02e1b02e302e603f1d803f1f02e301971e1c01922a29a02f2c03f11c03f1f02e2902e3),
([w0,w1,w151,w2,w3,w67,w147,w204],0x1021e29e1c02f2b02f790573b1c03d2d29e1c02f2b02f2902f5802f2902f19c02f74c02f18d002f53f001fa1b01fa301fa601fa601fa301fa2f1c01971e1c019229e1c02f2b011f1c02f2902f12803e3a2e1fa),
([w0,w1,w2,w3,w67,w158,w147,w204],0x1021e1d05b1c05b1c05b2c05b2c005683b1c03d2d681d05b1c05b2c02e1a02e1a002f2902e1a02e1b02e305b1d805b2c02e602e301971e1d1c01921d1c805b11c05b39011f681c02e2902e3),
([w0,w1,w206,w2,w3,w67,w147,w204],0x1018d71c0471d018d2c2f052a3b1c018d3d1c0452f2a03c2e1e1c018d0582b2f01a2e381c073b1d4c1c002c2f5b1d03d2a3f1c0018f1b018d32e018f6018f6018f3018f30192871c018d11c0139282f011f281c0128581c019282a1c018f3),
([w0,w1,w206,w2,w3,w67,w204],0x10472f1c0573b1c0452f1c03c2e1e1c0582b2f01a2e381c0273b1c02c182f1c03d2d1c0029d1b029d6029d6029d3029d301971e1c01392f1c011f1c011a582e1c01921c03e3a2e29d),
([w0,w1,w207,w2,w3,w67,w147,w204],0x1021e1de1c042f1e4c02c181de2f051e4c1c03d2d1de1c0452f1c03c2e01a2e1c0292b2f01a2e381c0021de1c042f5b1c053f1c0029f1b029f3029f6029f6029f3029f1b0191e4c1c01921de1c01392f1c011f1c01292e1c019281c03e3a2e29f),
([w0,w1,w2,w3,w67,w147,w204,w250],0x1004c1c04c704c2f1c04c702f2c04c1c04c3b03d2d1d1ad02f4003c2e02e3c02e4f02e3c04c1d804c3b02e302e602e602e304c11c04c701921d1ad02f2c011f1c02e4f02e3),
([w0,w1,w2,w72,w3,w67,w147,w204],0x1021e2ad1c02f402f2c053f3b1c03d2d3f1c045b02f74c02f18d0002f1a02f1a02f2902f1a02f1a02bc1b02bc302bc602bc602bc602bc301971e1c01922ad1c02f2c011f3f1c02f12802f2903e3a6f2bc),
([w0,w1,w2,w3,w67,w73,w147,w204],0x1021e1d03f3b1c03f2d1c05b405b4003f503f3d0045b03c2f1e1c01a2f2a1c03f19c1c05b2b03f3806f1b06f303f1d805b403f506f301971e1d1c01922a1c803f11c05b3903f501292f1c06f3),
([w0,w1,w2,w238,w3,w67,w147,w204],0x1018d71c0471d018d2d073b1d1c018d043d3f1c01e1d4c1c00791d5b2f003c71e1d1c018d1a1c0292b1d1c01a3d383f1c01a2e2a1c018f1b018d2d018f6018f6018f6018f30192871c018d11c0139281c01283d1c05d282a1c0129281c018f3),
([w0,w1,w2,w208,w3,w67,w147,w204],0x10219a1c043b4c1c02c1819a1c053f02d19a1c0453f1c00219a1c045b2f1c003c3b4c1c01a1819a1c0292b1c01a1f3f1c04f2e1c028c1b028c3028c6028c6028c1b028c30193b4c1c019219a1c01391c011f3f1c05d281c01291c03e3a6f28c),
([w0,w1,w2,w3,w67,w147,w204,w251],0x1003f1c04c703f2c2f04c702c181d0053f03f3d03f503f1a1c04c1e01a182a1ad1c0292b681c03f3803f1d804c1e06f306f603f506f303f11c04c701922a1ad0139681c03f501291c06f3),
([w0,w1,w2,w3,w239,w67,w147,w204],0x1018d1802f4018d02f1e4c00052a3b1c018d2d02f402f53f02f1a018d1a2f02f2902f1a02f1a018f1b018d18018f6018f6018f6018f30192871c018d1802f2c02f1928011f281c02f29018f3),
([w0,w1,w2,w3,w252,w67,w147,w204],0x1023df71d045b02f2c002f18d00573b4c1c03d2d3df1d02f402f53f02f1a02f1a02f2902f3c02f1a02cb1b02cb302cb602cb1dd02cb602cb301973b4c1c01921d3df02f2c02f1928011f1c02f2903e3a1ab2cb),
([w0,w1,w2,w3,w67,w147,w204,w253],0x1005b181c04c70045b05b405b1f1c04c1f1c03d2d681d05b405b291c04c1e01a2f1d1c05b2b01a2f381c05b1d804c1e01ab305b401ab601ab305b11c04c701921c81d05b39011f681c01292f1c01ab3),
([w0,w1,w2,w3,w67,w254,w147,w204],0x1018d000471d018d180791d5b2f052a1c018d3d1c052a3f1c0452a1c03c71e4c1c018d1a1c03c2e2a1ad1c0292b1d1c01a1f382a1c018f1b018d18018f1dd018f6018f6018f30192871c018d18019282a1c0139281c011f281c0129281c018f3)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P 900 p.2 [])
noncomputable def b24_D9 : List StD := ([
([w209,w8,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c180573b03d2d04504f71e0584b0292b01f38294801b2890318062890650328901971e01920139011f012903a28904b73b024b02b4b01f198003289004b71c02284b042f2980001b2ba28900),
([w209,w0,w1,w2,w3,w67,w147,w204],0x1021e4b0474b02c187c6a051983b4803d2d480451986a03c6a1e4b01a6a4b1c0292b6a01a6a384802891b028930289602896028930197c74801927c01397c6a011f4801292897c02893074c4b1c024b18d2a044b5b2f0002891b0),
([w8,w0,w1,w2,w3,w255,w67,w147,w204],0x1021e04702c180198691c01987b1c01982f01981f02d7b041f198004f71e0587b0292b01982801987b1c01b1b80318061b8031b8061b8031b801971e01920139011982e011f012903a1b8073b4a1ac022a1ee02b681db001f1980036f1b80),
([w8,w0,w1,w2,w3,w67,w256,w147,w204],0x1021e074b0184b04702c1800573b03d2d01f7b04504f2f0582f0292f0292b02f387b01b1ff0318031ff061ff065031ff01971e019202f0139011f02f03a1ff04b73b021c81d002f01f684b0031ab1ff0),
([w241,w8,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c180573b03d7b04504f71e0584b0292b07b1f3801b1eb0318061eb065031eb0192801920139011f02803a1eb04b73b02802b1d1dc01f2a4b0031eb004b73b002c2982f01f1984b0032ba1eb00),
([w241,w0,w1,w2,w3,w67,w147,w204],0x10281801d40281802a1f0281d02a1f01d1e0282a01d2b02a3801eb1b0281801eb601eb601eb30281028190281028102810283e02a4c002a5b02a1f001eb30),
([w211,w8,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c18057b03d2d04504f71e0584b0292b07b1f3801b28a03180628a0650328a01971e01920139011f012903a28a04b1c024b02b4b01f4a4b00328a00024b042982f04b1f1981c001b2ba28a00),
([w211,w0,w1,w2,w3,w67,w147,w204],0x1021e1890476b28f02c187f6b054a71c03d2d7b0456b4a03c6b1e4a01a6b4b1c0292b6b01a6b387b028a1b028a3028a6028a6028a30197f74a01927f01397f6b011f69012928a7f028a300218d2a4a189044b5b2f01f3f4a1c0028a1b0),
([w8,w0,w1,w2,w3,w67,w147,w204,w257],0x10024b024b028f2f043b28f02c1801f69053b28f03d2d04504f28f2804f4b0584b0292b069381f032be01b2be0318062be065032be01928f2e0196901920139011f012903a2be004b1c021d1ad02b1d1bd01f1ac4b0031bb2be0),
([w8,w12,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c180573b03d2d04504f71e0585f0292b01f485f1c01b38803180638806503388019280192013902802803a38806971e0228042982f00292e4b06388006973b022802b6a6801f4800328b388003f2e4b481c),
([w8,w205,w0,w1,w2,w3,w67,w147,w204],0x1022804702c18056903d2d04504f5f0585f0292b01f384801b3890318063890650338902801920139011f02803a38900228042982f0691f3804f2e4b01b389006974c022802b6b1d01f480031fe389004c2e4a4b1c),
([w8,w0,w1,w24,w2,w3,w67,w147,w204],0x1021e04702c18073b381c0382d042f02e1e1c02e7b1c02b2f02e071e4b02d7b042f0001b2e0318062e062e032e01b2e01971e0192013901385f02e01284b03a2e07b73b19e021bf2a02b2f07b383f003f284b481c032e0),
([w8,w0,w1,w24,w3,w67,w147,w204],0x1021e480472f7b02c187c2f073b48381c0382d48042f3819804f4871e0582d4804297b002df1b02df302df602df602df1b0197c74801927c01397c2f017c481c01294802df303c6973b01a27b02b19c7b01a48381c01a3f7b2928032e2df0),
([w8,w0,w1,w206,w2,w3,w67,w147,w204],0x101e4b04702c2f0573b03d7b04502e1e4b0280582b02e387b04b73b002c2f03d7b001b2e032e062e065032e032e01928019280139011f0280192803a2e04b73b0282a4b02b2f01f2a4b0028032e0),
([w8,w0,w1,w206,w2,w3,w67,w204],0x102f40573b4b1c02f402e1e1c02e5802e381c024b73b02f2c03d2d7b002e1b02e602e602e302e30192875f02f2c011f285f02e0192284b02e3073b4b1d1c02f2c01f7b2a1c0024b18d2a02e30),
([w8,w0,w1,w207,w2,w3,w67,w147,w204],0x1021e042f02c18051e1c03d2d04502e02e4b1c0292b02e381c0024b042f051984b001b2e0318062e065032e01b2e0195f01920139011f02e019284b03a2e04b1e4c021de1d02b2f01f4a4b004b4c1c032e0),
([w8,w0,w1,w2,w3,w67,w73,w147,w204],0x1021e01983b4b02d4b0470187900519803d2d002f04f2f0582f01982f1c0292b01983801b1b80318061b8061b8065031b801971e0192016901390153802f03a1b8073b4a1ac022a1c801984b1c02b298019850031b80),
([w8,w0,w1,w2,w238,w3,w67,w147,w204],0x101e2d7b04702c2d2806973b028043d01e4b00792982f004f71e0587b0292b029383d480587b01b1eb031eb061eb061eb061eb031eb01928019280139012805d2802803a1eb07b1d70282a7b02b6818a07b3d3f07b2a1c0031eb0),
([w8,w0,w1,w2,w208,w3,w67,w147,w204],0x1023b7b043b7b02c180519802d690450024b042982f004f3b1c058181c0292b01f481c04f2e4b01b38a03180638a06501b38a0338a0196901920139011f05d69012903a38a03b4c4a7b1c0219a2a02b684d01f480691c00328c38a0),
([w8,w0,w1,w2,w3,w67,w147,w204,w251],0x1001984b1c021e041982f04702c1800519803d2d04501984b1c04f71e0584b0292b019838061b801b1b80318061b8065031b8016901971e0192013901538012903a1b801984b1c028f7022a1ad02b1db68019850031b80),
([w8,w0,w1,w2,w3,w67,w147,w204,w253],0x100184b021e002f01879057b057b03d2d0450292f04f2f0582f0292b02f387b061ff01b1ff0318061ff065031ff016901971e01920139011f02f03a1ff02984b1c028f7021c81d02b29801f684b0031ff0),
([w8,w0,w1,w2,w3,w67,w254,w147,w204],0x10280004702c180792982f057b03d7b054b04504f71e0584b04f4b0292b01f384801b1eb031801dd1eb061eb065031eb019280192019280139011f02803a1eb04b74c022804b2a1ad02b1c81a901f2a4b0031eb0),
([w0,w1,w2,w165,w3,w67,w147,w204],0x10281802f402818073b481c0282d02f4073b484c1c0282d02f4002e1a0281a2e02e2902e1a02e1a02e1b0281802e602e602e602e302810281902810281028102810283e),
([w0,w1,w2,w165,w67,w147,w204],0x10281802f4028180573b1c0282d02f402e1a0281a2e02e2902e1a02e1b0281802e602e602e30281028190281028102810283e),
([w0,w1,w2,w258,w3,w147,w204],0x1028180573b1c0282d02f40281802f402e1a0281a2e02e1a02e2902e1b0281802e602e602e30281028190281028102810283e),
([w0,w1,w2,w259,w3,w67,w204],0x102f4052a3b1c02f402818028180282d02e1a02e2902e1a02818d02e1b02e602e60281802e30281028102810281902810283e),
([w0,w1,w2,w260,w3,w67,w147,w204],0x10281802f402818054a1c0282d02f400281802f4054a3f1c02e1a0281a2e02e2902e1a02e1a02e1b0281802e602e602e1b02e302810281902810281028102810283e),
([w0,w1,w2,w260,w3,w67,w147],0x1028180282d02f40281802f40573b1c0281a2e02e2902e1a02e1a0281802e602e602e1b02e30281902810281028102810283e),
([w0,w1,w2,w9,w208,w3,w67,w147,w204],0x1026d044d02c18055a02d6d0450026d044d006d4a1c06d181c06d4d1c06d481c06d4a1c03c5901a590292b01a5904f59001b590318065906501b2e5906d28c031a4d0196d01920139011f01286d0012903e3a),
([w0,w1,w2,w9,w3,w67,w147,w204,w251],0x1005a1cf1c021e045a2f04702c180055a03d2d04505a3f1c05a4a1c05a2a05a1db1c05a51c01a19903c19901a1990292b01a19900619901b19903180619906505a6f031a199015a0195a01920139015a0012903e3a),
([w209,w12,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c180573b03d2d04503c71e01a5f0292b01a4801b3ab0318063ab065033ab01971e01920139011f012903e3a04871e024b046a4b001a6a063ab004871c02282a046a680001b28b3ab00),
([w12,w0,w1,w2,w38,w3,w67,w147,w204],0x1021e04702c18055a03d2d04505a481c05a2a1c05a6a1c05a1f2804f6e01a6e0292b01a6e001b6e0318062c6e0650328b5a031a6a0195a01920139011f015a012903e3a05a7480248046a0001a6a065a2e0),
([w76,w12,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c180573b03d2d04503c6a01a6a0296a01a6a01b3ac0318063ac065033ac01971e01920139011f012903e3a06971e0269046a001a6a063ac006a1e1d906a280001a6a0628b3ac00),
([w12,w0,w1,w2,w3,w67,w77,w147,w204],0x1021e071d9480185a2a047018790055a03d2d055a04503c71e01a5f029690292b01a5f01b4e03180628b5a0646806503490195a0192015a0139068012903e3a05a769025a1d0046a001a5a4b065a1ab0),
([w242,w12,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c18052a03d2d04503c71e01a182a0292b01a4801b4e0318061f806503490192801920139028012903e3a04871e0280469001a48061f8001e1d92a00796a68001a6e2a0628b1f800),
([w242,w0,w1,w2,w3,w67,w147,w204],0x10281801d40281802a1f0282d02a1f01d1e0282a01d2b02a3801f81b0281801f8601f8601f830281028190281028102810283e02a4c002a5b002a2e01f860),
([w213,w12,w0,w1,w2,w3,w67,w147,w204],0x10273b04702c180573b03d2d04503c5f01a5f0292b01a4801b4e0318062ac065034901973b01920139011f012903e3a01d95a1c02480469001a48062ac0002282a046a68004f6e4801b28b2ac00),
([w213,w0,w1,w2,w3,w67,w147,w204],0x1026d74a0471d94a02c1848054a73b03d2d480456903c71d94a1c01a5f181c0292b6901a481f1c02ac1b02ac302ac602ac602ac30196d74a01926d013969011f2ac6d01296d6902ac30026d2a4a04695b2f004f5f2e1c02ac1b0),
([w12,w0,w1,w2,w3,w67,w147,w204,w261],0x10021d92a021e041d96a046902c18055a055a03d2d04501a5f03c1e1d901a5f0292b01a48062aa01b2aa0318062c2aa06503490195a0195a01920139011f012903e3a001d95a1c025a1d0469001a5a4b065a1bb0),
([w12,w68,w0,w1,w2,w3,w67,w147,w204],0x1021e07396a018280573b03d2d05396a03c6a01a6a0296a01a6a01b4e0318063dc0650349019280192028028012903a3dc06a1e1d902818006a3f0296a063dc006971e02280396a001a6a062da3dc006a3f),
([w12,w205,w0,w1,w2,w3,w67,w147,w204],0x1022804702c18054803d2d04503c5f01a5f0292b01a4801b4e03180649b065034902801920139028012903e3a00228046a680481f3f03c6e6901b49b0074c5a4a0228046b1d001a48061fe49b00483f1c),
([w12,w0,w1,w24,w2,w3,w67,w147,w204],0x1021e04702c1803f3b4802d48043f6a03c71e01a1818c02b19c03f04871e02d282a046a680001b4e0318066f066f036f01b6f01971e0192013903f0148014803e3a04871e021bf2a042f68001a48048281c066f0),
([w12,w0,w1,w24,w2,w67,w147,w204],0x1021e480475f02c187c6a03c6e1e5f01a6e5f1c02b19c6a054871e03d2d4804518c002e81b02e8302e8602e8302e81b0197c74801927c01397c6a017c5f1c011f4802e83071e48381c023848046a385f01a6e384801f2848382e066e2e80),
([w12,w0,w1,w151,w2,w3,w67,w147,w204],0x1021e072b6a018790573b03d2d052b6a04f6a0586a0292b06a19c071d96a018286a0053f6a001b4e031806398065034903986a1c01971e0192012b6a011f0129015a6a03e3a06971e0229e1d06a2b00296a06a5a1c061fa3980),
([w12,w0,w1,w2,w3,w67,w158,w147,w204],0x1021e06e691c06e2a1c04702c180056803d2d06e681c04503c6e01a6e00292b01a6e01b4e0318036e066e065034901971e019201690139068012903e3a06971e021c81d06e691c046a001a6e066e0),
([w12,w0,w1,w206,w2,w3,w67,w147,w204],0x101e282a04702c286a052a03d2a04503c71e0280582b01a5f02a3b1d9002c6a6803d2a001b4e031f8061f8065031f8031f80192801928013902801280192803e3a05f71e0282a042f1c8001a2e4b02a5a1c061f80),
([w12,w0,w1,w206,w2,w3,w67,w204],0x10475f052a3b18c0456a2a03c6e1e5f0582b6a01a6e18c1c022a3b5f02c185f03d2d2a002e91b02e9602e9602e9302e930192875f0139286a01280128585f0192282a02e93071e5f1d1c046a1d5f001a6e5f1c022a5f1c066e2e90),
([w12,w0,w1,w207,w2,w3,w67,w147,w204],0x1021e041e6a02c180518c03d2d04503c6e01a5f0292b01a5f002282a046a680548001b3dd0318063dd065034901b3dd0195f01920139011f01290195a6903e3a05f1e1c021de1d042f1d001a2e4b05f1c0629f3dd0),
([w12,w0,w1,w2,w3,w67,w147,w204,w250],0x1001d92a1c0273b01d96a1c04702c1801d9481c0573b03d2d045003c6e03c6e0492b06e3c036e01b4e0318066e0650349016901973b01920139011f014f03e3a01d9481c01d97021d1ad046a004f6e066e0),
([w12,w0,w1,w2,w72,w3,w67,w147,w204],0x1021e04702c18053f03d2d03f071d96a018286a0003c6a01a6a0296a01a6a01a6a01b4e0318066f065066f034901971e0192012c6a03f015a6a012903e3a06971e022ad2a046a006a2801a6a066f0),
([w12,w0,w1,w2,w238,w3,w67,w147,w204],0x101e2d2a04702c2d2803f3b4803f043d01e1d92a00796a68003c71e01a2d2a0292b01a4801a6e2a01b4e036f066f066f066f03490192801928013903f05d28012903e3a04871e02d280418a68002801a48066f0),
([w12,w0,w1,w2,w208,w3,w67,w147,w204],0x1023b2a043b6802c1803f02d48045002282a046a68003c18c01a18c0292b01a4804f6e4801b6f0318066f06501b6f0349019480192013903f05d48012903e3a03b4c5a4a0219a2a044d6800484c1c01a48066f0),
([w12,w0,w1,w2,w3,w239,w67,w147,w204],0x1021e04702801e1d96a00052a03d2d045052a03c6a01a6a0292b01a6a01a6a01b4e0318061f8061f80650349019280192013901928028012903e3a04871e0228046a06a5a1c8001a6a061f80),
([w12,w0,w1,w2,w3,w252,w67,w147,w204],0x10273b04702c18006a2800573b03d2d045053f6a03c6a01a6a0296a03c6a01a6a01b3de0318063de01dd3de065034901973b0192012c6a0195a6a011f012903e3a06974c023df1d046a06a5a1d001a6a062cb3de0),
([w12,w0,w1,w2,w3,w67,w147,w204,w253],0x100181d92a021e0047018790568056803d2d0450295f03c71e01a5f0292b01a5f062aa01b4e0318062aa0650349016901971e01920139068012903e3a01d9481c01d97021c81d0468001a2f4b062aa0),
([w12,w0,w1,w2,w3,w67,w254,w147,w204],0x10280004702c180796a68052a03d2a052a04503c71e01a182a03c6e2a0292b01a4801b4e031801dd1f8061f80650349019280192019280139028012903e3a071e4c4a022802a5a1ad041a91c8001a1a94b061f80),
([w0,w1,w42,w2,w3,w67,w147,w204],0x102818047188680281803f1f03f3803f1f071e1ca1c0281c02b188681c03f38071e4c1ca1c0281c02b682f18803f38006f1b0281806f603f1f06f306f3028102819028103f1f028102810283e),
([w0,w1,w42,w3,w67,w147,w204],0x102818047681c0281803f1f03f3803f1f03c71e1c0281a1c0292b681c03f3806f1b0281806f603f1f06f3028102819028103f1f02810283e),
([w0,w1,w151,w2,w3,w13,w67,w147,w204],0x1021e072b188018790784b1c0781d1c0782f0781f0382d0781f004f1880581880680781881c07838071881ac0182818800782f0781f001b4e0318067807831fa067803490188781c05d71e05d2012b1880011f0129015a18803e3a),
([w0,w1,w206,w2,w3,w13,w67,w204],0x10471881ef0281c0282f05c1f05c1f003c1881e1ca0582b1880281c05c3802a202a180282a1c05c38005c1b05c602829d05c6035c02a180281028100128028102810283e),
([w0,w1,w207,w2,w3,w13,w67,w147,w204],0x1021e041e18802c1807f4a1c07f181c07f2f07e1f0382d041f38003c18801a1ca0292b07f1ca1c01a1f380027f041886807f4a1c07e1f001b7e0318067e07f29f067e034901b6f7e05d7f05d201390011f012907f103e3a),
([w0,w1,w2,w3,w13,w67,w147,w204,w250],0x1005e2a0273b05e1881c04702c1805e3f1c05e71c05e1d05e2f05e1ac1c05e3b0382d041880003c19f03c19f0492b05e19f1c019f3c0319f01b4e0318062c19f05e2e061f1ac0349015a5e05d73b05d201390011f014f03e3a),
([w0,w1,w2,w3,w262,w147,w204],0x10281802f40281803f1f03f3d03f1f02f1a0281a2f02f2903f3806f1b0281806f603f1f06f3028102819028103f1f02810283e),
([w0,w1,w2,w3,w263,w67,w204],0x10471d028180281803f1f03f1f03f3d03c71e1d1c0292b681c0281a1c03f3806f1b06f60281803f1f06f3028102810285d03f1f02810283e),
([w0,w1,w2,w3,w264,w67,w147,w204],0x10281804684a1c0281800281804682f4a03f1f03f3803f1f03f1f03c5e4a1c0281a1c0292b4b03c5e2e4a1c03f3806f1b0281806f606f1b03f1f06f30281028190281028103f1f02810283e),
([w0,w1,w2,w3,w264,w67,w147],0x10281802818047681c03f3803f1f03f1f0281a1c0292b681c03c71e1c03f380281806f606f1b03f1f06f3028190281028103f1f02810283e),
([w0,w1,w2,w3,w13,w252,w67,w147,w204],0x10273b06802c180018828001df4a1c01df1d01df2f01df2f01df1f0382d0418801df1f003c18801a18802918803c18801df1881c01a18801b1df0318061df01dd19f1df01db2cb061f1db034905d73b05d2012c18805d5a1880011f012903e3a),
([w68,w205,w0,w1,w2,w3,w67,w147,w204],0x1022807396b01828056903d2d05396b03c6b01a6b0296b01a6b01b4e0318063e806503490280192028011f012903a3e8002280396b0691f3803c6b01b3e8006b4c02818006b384a0296b061fe3e8006b4c),
([w68,w0,w1,w2,w238,w3,w67,w147,w204],0x101e1d071d0282d01d3b02803d3918a01e1d0018a5b1d003c18a01a18a02918a01a18a01a18a01b4e032bb062bb062bb062bb03490192801928028012805d28012903a2bb018a1d0282d0018a3f018a1d1c02918a066f2bb0),
([w68,w0,w1,w2,w208,w3,w67,w147,w204],0x1026904d39018396d051db02d1f1d05394d002281d04d39003c4d01a4d0294d01a4d04f4d01b3ad0318063ad06501b3ad03490196901920139011f05d69012903a3ad04d4c04d19a004d3f04d1ac1c0294d0628c3ad0),
([w68,w0,w1,w2,w3,w67,w147,w204,w251],0x1001fc1d1c021e01fc2f071d0181d0051fc03d2d051fc01a1fc1bc03c71e01a181d029391db01a538061fc01b4e0318061fc0650349016901971e019206801538012903a1fc01fc2f01db4c01db1ad001fc50291991db061991fc0),
([w68,w0,w1,w2,w3,w67,w254,w147,w204],0x102800071d0182801a95b1d056903d181d051fc1d05391a903c1a901a1a903c1a90291a901a1a901b4e031801dd2bb062bb065034901928019201928028011f012903a2bb01a94c0281801a91ad001a92a0291a9062bb0),
([w0,w1,w24,w2,w3,w67,w154,w147,w204],0x1021e07480187c04702c1800683b480382d07c681c0419d03c2f01a2f07c2f1c02b19c02f071e4b02d7c07c481c0419d0001b4e031803a19d0619d0619d0319d01b1ab19d0197c0192002f017c017c017c03e3a),
([w0,w1,w265,w2,w3,w67,w147,w204],0x10281805b2c05b2c05683b690282d05b2c02f29028582f05b2b02f381c071d4b1c0281805b2b01f684b1c001ab1b0281805b2c01ab601ab301ab302810281905b390281028102f0283e),
([w0,w1,w206,w2,w3,w67,w154,w204],0x102871d02f4001d3b0281f1c02f402f1a028582f02f5802f1a01d2028182a02f2c01d18001d1e02829d02f1d0651ef3e902f1a01d180281002f0281028102810283e),
([w0,w1,w207,w2,w3,w67,w154,w147,w204],0x1021e07f4a1c0187f041c902c1800518c03d2d01f5f04502f01a2f0292f0292b01a2f0027f07f4a1c041c9055a4b001b1c9031803a1c9061c9065034901b3e91c90197f0192002f011f01290197f03e3a),
([w0,w1,w2,w266,w3,w67,w147,w204],0x10281805b2c05b2c0681f0282d05b2c06871c0281805b2c003c6a1e5f0281a1c05b2b0681a1c0681a1c01ab1b0281805b2c01ab601ab601ab302810281905b390281028102810283e),
([w0,w1,w2,w208,w3,w67,w154,w147,w204],0x1026d06d4a1c0186d0418e02c18006802d6d01f680450026d06d4a1c0418e003c18c01a181d029690292b01a4804f3e94b01b18e031803a18e0618e06501b3e918e03490196d019200139011f05d6d012903e3a),
([w0,w1,w2,w3,w67,w267,w147,w204],0x10281800281805b2c05b2c05b2c01d1f1c0282d01d1f1c05b2c01d1a1c0281d01d1a1c05b2b01a6b384801ab1b0281801ab1b05b2c01ab601ab3028102819028105b39028102810283e),
([w268,w0,w1,w2,w3,w67,w147,w204],0x10281801d40281802a1f0281d02a1f01d1e0282a01d2b02a3801ec1b0281801ec601ec601ec30281028190281028102810283e0002a5b02a3802a2e02a1dd1ec0),
([w236,w0,w1,w24,w2,w3,w67,w147,w204],0x1021e04702c1802a3b480382a04381dc03c71e01a182a02b19c02a071e4b01bf2a041dc1c80001b4e0318061cd061cd031cd01b18f1cd0197c01bf0139017c017c017c03e3a01e19e2a002c7c2f0382a01a7c2a07c2a032a87c0),
([w236,w0,w1,w151,w2,w3,w67,w147,w204],0x1021e071d018790573b03d181d052b1dc04f1dc0581dc01d01dc19c071d01829e0051dc2a001b4e0318061da065034901dc1da1c0191cb029e011cb011f0129011cb03e3a01e1d00791dc01f1cb1d0291dc01cb2f031fa1cb0),
([w236,w0,w1,w206,w2,w3,w67,w204],0x101d402a1f02a1f01d1e01d2b02a3802a202a1802a3d0018f1b018f6018f6018f3018f3028102810281028102810283e0282a0282f0281d0282a028182a02829d0),
([w236,w0,w1,w207,w2,w3,w67,w147,w204],0x1021e041d02c18051e2af03d181d04501d01a181d0292b01a1f380021de041d052a4b001b1ce0318061ce065034901b18f1ce0197f01de0139011f01290197f03e3a01e1d002c1d01f7f1d01a7f1d07f1d0329f7f0),
([w236,w0,w1,w2,w72,w3,w67,w147,w204],0x1021e04702c18052a03d2a02a071d0182ad0003c1dc01a1dc0291dc01a1dc01a1dc01b4e0318063ae0650618f3ae03490191fd02ad011fd011f011fd012903e3a01e1d002c1dc01f2a01fd2f01a1dc032bc1fd0),
([w236,w0,w1,w2,w238,w3,w67,w204],0x101d402a3b1d02a3d02a202a18001d1e01d2b02a3802a18018f1b018f6018f6018f6018f3028102810281028102810283e0282a0282d0282d0282d0282a0282d0),
([w236,w0,w1,w2,w208,w3,w67,w147,w204],0x10219a041d02c1802a019a1d04500219a041d003c3b2af01a182a0292b01a4804f1dc4b01b1ae0318061ae06501b18f1ae03490196d019a0139011f05d6d012903e3a06d2a002c1d01f2a06d2a01a6d2a0328c6d0),
([w211,w205,w0,w1,w2,w3,w67,w147,w204],0x10218904702c18054a03d2d04503c74a01a5f0292b01a1f3801b4e03180649c06503490197f01920139011f012903e3a002189046b4b04a1f3803c6b01b49c0002189046b1d04a1f1c001b1fe49c00),
([w205,w0,w1,w2,w269,w3,w67,w147,w204],0x10275e04702c180572ce03d2d04505e72805e1d1c05e6b1c05e481c03c6c03c6c02b19c06c3c001b4e0318062c6c065031fe5e033c6b0195e01920139011f015e014f03e3a0025f046b05e1f5f003c6b01b5e2e0),
([w213,w205,w0,w1,w2,w3,w67,w147,w204],0x10218904702c18054a03d2d04503c74a01a5f0292b01a4801b4e03180649d06503490196d01920139011f012903e3a002189046904a1c03c5f01b49d0002189046b1d004f6c4a01b1fe49d00),
([w205,w0,w1,w2,w3,w270,w67,w147,w204],0x10271cf04702c1805e72805e1d1c045e6b05e19b1c0382d0469003c74a01a181fb0292b01a5e1c01a3819b01b4e0318062c19b061fe5e06384a03490195a01920139015e015e012903e3a0021cf2a045e1db004a1c03c5e4a01b5e6f0),
([w271,w205,w0,w1,w2,w3,w67,w147,w204],0x10218904702c18054a03d2d04503c6b01a6b0296b01a6b01b4e03180649e06503490191f901920139011f012903e3a002189046b04a1f3803c6b01b49e0006b28006b3819b03c6b01dd1fe49e00),
([w205,w0,w1,w2,w3,w67,w272,w147,w204],0x1021d075e0181d047018790056903d2d055e4804503c5f01a181d029690292b01a1f3801b4e0318061fe5e0641d065034901d0192015e0139011f012903e3a0021d0046b05e1f6903c5e4b01b5e1ab0),
([w268,w205,w0,w1,w2,w3,w67,w147,w204],0x1022804702c18054a03d4a04503c74a01a181d0292b01a1f3801b4e0318061ec065034902801920139011f012903e3a0028041d04a1f3803c5f01b1ec0000791d0384a03c6c4a01dd1ec00),
([w205,w0,w1,w24,w2,w3,w67,w147,w204],0x10277c04702c1804871c0382d04386b03c71c01a181c02b19c01a6c04871c02d281d046b1d0001b4e0318063af063af033af01b3af0197c0192013901480148014803e3a0021bf2a0419d2f048381c03c2e7b0481c01b2a83af0),
([w205,w0,w1,w2,w3,w25,w67,w147,w204],0x10271ee04702c1806c4a1c06c1d1c06c6b1c0519b03d2d045004f6c01a6c0292b001a6c01b4e0318066c036c06503490195a019201390148011f012903e3a00229a2a046b06c4a1c019b1f04f6c01b6c0),
([w205,w0,w1,w151,w2,w3,w67,w147,w204],0x10271cb072b6b01879056903d2d052b6b04f6b0586b0292b06b19c074c6b018286b00519b6b001b4e031806399065034903996b1c0191cb0192012b6b011f012901286b03e3a00229e1d06b2b0691f3804f6b06b5e1c01b1fa3990),
([w205,w0,w1,w2,w3,w67,w158,w147,w204],0x1021d06c4a1c06c1d1c04702c180056903d2d06c691c04503c6c01a6c00292b01a6c01b4e0318036c066c065034901d019201690139011f012903e3a0021d06c4a1c046b0691f3803c6c01b6c0),
([w205,w0,w1,w206,w2,w3,w67,w147,w204],0x102871d04702c1d051fb03d281d04503c5f0280582b01a1f3801d74c002c1d03d19b1d001b4e031ec061ec065031ec031ec028019280139011f01280192803e3a00281d041d05f2a1f03c2e4b01d5e1c01b1ec0),
([w205,w0,w1,w206,w2,w3,w67,w204],0x10471d051fb71c0456b1d03c6c5f1c0582b6b01a6c381c021d71c02c181d03d2d1d5f002ea1b02ea602ea602ea302ea3019280139286b011f285f0128585f0192281d02ea30046b1d01f381fb5c1c03c6c5f1c021d5f1c01b6c2ea0),
([w205,w0,w1,w207,w2,w3,w67,w147,w204],0x102189044c6b02c18054a03d2d04504c01a5f0292b01a1f38002189046b1d054a001b1bb0318061bb065034901b1bb04c01920139011f0129019284a03e3a002189041c92f04a1f3803c2e4a04a281c01b1bb0),
([w205,w0,w1,w207,w2,w3,w67,w147],0x102c187f6b03d2d2af0456b4a01a6c5f1c0292b6b01a6c381c027f74a0475f054a71c002eb302eb602eb602eb302eb1b01927f01397f6b011f7f5f01295f0197f74a02eb3021e189046b1e5f01f1e4a381c03c6c1e4a07284a1e2e01b6c2eb0),
([w205,w0,w1,w2,w72,w3,w67,w147,w204],0x10271fd04702c18056903d2d045074c6b018286b0003c6b01a6b0296b01a6b01a6b01b4e03180649f0650649f03490191fd0192012c6b011f01286b012903e3a0022ad2a046b0691f3f06b5e6803c6b01b2bc49f0),
([w205,w0,w1,w2,w3,w67,w73,w147,w204],0x1021d019b4a1c02d1d0470187900519b03d2d004503c74a01a181d019c6c48e0292b01a53801b4e03180619b0619b065034901d01920169013901538012903e3a0021d019b4a1c041d019b503c2f4a01b19b0),
([w205,w0,w1,w2,w238,w3,w67,w147,w204],0x102874a04702c1d01d481c028043d01d74c00791d003c72af01a2d1d0292b01a3d3801a6c1d01b4e031ec061ec061ec061ec0349028019280139012805d28012903e3a00281d041d0483d3801d5e1c03c18a7b01b1ec0),
([w205,w0,w1,w2,w208,w3,w67,w147,w204],0x102189044c4a02c1804c02d189045002189046b1d003c4c4a01a1fb0292b01a4804f6c4a01b1bb0318061bb06501b1bb034904c01920139011f05d284a012903e3a0021890418e4d04a1f3f04a3f1c03c594a01b1bb0),
([w205,w0,w1,w2,w208,w3,w67,w147],0x102c184802d6d481c04569026d74a04769001a1fb181c0292b6901a481f1c04f74a2de1c02ec302ec602ec602ec1b02ec301926d013969011f4805d6d74a01296d6902ec3026d2a4a04693b18e01f3f4a3b1c073f4a3b2803c2ce3b1c01b19b2ec0),
([w205,w0,w1,w2,w3,w239,w67,w147,w204],0x1022804702806b4c00054803d2d0450519b6b03c6b01a6b0292b01a6b01a6b01b4e0318061ec061ec06503490280192013901928011f012903e3a00228046b06b5e1c80481f3803c6b01b1ec0),
([w205,w0,w1,w2,w3,w252,w67,w147,w204],0x1021d04c02c18006b280054a03d2d045054a03c6b01a6b0296b03c6b01a6b01b1bb0318061bb01dd1bb065034904c0192012c6b019286b011f012903e3a0021d046b06b2804a1f3803c6b01b1bb0),
([w205,w0,w1,w2,w3,w67,w254,w147,w204],0x104c0004702c180791d054a03d4a054a04503c74a01a181d03c6c4a0292b01a1f3801b4e031801dd1ec061ec065034904c0192019280139011f012903e3a00228028041d04a1f3803c1a94a01b1ec0),
([w0,w1,w24,w2,w3,w67,w147,w204,w249],0x10027c021e019e2f041e3b02c18019e481c019e3b0382d04381bd019e18c1c03c1e3b01a182ab02b19c01a1bd019e481c019e1e02d7c041bd1d00019e2a801b1af0318061af061af031af01b1bb1af00197c01920193905d7c0197c07c1901ed3a),
([w0,w1,w2,w3,w25,w67,w147,w204,w249],0x10021ee021e05a2f041bd02c1805a3f1c05a1ac1c05a1d05a1bd1c01f5a055a03d2d04500291aa04f1aa01a1aa0292b001a1aa05a2e01b1aa0318062c1aa035a1bb065034900195a0192019390195a05d1f0192901ed3a),
([w0,w1,w151,w2,w3,w67,w147,w204,w249],0x10021cb021e01cb2f01ba3b0187901f69051e3b03d2d052b1bd0291bd04f1bd0581bd01d01bd19c01cb2f01ba1e0181cb0055a1bd001cb1fa01b1ba0318061ba065034901bd1ba1c00191cb01920191cb05d1f019290191cb01ed3a),
([w0,w1,w206,w2,w3,w67,w204,w249],0x100282f07a3b0281f1c07a3b01d2c0281c07a1e01d2b01a1aa382ab028182a07a1e01d2c01d18002829d07a1b07a60651aa7a031aa1be01d18001928028190281902819028190281ed),
([w0,w1,w273,w2,w3,w67,w147,w204],0x104c1e04c3b0281804c3b0282d0451bd1d04c1e0281c0292b1bd01f3818c291c04c1e0281802b1bd1d01f3f4b5f1c004c1e0281801bb601bb601bb301bb304c1280281902810281028102810281ed),
([w0,w1,w2,w72,w3,w67,w147,w204,w249],0x10021fd021e01fd2f041bd02c1801f69051e3b03d2d01d01fd2f03ea3b0181fd000291bd03c1bd01a1bd0291bd01a1bd01a1bd01fd2bc01b3ea0318063ea065061aa3ea034900191fd01920191fd05d1f05d1fd0192901ed3a),
([w0,w1,w2,w274,w3,w67,w147,w204],0x104c1e04c3b0281804c3b0282d0456904c3b02818041d2f69004c1e0281a1c0292b6901a481f1c01a482e1c04c1e0281801bb601bb601bb601bb304c1280281902810281028102810283e),
([w0,w1,w2,w3,w275,w147,w204],0x104c704c70281804c3b0282d02f404c1e0281a2f02f2902f1a04c1e0281801bb601bb601bb304c7028190281028102810281ed),
([w209,w0,w1,w24,w2,w3,w67,w147,w204],0x1021e04702c1804873b0382d04386a03c71e01a7b02b19c01a6e071e4b02d48044b0001b4e0318063b8063b8033b801b3b801971e0192013901480148017c03e3a04871c021bf2a0419d2f00001b2a83b80),
([w0,w1,w24,w2,w56,w3,w67,w147,w204],0x1021e04702c1804873b0382d043818807c481c07c181c07c2f07c2e03c71e01a2ab02b19c01a19f07c3f04871e02d7c041884db00001b4e0318063b9063b903b93033b901b19f3b907c1027c0139017c0017c017c03e3a),
([w0,w1,w24,w2,w3,w67,w189,w147,w204],0x1021e019d3b18c02d1bf2a047018419d00683b18c0382d02f0419d03c2f01a2f019c2f02b19c02f071e4b02d1c81d002f0001b4e03180619d0619d0619d0319d01b19d01971e01920118c0139013818c011a7b014db03e3a),
([w0,w1,w245,w24,w2,w3,w67,w147,w204],0x101e2d2a04702c2d1bf02a3b480382d043818a03c71e01a2d2a02b19c02a04871e01bf0418a1d0002a19e1c002a19d1c00001b4e031cd061cd061cd031cd01b1cd01cd2a1c01971e0192d2a013901480148014802a7c1c03e3a),
([w0,w1,w245,w2,w3,w67,w147,w204],0x101bf2a01d401bf2d02a3b1d01bf2d02a3d01d1e01bf2a01d2b02a3802a4c002a5b0001cd1b01bf2d01cd601cd601cd301cd2a1c01d701bf2a01d3902a3d017c587b02a2801cd3),
([w0,w1,w217,w24,w2,w3,w67,w147,w204],0x1021e041e3b02c180481e3b0382d04384d03c1e3b01a18c02b19c01a590481c02d48044b000021bf2a0419d2f00001b28d03180628d0628d0328d01b28d01b2a828d019480192013901480148014804811c03e3a),
([w0,w1,w217,w2,w3,w67,w147,w204],0x1021e189044d1e19e02c184d189057e3b4a0382d480457e4d03c591e4a01a594b1c0292b4d01a28d5900218918d2a044d5b4b00028d1b028d3028d6028d6028d3028d1b0191e19e4a1c01924b01394d4b011f480129594b0128481c028d3),
([w0,w1,w24,w2,w3,w67,w147,w204,w276],0x10019e2a1c02719e0419e2f04702c18019e2e019e481c0382d04381bc03c3f19e03c18c01a18c02b19c01a19900481c02d1d1ad041bc1d0001b1af01b4e0318061af061af031af01b1af0148019719e0192013901480148015e4b03e3a),
([w0,w1,w24,w206,w2,w3,w67,w147,w204],0x101e1bf2a04702c2f02a3b1c0382a042f03c2e01bf02b2f02e02a3b19e002c2f02a383f0071e4b01bf2a042f0001bf01b4e032e062e062e032e032e01b2e01971e0191bf2a013901385f011a7b0197c2a01284b03e3a),
([w0,w1,w24,w206,w2,w3,w67,w204],0x102f4073b18c381c02f402e1a02e2b2f02e022a3b1c02f2c02d2a381c0071e18c7a1c02f40002d2a18d7b02e1b02e602e602e302e302e1b01971e2ab1c02f2c01385c18c1c02e11c01922ab012ab281c02e3),
([w0,w1,w24,w207,w2,w3,w67,w147,w204],0x1021e042f02c18018c1e1c0382d042f02e01a2e02b2f02e0021bf2a042f018c383f0018c1e4c02d1de1d042f0003f4c4a481c01b2e0318062e062e032e01b2e01b2e0191e1c0192013901385f011a1c0197c7b017f4b03e3a),
([w0,w1,w24,w2,w238,w3,w67,w147,w204],0x101e2d2a04702c2d1bf03f3b4803f043818a01e19e2a007919d2f003c71e01a2d2a02b19c03f01a1bf2e04871e02d1bf0418a68001bf001b4e036f066f066f066f036f01b6f01971e0192d2a0139014805d7c2a0148014803e3a),
([w0,w1,w24,w2,w208,w3,w67,w147,w204],0x1023b2a043b6802c1803f02d48043f4d0021bf2a0419d2f003c18c01a18c02b19c03f0482e1a0483b4c02d19a2a0418e4d00484c1c001b6f0318066f066f01b6f036f01b6f0194801920139014805d480148014803e3a),
([w0,w1,w24,w2,w208,w67,w147,w204],0x10239e481c044d19e1c02c184d39e0023848044d3818c03c5918c1c01a591c02b19c4d018b59384805483b1c02d481f1d04518c01f4c48382e002ed1b02ed302ed602ed1b02ed302ed1b019483b1c01924801394d4805d48381c011a591c011f4803e3a592ed),
([w0,w1,w24,w2,w3,w67,w147,w204,w253],0x100181bf2a021e002f01879019e681c019e681c0382d0419d019e2f1c03c2f01a2f02b19c02f019e481c019e1e02d1c81d0419d000619d01b4e03180619d0619d0319d01b19d0119e2dd01971e0192013901385f011a7b015e4b03e3a),
([w0,w1,w24,w2,w3,w67,w254,w147,w204],0x101bf0004702c1807919d2f02a481c0382a0382a04381a903c71e01a182a03c2e2a02b19c02a071e4c4a01bf2a02a1ad48041a91c80001b4e031801dd1cd061cd061cd031cd01b1cd01971e01920197c2a01390148014801284b03e3a),
([w60,w0,w1,w2,w3,w67,w147,w204],0x1021e1ee2a02f402f2c03f1f03f3d03f1f02e1a02e1a02e2903f1a2e02e1b02e302e603f1f02e30195a74801921ee02f2c03f1f02e2902e3071e484c1c021ee2a02f2c03f1f02e2902e30),
([w0,w1,w2,w3,w277,w147,w204],0x1021e4882a02f402f2c03f1f03f3d03f1f02e1a02e1a02e2903f1a2e02e1b02e302e603f1f02e301971e1c01922a48802f2c03f1f02e2902e3),
([w0,w1,w2,w3,w278,w67,w147,w204],0x1029a2a02f4029a2f02a4c002f2c03f1f03f3d03f1f029a02e1a029a2a02e29029a03f3802e1b029a2e02e602e303f1f02e301d7029a2a02f2c02a2803f1f02e2902e3),
([w0,w1,w2,w3,w278,w67,w204],0x102f4021e1d02f2c03f1f03f1f03f3d02e1a02e2902e1a03f3802e1b02e602e303f1f02e301971e1d1c02f2c01922a1c03f1f02e2902e3),
([w0,w1,w2,w3,w279,w67,w147,w204],0x1022a1ac39b02f402f2c0022a18d1ac02f403f1f03f3d03f1f03f1f02e1a02e1a02e2902e1a03f1a2e02e1b02e302e602e1b03f1f02e30194a1ac1c01922a18902f2c019284a1ac1c03f1f02e2902e3),
([w0,w1,w2,w3,w279,w67,w147],0x102f2c021e39b2a02f403f3d03f1f03f1f02e1a02e2902e1a03f1a2e02e302e602e1b03f1f02e3019239b2a02f2c01971e1c03f1f02e2902e3),
([w0,w2,w280,w3,w67,w147,w204],0x1021e1da1c02f2b02f790573b1c03d2d1da1c02f2b01b71e1c03181da1c01fa0651c02f2902f5802f2902f18b01fa01971e1c01921da1c02f2b011f1c03a1a81c02f29),
([w0,w1,w151,w2,w238,w3,w67,w147,w204],0x101e1d071d07918a01d3b029e03d2b18a01e1d007918a004f18a05818a01d018b18a05818a071d029e2d003d3f18a018a1d1c001b4e031da061da061da061da034901da18a1c01971e0192d1d012b18a013d3805d1cb1d0129012818a03e3a),
([w0,w1,w151,w2,w208,w3,w67,w147,w204],0x1023b7b04d2b01879057802d1f1d052b4d00229e1d04d2b004f4d0584d0292b018b4d04f4d04d4c01819a4d0053f4d04d1ac1c001b2fe0318062fe06501b2fe034904d2fe1c019690192012b4d011f05d690129016d4d03e3a),
([w0,w1,w151,w2,w3,w67,w147,w204,w251],0x100781d1c021e0782f071ba018790057803d2d05780781bc1c04f1bc0581bc068018b1bc0782f071ba0181d005780067801b4e0318067806503490781bc1c016901971e0192012b1bc015380129015a1bc03e3a),
([w0,w1,w151,w2,w3,w67,w254,w147,w204],0x1029e00071d018790791a9057b03d181d05781d052b1a904f1a90581a904f1a901d018b1a9071d01829e01a91ad0051a92a001b4e031801dd1da061da065034901da1a91c01971e01920191cb1d012b1a9011f012901281a903e3a),
([w281,w0,w1,w2,w3,w67,w147,w204],0x1021e1d05b2c05b2c05683b6903d2d681d05b2c02e1a02e1a05b2b02e1a02e1b02e305b2c02e602e30196971e01921c81d05b39011f6902e2902e3071e1d691c021c81d05b3901f68691c02e2902e30),
([w0,w1,w2,w282,w3,w67,w147,w204],0x1021e1d05b2c05b2c0683b1c0682d1d05b2c0683b1c0682d2a05b2c002e1a02e1a05b2b02e1a02e1a02e1b02e305b2c02e602e602e30196971e01921c81d05b3906811c06811c02e2902e3),
([w0,w1,w2,w282,w67,w147,w204],0x1021e1d05b2c05b2c05683b1c03d2d681d05b2c02e1a02e1a05b2b02e1a02e1b02e305b2c02e602e301971e1d1c01921c81d05b39011f681c02e2902e3),
([w0,w1,w2,w208,w3,w67,w158,w147,w204],0x1021d0594a1c0592a1c0418e02c18006802d1d059681c0450021d0594a1c0418e003c5901a5900292b01a590495901b5903180359065906501b59034901969019201690139011f05d69012903e3a),
([w0,w1,w2,w3,w67,w283,w147,w204],0x102a1c802a4c005b2c05b2c05b2c02a1f02a3d02a3d05b2c02e1a02e1a02e1a05b2b02e1a02e1b02e302e305b2c02e602e301d702a1c802a2805b3902a1f02e2902e3),
([w0,w1,w2,w3,w67,w283,w204],0x1021e1d05b2c05b2c05683b1c03d2d2a05b2c02e1a02e1a05b2b02e1a02e1b02e305b2c02e602e301971e1d1c01922a1c805b39011f681c02e2902e3),
([w0,w1,w2,w3,w67,w284,w147,w204],0x101d2001d205b2c05b2c05b2c01d1f1c01d1801d1f1c05b2c02e1a02e1a02e1a05b2b02e1a02e1b02e302e1b05b2c02e602e301d11c01d201d11c05b39011f6902e2902e3),
([w0,w1,w2,w3,w67,w284,w147],0x1021e1d05b2c05b2c03d2d681d05683b1c05b2c02e1a02e1a05b2b02e1a02e302e1b05b2c02e602e301921c81d01971e1d1c05b39011f681c02e2902e3),
([w0,w1,w285,w2,w3,w67,w147,w204],0x101de1801d401de1802a1f01de1d02a1f01d1e01de2a01d2b02a380002a5b02a5001ce1b01de1801ce601ce601ce301ce2a1c01d701de1801d3902a1f01297f4b02a2801ce3),
([w0,w1,w206,w207,w2,w3,w67,w147,w204],0x101e1d042f02c2f051e1c03d1de1d04502e01de02b2f01a2e001de1d042f055c4b001d1e4c002c2f03d7e1d001de01b2e032e062e065032e01b2e032e0195f0191de1d0139011f011a4b019284b0197f1d03e3a),
([w0,w1,w206,w2,w238,w3,w67,w204],0x101d402a3b1d02a3d02a1e7a02a791d001d1e01d2b02a3802a2e02a2d02a2c6802a3d02a2d3f0018f1b018f6018f6018f6018f3018f301d701d3902a3d02a5d280128587b02a2d018f3),
([w0,w1,w206,w2,w208,w3,w67,w147,w204],0x1019a2a041d02c1d02a019a1d0450019a2a041d003c3b1c019a0582b01a1f1c01a582e4b02a4c002c1d02a1f1d02a1ac1c001b1ae031ae061ae06501b1ae031be031ae0193b1fb01919a2a0139011f05d285f011a580196d2a03e3a),
([w0,w1,w206,w2,w3,w67,w254,w204],0x1001d402a791d02a1f02a502a1f01d1e02a2e01d2b02a3802a202a184c02a1802a3d0018f1b018f1dd018f6018f6018f3018f301d702a192801d3902a1f0128584b02a2018f3),
([w241,w0,w1,w206,w2,w3,w67,w204],0x101d402a1f02a1f01d1e01d2b02a3802a202a1802a3d002ee1b02ee602ee602ee302ee301d701d3902a1f0128584b0192802ee302a3b7a02a2c1d02a1f0002a32ee0),
([w0,w1,w206,w2,w286,w3,w67,w204],0x10471d052a3b3aa0452992a02871c0282f0283d1c03c2991e5f0582b1d29901a2ab1f3802818d022a3b1d02c1d21c03d2d2a00038b1b038b6038b6038b3038b30338b028190281902819002819019280281ed),
([w0,w1,w245,w206,w2,w3,w67,w204],0x101d402a3b1d02a3d01d1e01d2b02a3802a2d02a2c1d02a3d002a7a1c02a1d1c00002b91b02b9602b9602b9302b9302b92a1c01d701d3902a3d011a5818a7b02a2d02a281c03e3a5c2b9),
([w0,w1,w206,w2,w3,w287,w67,w204],0x10471d05c1c05c2f05c1f05c1f003c2dc1e5f0582b3ce05c18d05c1a1c02a202a18002a3d005c1b05c605c305c605c305c30195f71e01391ef3ce05c11c05c1f011a587b2dc02a205c3),
([w0,w1,w206,w2,w3,w67,w288,w204],0x107d71d07d2c001d3b07d3d1c07d2c02f1a07d18d07d582f02f1a01d183b002f01d18007d1b07d307d607d607d307d301d707d11c07d2f011f1ef5f02f5801d191c03e3a7d),
([w0,w1,w285,w206,w2,w3,w67,w204],0x101d402a1f02a1f01d1e01d2b02a3801d202a1802a3d0002a7d1c02a50002881b0288602886028830288302882a1c01d701d3902a1f011a581a94b02a202a192803e3a1ce288),
([w0,w1,w206,w2,w3,w67,w204,w289],0x1007a2f07a3b07a1c07a3b01d2c07a18d07a1a1c01d2b01a2ca381c001d201d2c01d2007a307a1b07a607a607a307a307a11c07a11c01d39011f2a5f011a584b2ca01d207a3),
([w0,w1,w206,w207,w2,w3,w67,w204],0x102f40518c1e1c02f402e02e2b2f02e1a002f40518c5c1c0021d1e1c02f2c03d2d1d5f0021d18d4b02e1b02e602e602e302e1b02e30195f1e1c02f2c011f5f1ca02e11c0195f281c01925f02e3),
([w0,w1,w206,w2,w3,w67,w73,w204],0x105c3b1d07d4005c5002f02f1a05c2f1c07d2b05c3802a205c2d2a07d405c3d005c1b05c605c605c605c305c301d705c11c07d3905c502f5802a205c3),
([w0,w1,w206,w2,w208,w3,w67,w204],0x1044d7a1c055c0455c4d0044d1d003c5918c1c0582b4d01a5918c1c01a585918c1c022a3b7a02c181d02d2a1f1d022a1fb1c002ef1b02ef602ef602ef1b02ef302ef30193b7a1fb1c01394d1d011f5c18c05d3aa281c011a58591c01923aa03e3a592ef),
([w0,w1,w206,w2,w3,w67,w204,w251],0x1005c2f07a70055c05c505c1a1c07a1e01d2b05c3805c2a1c07a702a1805c3d005c605c1b05c605c605c305c305c11c07a701d3905c5011a581994b02a205c3),
([w0,w1,w206,w2,w3,w67,w204,w253],0x10002f07d1f1c07a1f1c07d407d2f1c07a1e07d2b02f1a07d182a07a707d401d18007d607d1b07d607d607d307d307d11c07a707d39011f1ef5f02f5801d207d3),
([w211,w0,w1,w207,w2,w3,w67,w147,w204],0x1021e041e6b02c18054a03d2d04503c6c01a4b0292b01a1f38002189044b054a001b3eb0318063eb065034901b3eb0191e4a01920139011f01290197f03e3a002189041c92f04a1f1c0001b29f3eb0),
([w0,w1,w207,w2,w290,w3,w67,w147,w204],0x1021e041e1bd02c18052ce03d2d04507f2e027f07f2f01f18c03c1aa01a5f0292b01a1f380294c7f0027f045f05480001b3ec0318063ec06503ec3034901b1aa3ec0197f01920193901f197f0019290197f01ed3a),
([w0,w1,w217,w207,w2,w3,w67,w147,w204],0x1021e041e4d02c18054a0382d04503c5901a4b0292b01a1f38002189044b057e0002189041c92f00001b3ed0318063ed065034901b3ed01b29f3ed0191e4a01920139011f01290194a4804a7f1c03e3a),
([w0,w1,w207,w2,w3,w291,w67,w147,w204],0x1021e041e1bc02c1807e2e07e1d1c047e2f057e03d2d045003c19901a18c0292b01a4c2e01a18c0022a49a041bc680057e001b7e0318067e067e065034901b7e0191e4a01920139015f0157e01290195a4a03e3a),
([w0,w1,w207,w2,w3,w67,w292,w147,w204],0x1021e02f0181d041c90181d00518c03d2d0518c04502f01a2f0292f0292b01a2f0021d002f05684b001b1c90318061c9061c9065034901b1c90195f0192015f0139011f01290195f03e3a),
([w0,w1,w285,w207,w2,w3,w67,w147,w204],0x1021e041d02c18054a03d4a04501d01a181d0292b01a1f38001de041d054a00004a1c91c054a0001b1ce0318061ce065034901b1ce01ce4a1c0191e4a01920139011f01290197f4a0197f4a03e3a),
([w0,w1,w207,w2,w3,w67,w73,w147,w204],0x1021e07e4a1c02d1d041c9018790057e03d2d002f02f01a2f07e2f1c0292b01a2f0021d07e4a1c041c9057e001b7e0318067e067e065034901b7e0191e4a0192015f01390153801290195a4a03e3a),
([w0,w1,w207,w2,w238,w3,w67,w147,w204],0x101e1d041d02c1d01d2af1c01de043d01e1d00791d001d01a2d1d0292b01a3d3801a2e1d001de1d041d03d384801d4b1c001b1ce031ce061ce061ce061ce034901b1ce0191e2af0192d1d0139013d3805d7f1d0129019287b03e3a),
([w0,w1,w207,w2,w208,w3,w67,w147,w204],0x102189044c4d02c1804c02d189045002189041c92f004c01a18c0292b01a18c04f2e4a0021890418e4d054a04a3f1c001b1bb0318061bb06501b1bb034901b1bb0194c4a01920139011f05d7f4a01290196d4a03e3a),
([w0,w1,w207,w2,w208,w3,w67,w147],0x102c184d18902d1892af1c0457e4d021e189044d1e18c001a591c0292b4d01a5918c1c04f591e4a021893b2a044d18e18c057e3b4a01e3f4a3b2e002f8302f8602f8602f81b02f8302f81b01921892af013918c011f7e18c05d2ce1e1c0129591c0192ce3b1c03e3a592f8),
([w0,w1,w207,w2,w3,w67,w254,w147,w204],0x101de00041d02c180791d054a03d4a054a04504c01a181d03c1de2e0292b01a1f380021de01de041d054a001b1ce031801dd1ce061ce065034901b1ce0191e4a01920197f4a0139011f0129019284a03e3a),
([w293,w0,w1,w2,w3,w67,w147,w204],0x104c704c702f2c04c3b03d2d1d1ad02f404c3c2e02e3c02e2902e3c04c4e02e302e602e602e304c701925e1d02f2c011f6902e2902e304c7021d1ad02f2c01f693f1c02e2902e30),
([w0,w1,w2,w294,w3,w67,w147,w204],0x104c704c702f2c04c3b02d1d1ad02f404c3b02d1d1ad02f4004c1a2e02e1a02e4f02e1a02e1a04c4e02e302e602e602e1b02e304c701921d1ad02f2c01481c0148281c02e4f02e3),
([w0,w1,w2,w294,w67,w147,w204],0x104c704c702f2c04c3b03d2d1d1ad02f404c1a2e02e1a02e4f02e1a04c4e02e302e602e1b02e304c701921d1ad02f2c011f1c02e4f02e3),
([w0,w1,w2,w3,w295,w147,w204],0x104c704c702f2c04c3b03d2d1d1ad02f404c3c2e02e3c02e2902e3c04c4e02e302e1dd02e602e304c701921d1ad02f2c011f1c02e2902e3),
([w0,w1,w2,w3,w67,w296,w147,w204],0x104c704c7004c702f2c02f2c04c3b02a3d02a3d02f404c1e02e1a02e1a02e4f02e1a04c1e02e302e302e602e602e304c702a1ad02a2802f2c02a1f02e4f02e3),
([w0,w1,w2,w3,w67,w296,w204],0x104c704c702f2c04c3b03d2d2a02f404c1e02e1a02e4f02e1a04c1e02e302e602e602e304c701922a1ad02f2c011f2a1c02e4f02e3),
([w0,w1,w2,w72,w238,w3,w67,w147,w204],0x101e1d04702c18a03f3b1d03f03f01e1d0018a680071d02ad2d0002ad03c18a01a18a02918a01a18a01a18a01a18a01b4e036f066f066f066f066f034901971e0192d2a012c18a013d3f05d1fd2a012818a012903e3a),
([w0,w1,w2,w72,w208,w3,w67,w147,w204],0x1023b2a044d02c1803f02d1f1d03f0022ad2a044d004d4c01819a4d0004d4c03c4d01a4d0294d01a4d04f4d01a4d01b6f0318066f06501b6f066f0349019690192012c4d011f05d69016d4d012903e3a),
([w0,w1,w2,w72,w3,w67,w254,w147,w204],0x102ad0004702c1801a95b2a052a03d2a052a02a071d0182ad01a91ad0003c1a901a1a903c1a90291a901a1a901a1a901b4e031801dd3ae063ae065063ae034901971e01920191fd2a012c1a9011f01281a9012903e3a),
([w109,w0,w1,w2,w3,w67,w147,w204],0x1021e1d05b405b403f1f03f3d03f1f03c6a1e5f01a6a2a1c05b2b03f3806f1b06f305b403f1f06f30195a76901925a2a05b3903f1f01295a6906f3071e1d691c022a1c805b3903f1f0296a691c06f60),
([w0,w1,w113,w2,w3,w67,w147,w204],0x1021e1d05b405b403f503f3d03f502f1e1c02f2a1c05b2b03f38071e1d4b1c02d2a1c805b2b02f006f1b06f305b403f506f306f1b01948e71e01922a1c805b3903f502f11c0118c281c06f3),
([w0,w1,w2,w3,w67,w297,w147,w204],0x102a2d02a4c005b2c05b2c05b2c03f503f3d03f3d03f501d1e02a2d02a2e05b2b03f3806f1b06f306f605b2c03f506f301d702a2d02a2805b3903f5012918a4b06f3),
([w0,w1,w2,w3,w67,w298,w147,w204],0x101d2001d205b2c05b2c05b2c03f1f03f3d03f1f03f1f01d1a1c01d1801d1a1c05b2b03f3806f1b06f306f1b05b2c03f1f06f301d11c01d201d11c05b3903f1f01294d4b06f3),
([w0,w1,w2,w238,w3,w299,w67,w147,w204],0x101e1d04702c18a01e1d029a2a02b18a02a3b1d029a043d029a01e1d007918a0004f2b801a2b80292b001a2b802a01b4e032b8062b8032b8062b8062e2b8034901971e0192d2a01390148013d3805d1ee2a012903e3a),
([w0,w1,w2,w300,w3,w67,w147,w204],0x1019a1801d4019a1802a1f019a2d02a1f0002a5b001d1e019a2a01d2b02a3802a2e01ae1b019a1801ae601ae601ae28e01ae301d7019a1801d3902a1f02a2801296d4b01ae3),
([w0,w1,w2,w238,w208,w3,w67,w147,w204],0x1019a2a041d02c1d03f03f041d002d19a041d002a4c00791d0019a03c3b2af01a2d2a0292b01a4804f2b84801a592a01b6f036f066f066f01b6f066f0349019480192d2a0139014805d4805d6d2a012903e3a),
([w0,w1,w2,w238,w208,w67,w147,w204],0x1019a1d1c01d4019a2d0019a2d01d2c01d5001d5019a01d1a1c019a1d01d2b04f3d381892de01d1f01ae1b019a2d01ae601ae1b01ae601ae301d11c019a1d01d3905d6d3d18901d1f01296d6901ae3),
([w0,w1,w2,w238,w3,w67,w254,w204],0x1001d402a796802a1d1c02a3d02a3d02a202a183f02a18001d1e02a2d01d2b02a3802a18018f1b018f28e018f6018f6018f6018f301d702a2d01d3902a3d02a20129287b018f3),
([w213,w0,w1,w2,w208,w3,w67,w147,w204],0x102189046902c180519b02d1890450021890469003c3b4a01a18c0292b01a4804f4a5f01b3ee0318063ee06501b3ee03490193b4a01920139011f05d6d012903e3a0021890418e4d0004f594a01b28c3ee0),
([w0,w1,w2,w208,w3,w301,w67,w147,w204],0x1026d043b1ac02c1806d3f026d06d4d1c055a02d6d04501f1ac0026d04690003c2ce01a3aa0292b0296d1c01a4804f1ac4801b4dc0318062c4dc06d28c06501b1ac4f8034905d6d05d205d39005d1f05d6d0295d6d03a1a8),
([w0,w1,w217,w2,w208,w3,w67,w147,w204],0x1021890418c02c18057e02d189045002189044d4b003c3b4a01a18c0292b01a4804f590021890418e4d00001b3ef0318063ef06501b3ef034901b28c3ef0193b4a01920139011f05d48012904a6d1c03e3a),
([w0,w1,w2,w208,w3,w302,w67,w147,w204],0x1022de044d02c180593f0592a1c0594d1c051ac02d2de0450594c0025f044d0004f59058590492b0018b5904f5901b5903180659035906501b5903490192de019201390169011f05d1ac5f014f03e3a),
([w0,w1,w2,w303,w208,w3,w67,w147,w204],0x102189044d02c18051df02d1890450021890418e0004d19a00003c4d01a4d0294d01a4d04f4d0494d01b2d90318062d906501b2d904d2d91c03490193b4a0192012c4d011f05d6905d6d4d012903e3a),
([w0,w1,w2,w208,w3,w67,w304,w147,w204],0x1021d018e3f0181d0418e01879006802d1d05680450021d00418e003c18c01a181d02918c0292b01a18c04f4d4b01b18e03180618e0618e06501b18e034901969019201690139011f05d69012903e3a),
([w0,w1,w2,w300,w208,w3,w67,w147,w204],0x10219a041d02c1802a02d19a0450019a041d0000791d0003c3b4a01a182a0292b01a4804f4a5f04f592a01b1ae0318061ae06501b1ae028e1ae03490193b4a01920139011f05d6d4a05d6d2a012903e3a),
([w0,w1,w2,w208,w3,w239,w67,w147,w204],0x10219a044d019a04d4c0002a02d19a045052a00219a044d04d1ac1c8003c4d01a4d0292b01a4d01a4d04f4d01b1ae0318061ae061ae06501b1ae034901948019201390196d4d011f05d48012903e3a),
([w0,w1,w2,w208,w3,w252,w67,w147,w204],0x1021d04c02c18004d19a004c02d1d045054a0021d044d04d3f003c4d01a4d0294d03c4d01a4d04f4d01b1bb0318061bb01dd1bb06501b1bb03490193b4a0192012c4d0196d4d011f05d1f94a012903e3a),
([w0,w1,w2,w208,w3,w67,w147,w253],0x104c182a0018e404c3b0682d1d018e40021e1ac1d018e4004c291c01a4d1d1c018e2b0681a1c04f4d1e18c04c3b018e3018e6018e6018e1b018e304c11c01921d1ad018e390681f05d6971e01294d7b018e3),
([w0,w1,w2,w208,w3,w67,w254,w147,w204],0x1019a00041d02c180791d04c019a1d052a04500219a019a041d003c4c4a01a182a03c592a0292b01a4804f1a94a01b1ae0318028e1ae061ae06501b1ae03490194c4a01920196d2a0139011f05d284a012903e3a),
([w0,w1,w2,w208,w3,w67,w254,w147],0x10019a1802a7918e019a2a1c02a502a1f019a18019a0474a1d0019a2a02a3b0292b7b02a1a1c04f71e4a2de019a1801ae28e01ae601ae601ae1b01ae3019a1802a3b01396902a1f05d6d74a01296d7b01ae3),
([w305,w0,w1,w2,w3,w67,w147,w204],0x104c704c702c181d03f1f03f3d03f1f04c1e01a181cf2a1c0292b6903f3804c1e06f306f603f1f06f304c701921cf01396903f1f01295a6906f304c7021cf2a04682f6903f1f01a5a2e691c06f60),
([w0,w1,w306,w2,w3,w67,w147,w204],0x104c704c702c181d03f503f3d03f504c1e01a1992a1c02b1bc1a1c03f3804c1e0182a1ad1c041bc6803f38004c1e06f306f603f506f306f1b04c701922a1ad01391bc6803f5011a1994b1c01284b18c1c06f3),
([w0,w1,w2,w3,w67,w307,w147,w204],0x104c704c7004c702a1ad02a5b03f503f3d03f3d03f504c1e02a1ad02a2e01d2b03f3804c1e06f306f606f603f506f304c702a1ad02a2801d3903f501291cf4b06f3),
([w0,w1,w2,w3,w67,w307,w204],0x104c704c7018791d03f503f3d03f504c1e01a182a1ad1c0292b681c03f3804c1e06f606f603f506f304c701922a1ad0139681c03f501291c06f3),
([w308,w0,w1,w2,w3,w67,w147,w204],0x104c705b405b404c1f1c03d2d681d05b404c1e01a6b1d1c05b2b01a6b382dd04c1e01ab305b401ab601ab304c701925e1d05b39011f6901295e6901ab304c7021c81d05b3901f3868691c0296b691c01ab60),
([w0,w1,w309,w2,w3,w67,w147,w204],0x104c705b405b404c1f1c03d2d681d05b404c1e02f1d1c05b2b02f381c02f0181c81d05b2b05684b1c004c1e01ab305b401ab601ab301ab1b04c701921c81d05b39011f685f02f29015f281c01ab3),
([w0,w1,w2,w310,w3,w67,w147,w204],0x104c705b2c05b2c04c3b0682d1d05b2c04c3b068182a05b2c004c1e01a4d1d1c05b2b0681a1c0681a1c04c1e01ab305b2c01ab601ab601ab304c701921c81d05b390681f06811c01294d7b01ab3),
([w0,w1,w2,w3,w67,w311,w147,w204],0x104c704c7005b2c05b2c05b2c04c1f2a02a3d02a505b2c04c1e02a1802a2e05b2b02a3804c1e01ab301ab605b2c01ab601ab304c702a202a2805b3902a1f01291a94b01ab3)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P 900 p.2 [])
noncomputable def b24_D8 : List StD := ([
([w8,w0,w1,w2,w3,w67,w147,w225],0x1021e04702c180573b03d2d04504f71e0584b0292b01f384801b4e0318063be065034901971e01920139011f012903a1a8028f7021d1ad02b1d2a901f1ac3be0032be0),
([w312,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c18054a03d2d04503c71e01a4b0292b01a1f3801b4e0318064ab065034901971e01920139011f012903e3a002189045b2f0001b1d84ab0),
([w209,w0,w1,w2,w3,w67,w147,w225],0x1021e04702c180573b03d2d04503c71e01a4b0292b01a1f3801b4e0318063be065034901971e01920139011f012903e3a0021d1ad042a91d0001b3be0),
([w209,w0,w1,w206,w2,w3,w67,w204],0x10470573b04503c6e0582b01a6e0273b02c1803d2d001b4e066e065031be031801971e0139011f011a58019203e3a04b77a046a000218d2a01b6e0),
([w8,w0,w1,w24,w255,w67,w147,w204],0x1021e04702c180198481c03819801982f04f71e0582d0429001b4e0318061b8031b801b4901971e0192013901382e011f03a1a801a3b718b01a202b1a18b00198031b80),
([w8,w0,w1,w2,w3,w313,w67,w204],0x1047021e02c1801981f043d02d1f3d04f71e0292b058182801983801b4e061b80318061b8034901971e013905d2011f012903a1a8073b4a1ac02b1db68022a4801f1980031b80),
([w8,w0,w1,w2,w3,w314,w67,w147],0x102c18021e04702d7b04501981f0587b0292b04f71e01987b1c0318061b801b4e06503490192013905d71e011f012903a1a8022a18902b1db68073b4a1ac01f1980031b80),
([w8,w0,w1,w2,w315,w67,w147,w204],0x1021e04702c180519803d19804504f71e0584b0292b01983801b4e0318061b8065034901971e01920139011f012903a1a804b71c022a18902b1db6801f1980031b80),
([w211,w0,w1,w2,w3,w67,w147,w257],0x1021e0728f02c1801f7b03d2d04504f71e03c4b0292b03c1f2938034e0318062be065034901971e01920139011f012901ed3a0023b1d043b1d04b1f1ac1c001b2be0),
([w211,w0,w1,w2,w315,w67,w147,w204],0x1021e04702c18054a03d4a04503c71e01a4b0292b01a1f3801b4e0318064ac065034901971e01920139011f012903e3a002189041db680001b6f4ac0),
([w211,w0,w1,w206,w2,w3,w67,w204],0x1047057b04503c6c0582b01a6c024b02c1803d2d001b4e066c065031be031801971e0139011f011a58019203e3a0046b04b5c1f00218d2a01b6c0),
([w211,w0,w1,w2,w208,w3,w67,w147],0x102c1802d189045021e047001a7b0292b01a7b04f71e0318064ad06501b4e034901920139011f05d71e012903e3a02189043b18e04a1f3f04a73f001b3b4ad0),
([w209,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c180519803d2d04503c6e01a6e0292b01a6e01b4e0318066e06503490197c01920139011f012903e3a04b74c027c046a0001b6e0),
([w8,w12,w0,w1,w24,w67,w147,w204],0x1021e04702c1804f71e03d2d042901b4e0318063bf01b50197c01920139011f03a3bf04871e023804382f07c063bf003c73b01a202b19c07c031a3bf001a382e),
([w211,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c18054a03d2d04503c6c01a6c0292b01a6c01b4e0318066c06503490197f01920139011f012903e3a0027f046b04a1f3f001b6c0),
([w8,w0,w1,w24,w206,w3,w67,w204],0x1047073b382f9042f0273b02c1802d7b071e4b0458002d582801b4e062e062e031801b1be01971e013901385f019201582803a1a803c73b02b2f01a7b021a1bf01a28585c032e0),
([w8,w0,w1,w24,w207,w3,w67,w147,w204],0x1020402c01e1c038040020403819804f02d04002919801b03060601b01b01901901010190103a03c01a02b01a01a19e01a7f030),
([w8,w0,w1,w24,w2,w208,w67,w147,w204],0x1020402c0020403b1c02f902b0382e0502d04059001b030601b0301b0190190105d010103a03b7b0202b0381c001f030),
([w8,w0,w1,w24,w208,w67,w147,w204],0x10248043b7b02c180023804382f04f480582d042904f382e01b3c80318063c801b3c801b5019480192013905d48011f03a1a803c3b7b01a202b19c018b6901f1a3f031a3c80),
([w8,w0,w1,w206,w207,w3,w67,w204],0x1042f051e2fa0450045805584b024b02c1803d2d02582801b2e062e06501b1be03180195f0139011f01958280192903a1a803c4b02b2f01a1f01a28587a021a1de032e0),
([w8,w0,w1,w206,w2,w208,w3,w67,w204],0x1040504004002fa05802f90584b0202c02d02001b060601b0303019010105d0101903a03b7b02b01f04b1c002030),
([w8,w0,w1,w207,w2,w208,w3,w67,w147],0x102c02d040204002fa02901f1c04f020405059003060601b0301b019010105d0101903a0202b01f01e1c003b4a030),
([w141,w0,w1,w2,w3,w67,w147,w204],0x1021e047018790519803d2d04504f6a0586a0292b018b6a01b4e0318061b8065034901971e01920139011f012903a1a804b74c0218d2a02b29806a001b1b80),
([w8,w0,w1,w113,w3,w67,w147,w204],0x1021e047018790519803d2d04504f71e0582d0292b02f01b4e0318061b806501b4901971e0192013901538012903a1a8073b18b4a0218b2a02b19c018b51980198031b80),
([w0,w1,w2,w3,w316,w67,w147,w204],0x1021e04702c21ee01e4c4a01ee3f4802b5b2f01f73d3b03d2d043d01ee04f71e01a7b0292b01ee01a1f3801b4e033fb063fb031d83fb062cd03490191ee0192013905d1ee011f012903a1a8),
([w0,w1,w2,w3,w317,w67,w147,w204],0x1023b7b043b1ac02c1801ac3b3f0218d2a01ac2f051ac02d6904501f1ac04f3b1c058181c0292b04f282e018b1f1c01b4ae0318062c4ae031d81ac0650349019690192013905d5a2e011f012903a1a8),
([w318,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c180519803d2d04503c71e01a4b0292b01a1f3801b4e0318061b8065034901971e01920139011f012903e3a028f70218d2a045b2f01981f001b1b80),
([w8,w0,w1,w306,w3,w67,w147,w204],0x1021e04702c180519803d2d04504f71e0584b042901983801b4e0318061b806501b4901971e0192013901538012903a1a803c728f01a202b1a1bc01a51980198031b80),
([w8,w0,w1,w2,w3,w67,w307,w204],0x1021e047018790519803d2d04504f71e0584b0292b01983801b4e0618061b8065034901971e0192013901538012903a1a8028f7022a1ad02b1db68019850031b80),
([w319,w0,w1,w2,w3,w67,w147,w204],0x1021e04701879057b03d2d04504f6b0586b0292b06b387b01b4e0318061ff065034901971e01920139011f012903a1a806b0218d2a02b29804b3f1f001b1ff0),
([w0,w1,w2,w320,w3,w67,w147,w204],0x1026d044d02c18054a02d6d0450026d044d003c5901a590292b01a5904f5901b590318065906501b5903490196d01920139011f06d1012903e3a),
([w0,w1,w2,w165,w208,w67,w147,w204],0x1026d044d02c180026d044d053b5a02d6d04506d03c5901a590292b04f5901a5901b590318065901b5906503590196d0192013905d6d011f012903e3a),
([w0,w1,w2,w165,w67,w147,w204,w251],0x1005a1cf1c021e041bc04702c180055a03d2d04501a19903c19901a1990292b01a1990619901b4e03180619906503199015a0195a01920139015a012903e3a),
([w0,w1,w2,w320,w165,w67,w147,w204],0x1026d044d02c18055a02d6d0450026d044d003c5901a590292b01a5904f5901b590318065906501b5903590196d01920139011f06d1012903e3a),
([w0,w1,w2,w165,w67,w147,w204,w321],0x1005a1cf1c021e041bc04702c180055a03d2d04501a19903c19901a1990292b01a1990619901b4e03180619906503199015a0195a01920139015a012903e3a),
([w0,w1,w2,w258,w208,w3,w147,w204],0x1026d055a02d6d0026d0044d02c18045044d03c5901a5901a5904f590292b01b59031806501b59065903490196d0192011f05d6d0139012903e3a),
([w0,w1,w2,w258,w3,w147,w204,w251],0x1005a1cf1c021e0055a03d2d041bc04702c1804501a19903c19901a19901a1990292b0619901b4e0318065061990349015a0195a0192015a0139012903e3a),
([w0,w1,w2,w259,w208,w3,w67,w204],0x1044d02a0450044d0026d02c1802d6d026d03c590292b01a5904f5901a5901b59065906501b590318031be0196d0139011f05d6d0192012903e3a),
([w0,w1,w2,w260,w208,w3,w67,w147],0x102c1802d6d045026d044d0026d044d054a06d01a590292b01a5904f5903c590318065906501b5901b59034901920139011f05d6d0196d012903e3a),
([w0,w1,w2,w260,w3,w67,w147,w251],0x105a1cf1c041bc02c18003d2d0450021e047055a01a19901a1990292b01a19903c1990619903180619906501b4e0349015a01920139015a0195a012903e3a),
([w0,w1,w2,w320,w260,w3,w67,w147],0x102c1802d6d045026d044d055a026d044d0001a590292b01a5903c5904f590318065906501b5901b59034901920139011f0196d06d1012903e3a),
([w0,w1,w2,w260,w3,w322,w67,w147],0x102c1805a1cf1c041bc03d2d0450021e0470055a01a1990292b01a19901a19903c1990318061990619906501b4e034901920139015a015a0195a012903e3a),
([w0,w1,w2,w323,w3,w67,w147,w204],0x1021e04702c18055a03d2d04501cf05a2a041bc01cf03c19901a1990292b01a19901a19901b4e03180619906506199031990195a01920139015a015a012903e3a),
([w0,w1,w2,w9,w3,w67,w307,w204],0x101cf04701879055a01cf04505a5e1c05a2a05a1db1c05a51c03c1e901a181e90292b01a538001b4e0618063bb06505a6f031a3bb0195a01920139015a0012903e3a),
([w12,w0,w1,w2,w3,w67,w147,w225],0x1021e04702c180573b03d2d04503c71e01a5f0292b01a4801b4e0318064af065034901971e01920139011f012903e3a01d97021d1ad042a91d001a2a94af062aa0),
([w12,w0,w1,w2,w324,w3,w147,w204],0x1021e055a03d2d04702c1804504f6e01a6e01a6e0292b01b4e0318065066e03490195a0192011f0139012903e3a05a74802480046a01a6e066e0),
([w12,w0,w1,w2,w325,w3,w67,w204],0x1047055a045021e02c1803d2d03c6e0292b01a6e01a6e01b4e066e0650318031be0195a013902a0192012903e3a05a748046a0022a01a6e066e0),
([w12,w0,w1,w2,w326,w3,w67,w147],0x102c1803d2d045021e047055a01a6e0292b01a6e04f6e0318066e06501b4e034901920139011f0195a012903e3a0248046a005a74a01a6e066e0),
([w213,w0,w1,w2,w3,w67,w147,w261],0x10273b04702c18055a03d2d04501a5f01a5f0292b01a48064e0318062aa06503490195a01920139011f012903e3a0021e041e2a9004f1e2a901b2aa0),
([w213,w0,w1,w24,w2,w67,w147,w204],0x10273b04702c1803c5f01a5f02b19c0573b03d2d045001b4e0318063fc033fc01b501973b019201390148011f03e3a0023804382f018b382e0481f2e01b383fc0),
([w213,w0,w1,w206,w2,w3,w67,w204],0x10470573b04503c5f0582b01a5f0273b02c1803d2d001b4e064b8065031be031801973b0139011f011a58019203e3a0047d2f005f1a2e025f01b29d4b80),
([w213,w0,w1,w207,w2,w3,w67,w147],0x102c1803d2d04501a5f0292b01a5f02189047054a00318064b9065034901b4e01920139011f012901973b03e3a021e041e2f004f1e2e04a72e01b1e4b90),
([w213,w0,w1,w2,w3,w67,w147,w204],0x1026d04702c180519b03d2d04503c74a01a5f0292b01a4801b4e03180619b06503490196d01920139011f012903e3a0026d045b2f004f2e4a01b19b0),
([w12,w0,w1,w24,w206,w2,w67,w204],0x104703c6e02b6a0273b02c1800571e045003d2d01b4e066e036e031801b501971e0139015f0192011f03e3a05f71e046a01a6e025f06e066e0),
([w0,w1,w2,w327,w3,w67,w147,w204],0x1021e04701879055a03d2d045074c4a01818d2a05a2e06a04f6a01a6a0292b01a6a0296a01b4e03180644e8065061d85a03490195a01920139011f06a012903e3a),
([w12,w0,w2,w280,w3,w67,w147,w204],0x1021e072b6a018790573b03d2d052b6a01b71e0318039806504f6a0586a0292b018b6a039801971e0192012b6a011f03a2db012906971e021da1cc06a2b0067b0296a0),
([w328,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c18056803d2d04503c6e01a6e0292b01a6e01b4e0318066e065034901971e01920139011f012903e3a071e4c4a0218d2a046a001a6e066e0),
([w12,w0,w1,w2,w282,w67,w147,w204],0x1021e04702c18056803d2d04503c6e01a6e0292b01a6e01b4e0318066e065034901971e01920139011f012903e3a06971e021c81d046a06e01a6e066e0),
([w12,w0,w1,w2,w3,w67,w283,w204],0x1021e04702c18056803d2d04503c6e01a6e0292b01a6e01b4e0318066e065034901971e01920139068012903e3a06971e022a046a001a6e066e0),
([w12,w0,w1,w2,w3,w67,w284,w147],0x1021e02c1804703d2d056804501a6e03c6e0292b01a6e031801b4e066e0650349019201971e0139068012903e3a021c81d071e4a1d046a001a6e066e0),
([w0,w1,w2,w329,w3,w67,w147,w204],0x1021e04702c21ee055a03d2d04505a74a05a2e02c5b2f01ee03c71e01a22a0292b01a4801ee01b4e034ba062c4ba065031d85a031be0195a01920139011f02a012903e3a),
([w0,w1,w206,w2,w329,w3,w67,w204],0x1047052a04505f71e02c7d2f03d2a03c71e0582b01a5f01a18d2e022a02c6903d2d0001b4e063fd065033fd031be0323fd01971e0139011f02a011a58019203e3a),
([w0,w1,w2,w330,w3,w67,w147,w204],0x1021e041e2a902c18055a03d2d04505a2e0218d2a045b2f055a03c1e2a901a5f0292b01a4801a4c5a01b4bb0318062c4bb065061d85a03490195a01920139011f0195a012903e3a),
([w331,w0,w1,w2,w3,w67,w147,w204],0x10273b04702c180573b03d2d04503c6e01a6e0292b01a6e01b4e0318066e065034901973b01920139011f012903e3a01d970218d2a046a004f6e01b6e0),
([w12,w0,w1,w2,w294,w67,w147,w204],0x10273b04702c180573b03d2d04503c6e01a6e0492b018b6e01b4e0318066e01b5034901973b01920139011f014f03e3a01d97021d1ad046a01d901a6e066e0),
([w12,w0,w1,w2,w3,w295,w147,w204],0x10273b04702c180573b03d2d04503c6e03c6e0492b018b6e01b4e031801dd6e065034901973b01920139011f012903e3a01d97021d1ad046a00296e066e0),
([w12,w0,w1,w2,w3,w67,w296,w204],0x1022a04702c18052a03d2d04503c6e03c6e0492b01a6e01b4e0318066e065034901971e0192013902a014f03e3a01d97022a046a001a6e066e0),
([w332,w0,w1,w2,w3,w67,w147,w204],0x1021e04702c18056803d2d04503c71e01a5f0292b01a4801b4e0318062aa065034901971e01920139011f012903e3a01d970218d2a0468001a2e4b062aa0),
([w0,w1,w333,w42,w2,w3,w67,w204],0x104705c1f041f3801ca71e02b7b05c3801ca71e02b1ef2ae05c380022a02c1802d2a0001b4e065c065c035c035c0318019280139011f01280128022a03e3a),
([w0,w1,w333,w2,w3,w67,w204],0x101d405c1f05c1f01d1e01d2b05c3802a202a1805c3d005c1b05c605c605c305c3028102810281028102810283e),
([w0,w1,w334,w2,w3,w67,w147,w204],0x1021e041e4a02c18057e0382d04503c1e1e801a4b0292b01a1f380027f045b2f07e1f001b7e0318067e065034901b7e0197f01920139011f012907f103e3a),
([w0,w1,w42,w151,w3,w67,w147,w204],0x1021e072b188018790781f0382d0781f075e1880181cb00781f04f71e0587b0292b018801cb01b4e0318067806780781881c03490191cb0192011cb011f011cb018803e3a),
([w0,w1,w42,w206,w2,w3,w67,w204],0x104705c1f04188019f1e1ca02b188019f385c022a02c1802d2a0071e4b02b188019f002801b4e0619f0619f0319f03180319f019280139011f01280192019f03e3a),
([w0,w1,w42,w206,w3,w67,w204],0x10471881ef05c1f05c1f02a202a1805c3803c1ca71e0582b1881ef05c3802805c1b05c605c605c305c3028102810281028102810283e),
([w0,w1,w42,w207,w3,w67,w147,w204],0x1021e041e18802c1807e1f0382d041f380027f041886807e1f03c1ca01a1ca0292b01a1f3807f01b7e0318067e067e01b7e03490197f01920139011f0197f012903e3a),
([w0,w1,w42,w3,w67,w147,w204,w250],0x1005e2a0273b05e1881c04702c1805e1ac1c05e3b0382d04188003c1ca03c1ca0492b019f0319f01b4e03180619f0619f0349015e0195e01920139011f019f03e3a),
([w0,w1,w335,w42,w3,w67,w147,w204],0x1021e072b188018790781f0382d0781f04f71e0587b0680188075e1880181cb00781f001b4e03180678067803490781881c0191cb0192011cb011f0188011cb03e3a),
([w0,w1,w333,w42,w3,w67,w204],0x10471fb05c1f05c1f03c1ca71e0582b7b05c3802a202a1805c38005c1b05c605c605c305c3028102810281028102810283e),
([w0,w1,w334,w42,w3,w67,w147,w204],0x1021e041e4a02c1807e1f0382d041f3803c1ca01a1ca0292b01a1f380027f041886807e1f001b7e0318067e067e034901b7e0197f01920139011f012907f103e3a),
([w0,w1,w42,w3,w67,w147,w204,w336],0x1005e2a0273b05e1881c04702c1805e29b1c05e3b0382d041f38003c1ca03c1ca0492b018b1f380329b01b4e0318062c29b061f1ac0349015e0195e01920139011f014f03e3a),
([w0,w1,w42,w3,w252,w67,w147,w204],0x1021f906802c18001f918001df1f0382d0418801df1f03c74a01a1fb0292c18803c1ca018801b1df0318061df01dd1df061df03490191f90192011f90191f9011f018803e3a),
([w0,w2,w280,w3,w13,w67,w147,w204],0x1021e072b188018790784b1c0781cc1c0782f0781f0382d0781f001b71e03180780787b1c061f7804f1880581880292b0781881c018b18807805d71e05d2012b1880011f03a1a80129),
([w0,w1,w151,w2,w3,w263,w67,w204],0x1071d021e018790781f03d780382d04f2ae0680582ae018b2ae071d00181cb03d78001b4e06780318062cd03490782ae1c0191cb011cb05d2011f0129011cb03e3a),
([w0,w1,w151,w2,w3,w264,w67,w147],0x101879021e072b1ea0382d05780781f058181ea06804f71e018b1f380181cb0075e1db057800318067801b4e06503490781db1c0192011cb05d1cb011f0129011cb03e3a),
([w0,w1,w206,w2,w3,w264,w67,w204],0x1041ea1ef0047d2f055c04505c1f03c4b0582b03c4b01a1f38022a02c18022a02d2a001b5c065c01b5c065031be031801928013905d28011f0128019203e3a),
([w0,w1,w206,w2,w3,w264,w67],0x10471ea1ef05c1f05c1f0582b1ea03c1e81e4b05c3802a1802a205c38005c605c1b05c605c305c3028102810281028102810283e),
([w0,w1,w207,w2,w3,w263,w67,w204],0x1041d021e02c1807e1f043d0382d01d0292b01a181d01a1f380041d027f07e1f001b7e067e0318062cd034901b7e0197f013905d2011f01290197f03e3a),
([w0,w1,w207,w2,w3,w264,w67,w147],0x102c18021e041e2f0382d04507e1f01a4b0292b03c1e2e01a1f38027f041ea6807f057e00318067e01b7e065034901b7e0192013905d7f011f01290197f03e3a),
([w0,w1,w2,w294,w13,w67,w147,w204],0x10273b04702c1805e71c05e1d05e2f029b0382d04188003c19f01a19f0492b05e19f1c029b01b4e03180619f05e2e01b19f034905d5e05d201390011f014f03e3a),
([w0,w1,w2,w3,w264,w67,w147,w250],0x105e2a05e1ea1c02c1800273b04705e29b1c0382d04505e3b003c1e80492b03c1e8018b1e8031e80318061e801b4e0650349015e0192013905d5e011f014f03e3a),
([w0,w1,w2,w3,w337,w67,w147,w204],0x10273b04702c18029b05e2a05e2f05e3b0382d04188019f03c19f03c19f0492b029b018b19f01b4e03180619f0319f0619f03490195e01920139019f011f014f03e3a),
([w0,w1,w2,w3,w13,w295,w147,w204],0x10273b04702c1805e71c05e1d05e2f05e3b0382d04188003c19f03c19f0492b05e19f1c018b19f01b4e031801dd19f05e2e0619f034905d5e05d201390011f012903e3a),
([w0,w1,w2,w3,w264,w252,w67,w147],0x102c1801f9180021f904701f90382d045051df01df1f01a1ea0291ea03c1ea03c1ea01a1ea0318061df01dd1df01b1df06503490192011f90191f905d1f9011f012903e3a),
([w0,w1,w334,w2,w3,w264,w67,w147],0x102c18021e041e1ea0382d04507e1f01a4b0292b03c1e801a1f38027f041ea68007e1f00318067e01b7e065034901b7e0192013905d7f011f012907f103e3a),
([w0,w1,w2,w3,w264,w338,w67,w147],0x102c1805e2a05e1ea1c0273b04700382d04505e29b1c05e3b03c1e80492b003c1e8018b1e80318061e8031e801b4e065034901920139015e05d5e011f014f03e3a),
([w0,w1,w2,w3,w339,w264,w67,w147],0x102c18021f906801f918000382d04501df1f01df1f01a1ea0291ea03c1ea03c1ea01a1ea0318061df01b1df01dd1df06503490192011f905d1f905d1f9011f012903e3a),
([w0,w1,w2,w3,w340,w67,w147,w204],0x101e1d071d07918a01d7018a018a7901d3b03d2d03d7918a03c903c18a01a18a02918a05818a01a18a01b4e033c9063c9061d83c9062cd034901971e0192d1d013901d013d38012903a1a8),
([w0,w1,w2,w3,w341,w67,w147,w204],0x1021e044d0187904d0218d2a04d4051ac0382d04504d03c4d01a4d0292b0294d01a4d01b4bc03180644bc061d81ac0650349019690192013905d5b5a011f012903a1a8),
([w68,w0,w1,w2,w3,w67,w307,w204],0x1021e071d0181d051fc03d2d051fc03c71e01a181d029391db01a53801b4e0618061fc065034901971e019206801538012903a2db01db4c01db1ad001fc50291e91db061fc0),
([w0,w1,w342,w2,w3,w67,w147,w204],0x1021e04702c18056803d2d04503c6a01a6a0292b01a6a074c4a0187c0419d0001b4e03180619d065034901b19d0197c01920139011f012906a03e3a),
([w0,w1,w24,w265,w3,w67,w147,w204],0x1021e04702c180683b480382d0419d03c701a1802b19c01a386804f71e0582d0429007c01b4e03180619d0619d0319d01b490197c01920139017c02f012903e3a),
([w0,w1,w24,w2,w266,w67,w147,w204],0x1021e04702c180748018380419d03c6a01a6a02b19c01a6a0571e03d2d04507c001b4e03180619d0619d0319d01b50197c0192013906a017c011f03e3a),
([w0,w1,w343,w2,w3,w67,w147,w204],0x1021e04702c18054a03d2d04503c6b01a6b0292b01a6b0027f041c9054a001b1c90318061c9065034901b1c90197f01920139011f012906b03e3a),
([w0,w1,w206,w2,w266,w3,w67,w204],0x1047051ef045071d047d003c6a0582b01a6a01a6a021d02c1803d2d0181d001b4e067d065067d031be0318019280139011f06a0128019203e3a),
([w0,w1,w207,w2,w3,w67,w267,w147],0x1021e02c18041c903d2d054a04501a6b03c6b0292b01a6b027f07f047054a0031801b1c9061c9065034901b1c9019206b0139011f01290197f03e3a),
([w0,w1,w2,w344,w3,w67,w147,w204],0x1026d04702c18056803d2d0450026d0418e003c74a01a181d0292b01a4804f2e4a01b18e03180618e06501b18e03490196d01920139011f05d6d012903e3a),
([w0,w1,w2,w208,w3,w67,w267,w147],0x1026d02c180418e02d6d0568045026d06d047001a181d03c3b4a0292b01a4804f74a031801b18e0618e06501b18e034901920196d0139011f05d6d012903e3a),
([w236,w0,w2,w280,w3,w67,w147,w204],0x1021e071cc018790573b03d181cc052b1dc01b71e031801da06504f1dc0581dc0292b018b1dc01da0191b901da011b9011f03a1a8012901e1cc00791dc01f1b91cc031cc1b90291dc0),
([w205,w0,w1,w2,w315,w67,w147,w204],0x10218904702c180519b03d19b04503c74a01a5f0292b01a1f3801b4e03180619b06503490195a01920139011f012903e3a002189041db68019b1f03c4a38c01b19b0),
([w205,w0,w1,w2,w345,w67,w147,w204],0x10275e04702c18054803d2d04503c6c01a6c02b19c018b6c01b4e0318066c01b5036c0195e01920139011f014f03e3a00248046b05e1f4803c6c01b6c0),
([w205,w0,w1,w2,w346,w3,w147,w204],0x10275e056903d2d04702c1804503c6c03c6c018b6c02b19c01b4e031806501dd6c03490195e0192011f0139012903e3a0026905e1f69046b03c6c01b6c0),
([w205,w0,w1,w2,w347,w3,w67,w204],0x10470548045021d02c1803d2d03c6c0582b01a6c03c6c01b4e066c0650318031be01d0139011f0192014f03e3a0046b05e1f48021d03c6c01b6c0),
([w213,w0,w1,w2,w270,w67,w147,w204],0x10218904702c18055e03d5e04503c74a01a5f0292b01a5f01b4e03180619b06503490195e01920139011f012903e3a0023804381db004f3838c01b19b0),
([w205,w0,w1,w348,w2,w3,w67,w147,w204],0x1020402c072cc0380403c01a02b01a074a0181d0403819b001b0306060301b0190190101010103e002040385f03c05e6c01b0),
([w205,w0,w1,w2,w208,w270,w67,w147],0x102c1805e1d1c0450238047001a1fb0292b01a2cc04f73803180619b06501b4e034901920139011f05d5e012903e3a02189045e1db0019b03c5e4a01b19b0),
([w205,w0,w1,w2,w3,w349,w67,w204],0x1047021d0187905e19b1c043d0382d03c74a0292b01a181d01a3d3801b4e0619b0618062cd034901d013905d2015e012903e3a0041d021d05e3d19b03c5e4a01b19b0),
([w0,w1,w2,w350,w3,w67,w147,w204],0x10275e04702c1805e481c0382d04383fe05e72805e2a045b2f05e2e03c2ce01a181c02b19c01a3838c03c3f5e01b4e0318063ca063ca01b3ca031a3ca0195e01920139015e015e014f03e3a),
([w205,w0,w1,w217,w2,w3,w67,w147],0x102c180382d04501a1ca0292b01a1f3802189047000318064bd065034901b4e01920139011f012904a2803e3a021e041e3b04a1f1e03c1e3b04a72801b1e4bd0),
([w205,w0,w1,w24,w206,w2,w3,w67,w204],0x10402cc0403c02b01a0202c02d0071ca040002d01b0606030301b0190101010190103e0040385f03c0204b1c01b0),
([w205,w0,w1,w24,w207,w2,w3,w67,w147],0x102c0380401a02b01a02040738002d0400074a0306060301b01b0190101010190103e020401e5f03c06c02ce01b0),
([w205,w0,w1,w24,w2,w208,w67,w147],0x102c18023804701a2cc02b19c018b73802d1f1d04501f7384c00318063ff01b4e033ff01b50192013905d7380148011f03e3a023b2a043b6807383b3f03c3b7b0481f1c01b3b3ff0),
([w351,w0,w1,w2,w3,w67,w147,w204],0x10218904702c180519b03d2d04503c6c01a6c0292b01a6c01b4e0318066c065034901975a01920139011f012903e3a002189046b019b1f04f6c01b6c0),
([w205,w0,w1,w2,w3,w277,w147,w204],0x10274be04702c180519b03d2d04504f6c01a6c0292b01a6c01b4e0318066c06503490195a01920139011f012903e3a0024882a046b019b1f04f6c01b6c0),
([w205,w0,w1,w2,w3,w278,w67,w204],0x1047021d02c180519b04503d2d03c6c0292b01a6c01a6c01b4e066c0318065034901d01390192011f012903e3a0046b021d019b1f03c6c01b6c0),
([w205,w0,w1,w2,w3,w279,w67,w147],0x102c180218904703d2d0450519b01a6c0292b04f6c01a6c0318066c01b4e06503490192013901975a011f012903e3a02189046b06c019b1f03c6c01b6c0),
([w0,w1,w2,w352,w3,w67,w147,w204],0x10275e04701879056903d2d04506b01818d2a05e2e053f4803c6b03c6b0292b018b6b04f6b01b4e03180644e906501b1d85e03490195e01920139011f06b012903e3a),
([w205,w0,w2,w280,w3,w67,w147,w204],0x10271b9072b6b01879056903d2d052b6b01b74bf0318039906504f6b0586b0292b018b6b03990191b90192012b6b011f03a12bf01290021b91cc06b2b0691f3801b4b04f6b0),
([w353,w0,w1,w2,w3,w67,w147,w204],0x1021d04702c18054a03d2d04503c6c01a6c0292b01a6c01b4e0318066c065034901971d01920139011f012903e3a0021d046b04a1f3803c6c01b6c0),
([w205,w0,w1,w2,w282,w67,w147,w204],0x1021d04702c18056903d2d04503c6c01a6c0292b01a6c01b4e0318066c065034901d01920139011f012903e3a0021d046b0691f3803c6c01b6c0),
([w205,w0,w1,w2,w3,w67,w283,w204],0x1021d04702c18056903d2d04503c6c01a6c0292b01a6c01b4e0318066c065034901d01920139011f012903e3a0021d046b0691f3803c6c01b6c0),
([w205,w0,w1,w2,w3,w67,w284,w147],0x1021d02c1804703d2d054a04501a6c03c6c0292b01a6c031801b4e066c0650349019201975a0139011f012903e3a021d06c046b04a1f3803c6c01b6c0),
([w0,w1,w2,w354,w3,w67,w147,w204],0x10239a04702c1d0573b03d2d045039a039a1d02c1d03d4803c5f01a21d0582b01a1f38039a01b4e03239a062c1d065031d85e031be0195e01920139011f01d014f03e3a),
([w0,w1,w206,w2,w354,w3,w67,w204],0x10470573b04501d702c1d03d1fb03c5f0582b01a1f3803c18d2e021d02c1d03d2d0001b4e0648906503489031be03248901973b0139011f01d011a58019203e3a),
([w205,w0,w1,w206,w2,w3,w67,w289],0x102c707a1fb1c04503c7280582b01a1f38002c1d03d2d0034e067a065031be037a0197280139011f011a58019203e3a0041d01f383b2a03c3b4b021d01b7a0),
([w205,w0,w1,w206,w207,w2,w3,w67],0x104502b6b01a6c0470571ca002c1803d2d002728066c065036c01b4e03180139011f015f019728019203e3a046b05f1e1f03c6c06c025f01b6c0),
([w205,w0,w1,w206,w2,w208,w3,w67],0x104504700582b01a1f2cc01a7581ca02c1802d1f1d025f0064c806501b4e031be03180139011f05d728011a58019203e3a043b1ef01fb1f5c07283b5c03c3b7b023b2a01b3b4c80),
([w355,w0,w1,w2,w3,w67,w147,w204],0x1021d04702c180519b03d2d04503c74a01a181d0292b01a1f3801b4e03180619b065034901973b01920139011f012903e3a0021d041d019b1f03c2e4a01b19b0),
([w205,w0,w1,w2,w3,w67,w298,w147],0x1021d02c1804703d2d0519b04501a181d03c74a0292b01a1f38031801b4e0619b0650349019201975a0139011f012903e3a021d019b041d019b1f03c3b4a01b19b0),
([w0,w1,w2,w3,w356,w67,w147,w204],0x1021e04702c1d01cf01cf1d041d05e481c03d2d043d01cf03c71e01a21d0292b01a7b01a3d3801b4e0321cf062c1d061d85e062cd03490191cf0192013901d011cf012903e3a),
([w205,w0,w1,w2,w238,w208,w67,w147],0x102c1d03d2d0470057906d01a2d1d0292b04f73801a1f1d0348a0648a01b4e06503490196d013905d6d05d1f012903e3a06d1d041d06d01d5e1c03c3b18901b3b48a0),
([w0,w1,w357,w2,w3,w67,w147,w204],0x1021e041e3b02c18051e3b0382d04503c1e3b01a4b0292b01a1f38019e1e027c045b2f0001b1af0318061af065034901b1af0197c01920139011f012907c103e3a),
([w0,w1,w24,w273,w3,w67,w147,w204],0x1021e041e3b02c18019e3b0382d04381bd03c1e3b01a202b19c01a4804f1e19e02d7c04290019e01b1af0318061af061af031af01b490197c01920139017c0197c012901ed3a),
([w0,w1,w24,w2,w274,w67,w147,w204],0x1021e041e3b02c18019e3b023804382f03c1e3b01a18c02b19c01a382e051e19e02d7c045019e001b1af0318061af061af031af01b50197c0192013905d7c017c011f03e3a),
([w0,w1,w2,w3,w277,w147,w204,w249],0x10024be021e05a2f041bd02c1801f5a055a03d2d0450291aa04f1aa01a1aa0292b01a1aa05a2e01b1aa0318061aa065034900195a01920193905d1f0192901ed3a),
([w0,w1,w2,w3,w279,w67,w147,w249],0x10239b2a05a2f02c180021e041bd01f5a03d2d045055a0291aa01a1aa0292b04f1aa01a1aa05a2e0318061aa01b1aa065034900192019390195a05d1f0192901ed3a),
([w0,w1,w2,w3,w358,w67,w147,w204],0x1021e041bd02c1801aa021ee05a2f055a03d2d04501ee04f1aa01a1aa0292b01ee01a1aa01b1aa0318061aa031aa06503490195a0192013901aa011f012901ed3a),
([w0,w2,w280,w3,w67,w147,w204,w249],0x10021b9021e01b92f01ba3b0187901f69051e3b03d2d052b1bd01b94b1c01b1e1ba031801ba0650291bd04f1bd0581bd0292b018b1bd01ba00191b901920191b905d1f03a1a801929),
([w0,w1,w206,w273,w2,w3,w67,w204],0x1041bd051e3b04501aa1e7a02b1bd01aa3818c01aa02b1bd01f5c4b0021d02c1803d2d002801b1aa061aa065031aa031aa0318019280139011f012801aa019201ed3a),
([w0,w1,w206,w273,w3,w67,w204],0x107a3b07a3b01d2c07a1e01d2b01a1f4b5f07a1e01d2c01d1802807a1b07a607a607a307a3028102810281028102810281ed),
([w0,w1,w206,w2,w274,w3,w67,w204],0x1041d051e3b04507a3b041d003c1e3b0582b01a18c01a2e4b021d02c1802d1d021d001b7a067a065067a031be0318019280139011f05d280128019203e3a),
([w0,w1,w24,w2,w3,w67,w147,w225],0x1021e04702c18019e3b0382d04382a903c71e01a7b02b19c01a2a9019e1e02d1d1ad042a91d0001b4e03180639c0639c0339c01b39c01971e0192013901480148015e39c03e3a),
([w0,w1,w24,w2,w359,w3,w67,w204],0x104702a3b4804382ae021e02c180382d03c71e02b19c02a01a182a04871e042ae1d002d7c001b4e063cb063cb0318033cb01b3cb0197c0139017c027c017c017c03e3a),
([w0,w1,w24,w2,w360,w3,w67,w147],0x102c180382d04381ea021e04704873b01a2ab02b19c01a1e803c71e02d7c042af0071e5e4a00318063cc063cc01b4e033cc01b1e83cc01920139017c07c1017c017c03e3a),
([w1,w24,w2,w361,w3,w67,w147,w204],0x1021e04702c27c02a3b480382d04384c90197c0197c0139017c03c71e01a22a02b19c02a017c04871e02d7c041d4c9002fb001b4e032fb062fb062fb03e3a032fb01b2fb),
([w0,w24,w2,w362,w3,w67,w147,w204],0x101e182d04702c1802a3b480382d04384cb01b4e03182d064801cd03c71e01a182a02b19c02a01cd071e4b02d1cd041d4cb001cd001971e019182d0139014803e3a0148014b4ca),
([w0,w1,w24,w2,w3,w363,w147,w204],0x101e182d04702c19d0683b480382d0419d03c71e01a182a02b19c068071e4b02d2a0419d0001b4e03180619d0619d0319d01b19d01971e019182d013901480148014b4ea03e3a),
([w0,w1,w24,w2,w3,w67,w147,w364],0x101e19e04702c24cc019e3b0382d04383cd03c71e01a22a02b19c02a019e1e02d2a041d3cd0001b4e031af061af061af031af01b1af01971e0192013901480148015e4b03e3a),
([w0,w2,w362,w3,w67,w147,w204],0x101cd1801d401cd1802a501cd2d02a501d1e01cd2d01d2c01cd01d1e01cd2a01d2b02a3801cd01d701cd1801d3902a503e3a48014ca494b),
([w1,w24,w2,w365,w3,w67,w147,w204],0x1021e041e3b02c180481e3b0382d043848b0197c0192017c017c03c1e3b01a18c02b19c01a39d017c0481e1c02d7c044b0017c001b2c80318062c8062c803e7c032c801b2c8),
([w0,w1,w217,w2,w3,w67,w147,w276],0x101e19e041e3b02c18019e3b0382d04503c1e3b01a4b0492b01a53800274cc0470001b1af0318061af065034901b4e01480192013901538014f04b15e1c03e3a),
([w1,w217,w2,w365,w3,w67,w147,w204],0x1021e041e3b02c18054a0382d0450191e4a01920148011f03c1e3b01a4b0292b01a1f380129002189044b00001b2c80318062c806503e32c8034901b2c8),
([w0,w1,w217,w206,w2,w3,w67,w204],0x1044d051e3b04503c5902b4d01a59021e3b02c1802d1f3800044d000218d2a01b5906590650359031801b590191ca0139011f011a4b019204b28103e3a),
([w0,w1,w24,w2,w208,w67,w147,w276],0x1019e2a1c043b19e02c180023804703c3b3f01a18c02b19c018b738002d51d045019e001b1af0318061af01b4e031af01b501480192013905d73801480155e03e3a),
([w0,w1,w24,w2,w3,w67,w366,w204],0x1022a04701879019e2a1c0382d043829c03c71e03c182a02b19c02a019e1e02d2a041d29c0001b4e028e18061af061af031af01b1af01971e0192013901480148015e4b03e3a),
([w0,w1,w24,w206,w2,w208,w67,w147,w204],0x103b2a0402c00380403c01a02b01a2e03b2a002c04800501f2a040590039e01b030601b030301b0190190105d010190103e),
([w0,w1,w24,w206,w2,w287,w67,w204],0x104705c5f1c02c3ce03c2dc02b3ce01a2dc022a02c18000571e0450005c01b4e062dc032dc032dc031801b501971e0139015f011a7b0192011f03e3a),
([w0,w1,w24,w206,w2,w3,w67,w204,w289],0x1002c040381c0383b0403c03c02b01a00202c02d001bf7a03b7a040002d0301b0606030301b0190190101010190103e),
([w0,w1,w24,w206,w2,w208,w67,w204],0x1044d0044d03c5902b4d0591a023b2a02c18025f00518c045059002d1f2a01b59065901b590359031801b50193b2cc013905d385f011a2f90192011f03e3a),
([w0,w1,w217,w2,w3,w67,w147,w204],0x1021e044d02c18057e0382d04503c5901a590292b01a59002189044d0001b5903180659065034901b590191e4a01920139011f012904a2803e3a),
([w0,w1,w24,w207,w2,w208,w67,w147],0x102c18021e044d01a5902b4d0591a023b2a044d059002d1f1d0450590053b3f0318065901b59035901b5901b50192013905d1e5f011a1c0193b7b011f03e3a),
([w0,w1,w24,w2,w208,w67,w147,w253],0x10183b2a0018790021e047019e4d1c01a4d02b19c018b4d053b19e02d1f1d045019e0061af0318061af01b4e031af01b5012dd0192013905d71e011a7b011f03e3a),
([w0,w1,w24,w2,w208,w67,w254,w147],0x1002c180793b68021e039e04701a182a03c3b2a02b19c018b71e039e2a054804501f71e4c00318028e48c0648c01b4e031a48c01b501920193b2a013905d71e0148011f03e3a),
([w0,w1,w367,w2,w3,w67,w147,w204],0x1021e04702c1805680382d04503c4d01a4d0292b01a4d04d01818d2a0419d0001b4e03180619d065034901b19d01971e01920139011f0129015a4b03e3a),
([w0,w1,w24,w309,w3,w67,w147,w204],0x1021e04701879019e681c0382d0419d02f01a1802b19c01a386804f71e02d291d04290019e01b4e03180619d0619d01b19d01b4901971e0192013901385f011a7b012903e3a),
([w0,w1,w24,w2,w310,w67,w147,w204],0x1021e04702c1804d018380419d03c4d01a4d02b19c01a4d0571e02d1f1d045019e001b4e03180619d0619d0319d01b501971e0192013901480148011f03e3a),
([w0,w1,w2,w3,w278,w368,w67,w204],0x104705a74a039299021e02c2990055a04503d5a01ee03c2fc0292b0582fc01ee01a2fc01b4e062fc03a2fc0322fc06503490195a01939002a05d1f0192901ed3a),
([w351,w0,w1,w2,w3,w279,w67,w147],0x102c180218904703d2d0450519b01a6c0292b04f6c01a6c0318066c01b4e0650349019201390195a011f012903e3a02189046b0019b1f04f6c01b6c0),
([w0,w1,w2,w3,w279,w369,w67,w147],0x102c180239b2a05a2f021e041bd003d2d04501f5a055a01a1aa0292b0291aa04f1aa01a1aa0318061aa05a2e01b1aa065034901920193900195a05d1f0192901ed3a),
([w370,w0,w2,w280,w3,w67,w147,w204],0x1021e072b2c9018790573b03d2d052b2c902bf71e0183a1b9048d052bf04f2c90582c90292b018b2c9048d02bf71e021a802db2b2c901f1a82db03a1a80292c902bf71c02bf181da02c91fa48d02bf1f1c00291fa2c90),
([w0,w2,w280,w371,w3,w67,w147,w204],0x1021e072b3cf018790573b03d2d052b3cf01b94b1c0181b901b92e01f7b01b71e0318062b4eb065004f3cf058183cf0292b018b1f380291b91ab03490191b90192011b9011f003a1a80129),
([w0,w2,w372,w280,w3,w67,w147,w204],0x1021e072b2cf018790573b0382d052b2cf01b71e031804cd06504b71e0181b91cc02cf1fa4cd0004f2cf0582cf0292b018b2cf03490492cf01971e0192012b2cf011f01a82bf011b94b0129),
([w0,w2,w280,w3,w373,w67,w147,w204],0x1021e072b39f018790783b6902d1b91cc0782e057803d2d0578001b71e0618078006504f39f05839f0292b018b39f018b539f07801971e0192012b1db02db690157803a1a80129),
([w0,w2,w374,w280,w3,w67,w147,w204],0x1021e071cc018790573b03d2d052b3a801b71e01da01da06501cc71c001da05781cc004f3a80583a80292b018b3a801da01da01971e0192012b3a8011f03a1a80191b91cc0129),
([w0,w2,w375,w280,w3,w67,w147,w204],0x1021e02d82b01879051e3b03d2d052b2d801b4b031804ce065004b181da02d81fa4ce05784b004f2d80582d80292b018b2d803490492d80194bf0192012b2d8011f01a82bf0194b0129),
([w0,w2,w280,w3,w67,w147,w204,w376],0x100181cc021cc01ba2e071ba0187905690518c03d2d052b2fd001b4b028e1801ba01b504f2fd04f2fd0582fd0292b018b2fd01ba01ba48e1c01971ba0192012b2fd011f03a1a80129),
([w0,w2,w280,w238,w3,w67,w147,w204],0x101e1cc071cc07918a01cc3b01da03d2b18a01e1cc007918a001b71e032d1da01da063d38064b04f18a05818a0292b018b18a05818a01da01971e0192d1cc012b18a013d3805d1b91cc03a1a80129),
([w0,w2,w280,w208,w3,w67,w147,w204],0x1023b7b04d2b01879057802d1f1cc052b4d0021b91cc04d2b001b18c031802fe06501b18c04f4d0584d0292b018b4d04f4d02fe019690192012b4d011f05d6903a1a80129),
([w0,w2,w280,w3,w67,w147,w204,w251],0x100781cc1c021e0782f071ba018790057803d2d0578064b01b71e03180780650781bc1c04f1bc0581bc0292b018b1bc078016901971e0192012b1bc0153803a1a80129),
([w0,w2,w280,w3,w67,w254,w147,w204],0x101da00071cc018790791a9057b03d181cc05781cc052b1a901b71e0318028e4b01da06504f1a90581a904f1a90292b018b1a901da01971e01920191b91cc012b1a9011f03a1a80129),
([w0,w1,w2,w3,w377,w67,w147,w204],0x101e1d071d01879071d018a07918a0573b03d2d052b18a048f04f18a01a18a0292b01d01a18a01b4e03180648f061d848f065034901971e019182d012b18a014b01538012903e3a),
([w0,w1,w2,w3,w378,w67,w147,w204],0x10273b0470187904d01818d2a04d4051ac03d2d04504d04f4d0584d0292b04f4d018b4d01b4e03180644ec01b1d81ac065034901973b019201390169011f012903e3a),
([w0,w1,w151,w306,w3,w67,w147,w204],0x1021e071ba01879057803d2d057801bc058181d0292b01bc03c701a18001a507801b4e0318067806501b490781bc1c01971e0192012b1bc015380129011a1bc03e3a),
([w0,w1,w151,w2,w3,w67,w307,w204],0x1021e071ba01879057803d2d057804f29c05829c068018b29c071ba0181d00578001b4e06180678065034907829c1c01971e0192012b29c015380129015a29c03e3a),
([w0,w1,w2,w379,w3,w67,w147,w204],0x1021d0418e02c18056802d1d0450021d0418e003c5901a590292b01a590495901b590318065906501b5903490193b4a01920139011f05d5a4a012903e3a),
([w0,w1,w2,w282,w208,w67,w147,w204],0x1021d0418e02c180021d0418e056802d1d04505903c5901a590292b0495901a5901b590318065901b590650349019690192013905d69011f012903e3a),
([w328,w0,w1,w2,w282,w67,w147,w204],0x1021e04702c18056803d2d04503c6e01a6e0292b01a6e01b4e0318066e065034901971e01920139068012903e3a06971e021c81d046a001a6e066e0),
([w0,w1,w2,w379,w282,w67,w147,w204],0x1021d0418e02c1806802d1d0450021d0418e003c5901a590292b01a590495901b590318065906501b5903490196901920139011f05d69012903e3a),
([w0,w1,w2,w208,w3,w67,w283,w204],0x1022a0418e02c1806802d2a0450022a0418e003c5901a590292b01a590495901b590318065906501b5903490196901920139011f05d69012903e3a),
([w0,w1,w2,w208,w3,w67,w284,w147],0x1021d02c180418e02d1d0568045021d0590418e001a5903c590292b01a5904f59031801b59065906501b59034901920193b4a0139011f05d4a4cf012903e3a),
([w353,w0,w1,w2,w3,w67,w284,w147],0x1021d02c1804703d2d054a04501a6c03c6c0292b01a6c031801b4e066c0650349019201d0139011f012903e3a021d0046b04a1f3803c6c01b6c0),
([w0,w1,w2,w379,w3,w67,w284,w147],0x1021d02c180418e02d1d068045021d00418e001a5903c590292b01a5904959031801b59065906501b59034901920193b4a0139011f05d4cf4a012903e3a),
([w0,w2,w380,w3,w67,w147,w204],0x101ce1801d401ce1802a1f01ce1d02a1f0288028801d2c02a1f01d1e01ce28801d2b02a38028801d701ce1801d3902a1f03e3a1ca01294b4d8),
([w0,w1,w206,w207,w2,w208,w3,w67,w147],0x102c01f1d0401e04001a02b01a01a2e03b2a04050590002c01f1d05f003b2a03060601b0301b03019010105d0101901903e),
([w0,w1,w2,w3,w381,w67,w147,w204],0x1023d8041d02c1d02a03d82a02c1d052a03d2d04501d03c5f01a22a0492b03d801a4801b3b1ac0323d8062c1d031d81ac0650349019480192013901948011f014f03e3a),
([w0,w1,w2,w286,w3,w67,w288,w204],0x1027071d00573b03d2d052c2a01d702990182c29903d6903c29905829902929901a29902995801b4e0321d062c1d0650183a031be01971e01920192c29901f192a00192901ed3a),
([w0,w1,w206,w2,w382,w3,w67,w204],0x104702a3b1fb043d071e7a5f047d2f003c71e0582b01a2ab01a2e7b022a02c6903d2d02d2a001b4e06498062cd06498031be032498019280139012802a0128019203e3a),
([w0,w1,w206,w2,w383,w3,w67,w204],0x10470518c0450041d055c5f03c5f0582b01a1f3803c2e4b021d02c1803d2d021d001b4e064d906501b29d4d9031be0318019280139011f01d0128019203e3a),
([w1,w206,w2,w361,w3,w67,w204],0x101d402a1f02a1f02810281028101d1e01d2b02a38028102a202a2c1d02a3d0281002ff1b02ff602ff602ff302ff302a32ff),
([w0,w206,w2,w362,w3,w67,w204],0x101d402a502a501d1e01d2c02b901d1e01d2b02a3802b902a2d02a1802a3d02b9001d701d3902a503e3a2ab011a582b84b02a2d),
([w0,w1,w206,w2,w3,w363,w204],0x107d2c02a507d2c01d1e07d2b02a3802a2d07d2c02a3d007d1b07d607d607d307d301d707d3902a5011a5818a4b02a2d07d3),
([w0,w1,w206,w2,w3,w67,w364],0x107a707a3b02a507a1e01d2b02a3807a702a2c1d02a3d007a1b07a607a607a307a307a701d3902a5011a583cd4b02a207a3),
([w384,w0,w1,w206,w2,w3,w67,w204],0x1047055c04503c71e0582b01a5f022a02c1803d2d001b4e065c065031be031801971e0139011f011a58019203e3a05f71e02c7d2f01f5c01a282e022a035c0),
([w0,w1,w206,w2,w3,w385,w67,w204],0x1041d0041d055c04501d03c5f0582b01a582e4b01a5f022a02c18022a03d2d001b5c065c01b5c065031be03180195f01390195f011f011a58019203e3a),
([w0,w1,w206,w2,w3,w385,w67],0x10473bd1ef05c1f05c1f0582b3bd01a75f581e05c1a1c02a1802a205c3d005c605c1b05c605c305c301391ef3bd0195f71e05c1f011a587b3bc02a205c3),
([w386,w0,w1,w206,w2,w3,w67,w204],0x1071d0573b052c3903c1dc0581dc01a1dc021d02c1803d181d001b4e067d065031be031801971e0139011f011a58019203a7d01d707d3901f5c5f01dc5801dc037d0),
([w0,w1,w206,w2,w387,w3,w67,w204],0x104701ef3b1d043d071d02a003c18a05818a01a18a01a18a02a2d02c1803d2d018a001b4e067d067d067d031be031801971e012c18a013d1ef015f011a58019182d03e3a),
([w0,w206,w2,w380,w3,w67,w204],0x101d402a1f02a1f028801d2c02a1f01d1e01d2b02a38028802a202a1802a3d0288001d701d3902a1f03e3a1ca011a584d84b02a2),
([w0,w1,w206,w2,w3,w388,w204],0x107d2c02a1f07d2c01d1e07d2b02a3802a207d2c02a3d007d1b07d607d607d307d301d707d3902a1f011a581a94b02a207d3),
([w389,w0,w1,w206,w2,w3,w67,w204],0x10470573b04503c5f0582b01a1f38021d02c1803d2d001b4e067a065031be031801973b0139011f011a58019203e3a07a702c1d01f5c5f03c282e021d037a0),
([w0,w1,w206,w207,w2,w3,w67,w289],0x102c1d07a1c04503c2ca02b1d01a2ca0041d053b2a0002c1d03d2d007a032ca062ca065032ca01b2ca032ca0195f0139011f011a4b0193b4b019203e3a),
([w0,w1,w206,w2,w390,w3,w67,w204],0x1041d07a3b041d02a041d003c3b1c0582b01a2a1c01a582e2ab022a02c1d02d2a02d2a001b7a067a067a01b7a031be037a0193b1fb0139012a5f05d285f011a58019203e3a),
([w0,w1,w206,w2,w390,w67,w204],0x107a3b07a3b01d2c07a1a1c01d2b01a1f58382bd1c07a22a01d2c01d2007a1b07a607a1b07a307a307a11c01d3905d1f5f1ca011a584b2bd01d207a3),
([w0,w1,w206,w207,w2,w208,w3,w67],0x1045044d002b4d01a590591a044d053b5c059002c1802d1f1d025f0023b2a065906501b59035901b5903180139011f05d1e5f011a2fa0193b7b019203e3a),
([w109,w0,w1,w206,w2,w3,w67,w204],0x1047055c04503c6a0582b01a6a022a0182a03d2d001b4e065c065031be031801971e0139011f011a58019203a2db01d70397d06a06a58022a065c0),
([w0,w1,w113,w206,w3,w67,w204],0x107d405c505c502a207d405c3d01d1e07d2b02f05c05c1b05c605c605c305c1b01d707d3905c502a20118c1a5805c3),
([w0,w1,w206,w2,w3,w381,w67,w204],0x1041d02a02c1d052a04501d03c5f0582b01a5818d2e01a5f022a02c1d003d2d001b3d9063d9033d9065031be0323d90195f01390195f011f011a58019203e3a),
([w0,w1,w206,w2,w208,w3,w67,w253],0x10051ef0450047007a4d1c0582b01a4d04d1a0181d0181d02d1d021d0067a067a06501b4e031be0318012dd0139011f05d71e011a58019203e3a),
([w305,w0,w1,w206,w2,w3,w67,w204],0x1047055c04503c71e0582b01a1f38022a02c1803d2d001b4e065c065031be031801971e0139011f011a58019203e3a07a7041d05c1f01a2e4b022a065c0),
([w0,w1,w391,w2,w3,w67,w204],0x107a705c505c507a1e01d2b05c3807a702a1805c3d005c1b05c605c605c305c182a07a701d3905c5011a581e94b02a205c3),
([w0,w1,w206,w306,w2,w3,w67,w204],0x1047055c04503c19902b1bc01a1990199041bc01990022a02c1803d2d005c01b4e061990650319901b199031801971e013901538011a4b01284b019203e3a),
([w308,w0,w1,w206,w2,w3,w67,w204],0x1047052dd04503c6b0582b01a6b021d0181d03d2d001b4e067d065031be031801971e0139011f011a58019203a7d06b0397d05f5c1f06b58021d067d0),
([w0,w1,w206,w309,w3,w67,w204],0x107d407a1f1c07d402f07d2b01a51ef4b07a707d401d1807d07d1b07d607d607d1b07d307a707d39011f1ef5f015f1a5801d2907d3),
([w0,w1,w206,w2,w310,w3,w67,w204],0x1047051ef04504d047d003c4d0582b01a4d01a4d021d02c1802d1d0181d001b4e067d065067d031be031801971e0139011f01285f011a58019203e3a),
([w0,w1,w207,w2,w315,w67,w147,w204],0x1021e041e3fe02c18057e03d7e04503c38c01a4b0292b01a1f38002189043fe68057e001b7e0318067e065034901b7e0191e4a01920139011f01290195a4a03e3a),
([w1,w207,w2,w365,w3,w67,w147,w204],0x1021e041e48b02c18054a0382d0450197f0192017f011f03c39d01a4b0292b01a1f3801290027f044b054a0197f001b49903180649906503e7f034901b39d499),
([w0,w1,w207,w2,w3,w392,w67,w204],0x1041d021e01879057e04503d2d01d0292b01a181d01a5380041d021d057e001b7e067e0618065034901b7e0191e4a013901920153801290195a4a03e3a),
([w0,w207,w2,w380,w3,w67,w147,w204],0x1021e041d02c18054a03d4a04501ce0318062c1d06501d01a181d0292b01a1f3801ce0021ce041d054a01ce00191e4a01920139011f03e3a01290194a4ed),
([w0,w1,w207,w2,w3,w388,w147,w204],0x1021e041c902c18054a03d4a04501d01a181d0292b01a1f380021d041c9054a001b1c90318061c9065034901b1c90191e4a01920139011f01290194a4ee03e3a),
([w0,w1,w393,w2,w3,w67,w147,w204],0x1021e041c902c18057e03d2d04503c4d01a4d0292b01a4d0021d041c904d001b7e0318067e065034901b7e0191e4a01920139011f01290195a4a03e3a),
([w0,w1,w113,w207,w3,w67,w147,w204],0x1021e041c901879057e03d2d0450021d0419c0518b03c1e1d01a2d0292b02f07e01b7e0318067e06501b7e01b490191e4a019201390153801918b4a012903e3a),
([w0,w1,w207,w2,w3,w67,w298,w147],0x1021e02c18041c903d2d04d04501a4d03c4d0292b01a4d021d07e041c9057e0031801b7e067e065034901b7e01920191e4a0139011f01290193b4a03e3a),
([w0,w1,w2,w3,w394,w67,w147,w204],0x1021e041d02c1d01e1d049a1d041d054803d2d045049a03c1e3cd01a21d0292b01d01a53801b3da033da063da061d83da065034901948019201390194b01538012903e3a),
([w0,w1,w207,w2,w238,w208,w67,w147],0x102c1d03d2d043d0057903a901a2d1d0292b04f3d1e01a1f1d03a91d041d01893d1e051d0033a9063a901b2cd065034901b3b3a90192d1d013905d3d1e05d1f01290193b18903e3a),
([w331,w0,w1,w2,w294,w67,w147,w204],0x10273b04702c180573b03d2d04503c6e01a6e0492b018b6e01b4e0318066e01b5034901973b01920139011f014f03e3a01d97021d1ad046a004f6e01b6e0),
([w0,w1,w2,w294,w395,w67,w147,w204],0x10273b04702c1805e71c05e1d05e2f05e3b0382d04188003c19f01a19f0492b05e19f1c018b19f01b4e03180619f05e2e01b19f034905d5e05d201390011f014f03e3a),
([w0,w1,w2,w238,w208,w67,w254],0x102a7968019a01d2c02a502a18019a02a3b01d2b04f71e4a2de02a1801ae28e01ae601ae1b01ae601ae302a3b01d3905d6d74a02a1f01296d7b01ae3),
([w0,w1,w396,w2,w208,w3,w67,w147,w204],0x1020402c0502d0400204004f03aa02904804f03b4a0202b01f0591ac001b03060601b0303019019010105d01016d03a),
([w0,w1,w2,w208,w3,w397,w147,w204],0x1026d044d02c4d055a02d6d044d0026d044d003c4d01a4d0292b01a4d04f4d01b4da0318062c4da06501b1ac4ef03490196d019205d39011f05d6d012903a1a8),
([w1,w2,w365,w208,w3,w67,w147,w204],0x1026d0418c02c18055a02d6d0450026d0448b4b00196d0192016d011f05d6d03c3b4a01a18c0292b01a4804f3db39d012901b3db0318063db06501b39d3db03e6d0349),
([w0,w1,w2,w208,w3,w398,w147,w204],0x10269044d02c18051db02d6904500269044d004f59058590492b018b5904f5901b5903180594d1c06501b5903490196901920139011f05d69012903e3a),
([w0,w1,w2,w208,w3,w399,w67,w204],0x1044d022a02c1802a04502d2a0044d022a003c590492b0585901a5904f5901b590659031806501b5903490194801390192011f05d48014f03e3a),
([w0,w2,w208,w3,w400,w67,w147,w204],0x102189044d02c1802d9031802d9051df02d18904502d9002189044d02d9003c4d01a4d0294d034901a4d04f4d0193b4a0192012c4d03e3a011f05d690129),
([w308,w0,w1,w2,w208,w3,w67,w147],0x10187902d1f1d045021e047001a2dd0292b01a2dd04f71e03180618e06501b4e034901920139011f05d71e012903a18e023b2a03918e0681f071e3b1ac0293b7b0618e0),
([w0,w1,w309,w2,w208,w3,w67,w147],0x10187902d1f1d045021e047004d1d1c0292b04d681c04f4d0183b2a02b18e056804d003180618e06501b4e034901b18e01920139011f05d71e0129013b7b03e3a),
([w0,w1,w391,w306,w2,w3,w67,w204],0x1047055c04503c71e02b1d01a53807a1e041d05c380022a0182a03d2d0001b4e065c065035c01b5c0182a01971e013901538011a4b014b18c019203e3a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P 900 p.2 [])
noncomputable def b24_D7 : List StD := ([
([w8,w0,w1,w24,w314,w67,w147],0x102c18021e0470582d042904f71e0318061b801b4e01b50192013905d71e011f03a1a801a202b1a18b01a3b718b0198031b80),
([w0,w1,w2,w315,w67,w147,w257],0x1021e071ac02c1801f3ba03d3ba04504f71e03c4b0292b03ba38034e0318062c3ba065034901971e01920139011f012901ed3a),
([w8,w0,w1,w24,w207,w208,w67,w147],0x102c0204020405902d0404f05030601b01b01b0190105d0190103a01a02b01a1c01a3b01f030),
([w0,w1,w24,w2,w317,w67,w147,w204],0x1020402c0383f0202c2f03b1c02f902b03818b0502d0401f001b0306030301b0190190105d010103a),
([w0,w1,w206,w2,w3,w317,w67,w204],0x10403b5c02c2f050401f02fa0580582802f90202c0202d001b06030603030190105d010101903a),
([w0,w1,w207,w2,w3,w317,w67,w147],0x102c0202c2f02d0401f02fa02904f01f1c020401e3b050030603060301b0190105d010101903a),
([w0,w1,w2,w165,w67,w307,w204],0x101cf04701879055a01cf04503c1e901a1e90292b03bb01b4e0618061e9065031e90195a0192013903bb012903e3a),
([w0,w1,w2,w165,w67,w401,w204],0x101cf04701879055a01cf04503c1e901a1e90292b01a1e901b4e0618061e9065031e90195a01920139015a012903e3a),
([w0,w1,w2,w258,w3,w307,w204],0x101cf055a01cf0470187904503c1e901a1e901a1e90292b01b4e0618065061e903490195a0192015a0139012903e3a),
([w0,w1,w2,w260,w3,w67,w307],0x10187901cf04501cf047055a01a1e90292b01a1e903c1e90618061e906501b4e034901920139015a0195a012903e3a),
([w0,w1,w2,w260,w3,w402,w67],0x10187904501cf04701cf055a0292b01a1e901a1e903c1e9061e9061806501b4e034901390192015a0195a012903e3a),
([w0,w42,w280,w3,w67,w147,w204],0x1021e072b188018790781f0382d0781f01b71e0318078061f7804f71e0587b0292b01880780191b90192011b9011f03a1a80188),
([w0,w1,w42,w294,w67,w147,w204],0x10273b04702c18029b0382d0418803c1ca01a1ca0492b019f01b4e03180619f01b19f03490195e01920139011f019f03e3a),
([w0,w1,w42,w3,w295,w147,w204],0x10273b04702c1805e3b0382d0418803c1ca03c1ca0492b019f01b4e031801dd19f0619f03490195e01920139011f019f03e3a),
([w0,w42,w403,w3,w67,w147,w204],0x1021e072b188018790781f0382d0781f01b71e0318078061f7804f71e0587b0292b01880780191b90192011b9011f03a1a80188),
([w0,w1,w42,w3,w404,w147,w204],0x10273b04702c1805e3b0382d0418803c1ca03c1ca0492b018801b4e031801dd2c4a8061f1db03490195e01920139011f018803e3a),
([w0,w2,w405,w3,w67,w147,w204],0x1021e072b3f80187905780382d057801b71e0318078061f7804f3f8058183f80292b018b1f3807805d1b905d2011b9011f03a1a80129),
([w0,w2,w280,w3,w263,w67,w204],0x1071cc021e018790781f03d780382d01b71e0780318061f3d04f2ae0292b0582ae018b2ae0780191b9011b905d2011f03a1a80129),
([w0,w2,w280,w3,w264,w67,w147],0x101879021e072b1ea0382d05780781f031807801b71e0650581ea0292b04f1ea018b1ea0780192011b905d1b9011f03a1a80129),
([w0,w1,w2,w294,w264,w67,w147],0x102c180273b0470382d045029b01a1e80492b03c1e8029b0318061e801b4e01b503490192013905d5e011f014f03e3a),
([w0,w1,w2,w3,w264,w295,w147],0x102c180273b0470382d04505e3b03c1e80492b03c1e8018b1e8031801dd1e801b4e06503490192013905d5e011f012903e3a),
([w0,w1,w2,w3,w264,w406,w147],0x102c180273b0470382d04505e3b03c1e80492b03c1e8018b1e8031801dd1e801b4e06503490192013905d5e011f012903e3a),
([w205,w0,w1,w2,w208,w349,w67],0x10187904702380292b01a181d04f7380619b061801b4e0349013905d1f05d5e012903e3a041d021d019b03c5e4a01b19b0),
([w0,w1,w206,w2,w350,w3,w67,w204],0x10402cc04072804038c03c02b01a03c0202c02d0185c001b060601b03030190101010101903e),
([w0,w1,w2,w350,w208,w67,w147],0x102c18023804705e2a04505e1f01a2cc02b19c04f73803c1f3f0318064a901b4e01b5031a4a90192013905d5e011f014f03e3a),
([w205,w0,w1,w206,w2,w390,w67],0x10450582b01a1f583802c1d03d2d0067a01b5031be037a013905d1f011a58019203e3a041d01f383b2a03c3b4b021d01b7a0),
([w0,w1,w2,w208,w356,w67,w147],0x102c1d05e3f045023d04705e1f01a21d0292b01a7b04f71e032189062c1d06501b4e03490192013901d05d5e012903e3a),
([w0,w2,w407,w3,w67,w147,w204],0x1021e01ba3b01879051e3b03d2d052b4dd01b1e1ba03181b901ba06504f1e3b058181cc0292b018b1f3801ba0191b901920191b905d1f03a1a801929),
([w1,w2,w365,w3,w67,w147,w276],0x101e5e041e3b02c1805e3b0382d045015e0192015e015e03c1e3b01a4b0492b01a538014f01b4aa0318062c4aa06503e5e0349),
([w0,w1,w24,w2,w208,w67,w366],0x101879023804703c182a02b19c018b71e02d2a045019e0028e18061af01b4e031af01b50192013905d71e01480155e03e3a),
([w0,w1,w24,w206,w2,w385,w67],0x104702b3bd03bc1a02c18022a00450571e005c063bc01b4e033bc031801b5013901971e011a7b0192011f03e3a),
([w0,w1,w24,w206,w2,w390,w67,w204],0x10402a0403c02b01a2e0202c02d003b7a0402bd002d01b0601b030301b0190105d010190103e),
([w0,w1,w24,w309,w208,w67,w147],0x101879021e04701a1802b19c04d02d1f1d0429019e019e0318061af01b4e01b1af01b50192013905d71e011a7b011f03e3a),
([w0,w2,w280,w408,w67,w147,w204],0x1021e072b3f901879057803d2d057801b71e0618078057804f3f9058183f90292b018b1f3807805d71e05d2012b1db01f7803a1a80129),
([w0,w2,w280,w3,w67,w147,w409],0x1021e071ba018790573b03d2d052b38d01ba1e028e1801ba01b504f38d05838d0292b018b38d01ba01ba701920192b38d05d1f03a1a801929),
([w0,w2,w280,w410,w3,w67,w147],0x10187903d2d052b3fa021e072b3fa0573b0318062b4de06501b71e058183fa0292b018b1f3804f71e03490192011b9011f0191b903a1a80129),
([w0,w2,w280,w3,w67,w147,w411],0x1021e071ba018790573b03d2d052b38e01b71e031801ba06504f38e05838e0292b018b38e01ba01971e0192012b38e011f03a1a80129),
([w412,w2,w280,w3,w67,w147,w204],0x1021cc071ba018790518c03d2d052b38f01b4b028e1801ba01b504f38f05838f0292b018b38f01ba01971ba0192012b38f011f3803a1a8014f),
([w0,w306,w280,w3,w67,w147,w204],0x1021e071ba01879057803d2d057801b71e031807806501bc058181cc0292b01bc07801971e0192012b1bc0153803a1a80129),
([w0,w2,w280,w3,w67,w307,w204],0x1021e071ba01879057803d2d057801b71e061807806504f29c05829c0292b018b29c07801971e0192012b29c0153803a1a80129),
([w0,w1,w206,w207,w2,w390,w3,w67],0x10404002b01a01a2e0403b2a01e2a002c02d02d002060601b0301b03010105d0101901903e),
([w0,w1,w206,w207,w2,w390,w67],0x104502b1d02bd1a041d053b2a002c1d03d2d007a062bd01b5032bd01b2bd032bd013905d1f011a4b0193b4b019203e3a),
([w0,w1,w413,w206,w2,w390,w67,w204],0x1040383b0403c02b02bd0202c02d003b7a040002d01b0601b030301b0190105d0101901ca03e),
([w0,w1,w206,w309,w208,w3,w67],0x104504700582b01a504d0181d02d1d021d07a067a06501b4e01b1be03180139011f05d71e011a580192903e3a),
([w0,w2,w208,w3,w414,w147,w204],0x1026901b3b4df0318054a802d690650026901b18c004f59058590349018b5904f5901969019203a2db011f05d690129)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P 900 p.2 [])
noncomputable def b24_D6 : List StD := ([
([w0,w1,w24,w207,w317,w67,w147],0x102c01a02c2f020401a3b02d0401f0503060301b01b0190105d0190103a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P 900 p.2 [])
def b24_D5 : List StD := []
theorem b24_I5 : LevelN false b24_T 5 b24_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C6x0 : levelOK false b24_T b24_t 5 (b24_D5.map Prod.fst) ((b24_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b24_I6 : LevelN false b24_T 6 b24_D6 := levelStep b24_B b24_W b24_I5 (chunks 16 b24_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C7x0 : levelOK false b24_T b24_t 6 (b24_D6.map Prod.fst) ((b24_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C7x1 : levelOK false b24_T b24_t 6 (b24_D6.map Prod.fst) ((b24_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C7x2 : levelOK false b24_T b24_t 6 (b24_D6.map Prod.fst) ((b24_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b24_I7 : LevelN false b24_T 7 b24_D7 := levelStep b24_B b24_W b24_I6 (chunks 16 b24_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C7x0
  · exact b24_C7x1
  · exact b24_C7x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x0 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x1 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x2 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x3 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x4 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x5 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x6 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x7 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x8 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x9 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x10 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x11 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x12 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x13 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x14 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C8x15 : levelOK false b24_T b24_t 7 (b24_D7.map Prod.fst) ((b24_D8.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b24_I8 : LevelN false b24_T 8 b24_D8 := levelStep b24_B b24_W b24_I7 (chunks 16 b24_D8 16 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C8x0
  · exact b24_C8x1
  · exact b24_C8x2
  · exact b24_C8x3
  · exact b24_C8x4
  · exact b24_C8x5
  · exact b24_C8x6
  · exact b24_C8x7
  · exact b24_C8x8
  · exact b24_C8x9
  · exact b24_C8x10
  · exact b24_C8x11
  · exact b24_C8x12
  · exact b24_C8x13
  · exact b24_C8x14
  · exact b24_C8x15
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x0 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x1 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x2 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x3 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x4 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x5 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x6 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x7 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x8 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x9 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x10 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x11 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x12 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C9x13 : levelOK false b24_T b24_t 8 (b24_D8.map Prod.fst) ((b24_D9.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b24_I9 : LevelN false b24_T 9 b24_D9 := levelStep b24_B b24_W b24_I8 (chunks 16 b24_D9 14 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C9x0
  · exact b24_C9x1
  · exact b24_C9x2
  · exact b24_C9x3
  · exact b24_C9x4
  · exact b24_C9x5
  · exact b24_C9x6
  · exact b24_C9x7
  · exact b24_C9x8
  · exact b24_C9x9
  · exact b24_C9x10
  · exact b24_C9x11
  · exact b24_C9x12
  · exact b24_C9x13
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C10x0 : levelOK false b24_T b24_t 9 (b24_D9.map Prod.fst) ((b24_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C10x1 : levelOK false b24_T b24_t 9 (b24_D9.map Prod.fst) ((b24_D10.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b24_I10 : LevelN false b24_T 10 b24_D10 := levelStep b24_B b24_W b24_I9 (chunks 16 b24_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C10x0
  · exact b24_C10x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b24_C11x0 : levelOK false b24_T b24_t 10 (b24_D10.map Prod.fst) ((b24_D11.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b24_I11 : LevelN false b24_T 11 b24_D11 := levelStep b24_B b24_W b24_I10 (chunks 16 b24_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C11x0
  ))
theorem b24_L : LowN false b24_R b24_T 12 := lowSearch b24_B b24_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b24_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b24_T
theorem graph_proper : proper graph := (baseOK_ok b24_B).prop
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
  have b := baseOK_ok b24_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b24_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b24_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (7098018676987337192152727125260466039 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.and, [11, 6]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.not, [18]⟩]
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
  exact excludes b24_L k (lt_of_le_of_lt (hk.trans le) small) run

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
    exact excludes b20_L k (lt_of_le_of_lt hk small) run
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

end PEqualNP.Outside.V_meta_96733__k13

theorem PEqualNP.Outside.V_meta_96733__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7098018676987337192152727125260466039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7098018676987337192152727125260466039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_96733__k13.wg, 19⟩, PEqualNP.Outside.V_meta_96733__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_96733__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_96733__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
