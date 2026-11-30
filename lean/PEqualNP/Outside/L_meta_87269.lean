import PEqualNP.Defs

-- The live-state and cofactor checker is adapted from PEqualNP/Outside/L_meta_8459.lean (Apache-2.0),
-- which follows L_meta_1674, L_meta_670 and L_meta_1667 (Apache-2.0).
-- The handling of circuits with a NOT gate follows PEqualNP/Outside/L_meta_10458.lean and L_meta_8463.lean (Apache-2.0).
-- Bits 0-8 of a mask are the free inputs and bits 11 and up the inputs fixed to one; all other inputs are zero.

namespace PEqualNP.Outside.L_meta_87269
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
def graph : Sig := 0xeee8eae8ece8a880eee8eae8ece8a880eee8eae8ece8a880eee8eae8ece8a880eee8eae8ece8a880eee8eae8ece8a880eee8eae8ece8a880eee8eae8ece8a880
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && ((x 1 && (x 2 || (x 3 || (x 4 || x 5)))) || ((x 2 && (x 3 || (x 4 || x 5))) || (x 3 && x 5)))) || (x 1 && ((x 2 && (x 4 || x 5)) || (x 3 && x 4)))
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl

theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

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
def varsX (m : Nat) : List Sig := vars m
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else if m.testBit (j+11) then one else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& ((x 1 &&& (x 2 ||| (x 3 ||| (x 4 ||| x 5)))) ||| ((x 2 &&& (x 3 ||| (x 4 ||| x 5))) ||| (x 3 &&& x 5)))) ||| (x 1 &&& ((x 2 &&& (x 4 ||| x 5)) ||| (x 3 &&& x 4)))
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
  | 1 => 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
  | 2 => 0x100000000000000010000000000000000000000000000000000000000000000010000000000000001
  | 3 => 0x10000000000000000000000000000000000000000000000000000000000000001
  | 4 => 0x1000000000000000100000000000000010000000000000001
  | 5 => 0x100000000000000000000000000000001
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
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

def supportPairs (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := (mask >>> (9*(i+1))) &&& 511
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := (hints >>> (9*i)) &&& 511
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (_c : ColumnInfo) : Nat := m
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free (q ||| (q >>> 11)) 0) ((q >>> 11) &&& free)) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he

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

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else if m.testBit (j+11) then BitVec.allOnes 152 else 0
  (x 0 &&& ((x 1 &&& (x 2 ||| (x 3 ||| (x 4 ||| x 5)))) ||| ((x 2 &&& (x 3 ||| (x 4 ||| x 5))) ||| (x 3 &&& x 5)))) ||| (x 1 &&& ((x 2 &&& (x 4 ||| x 5)) ||| (x 3 &&& x 4)))
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else if m.testBit (j.val+11) then BitVec.allOnes 152 else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · by_cases ho : m.testBit (j.val+11) = true
    · have h1 : vertex m j.val = one := by simp [vertex,hh,ho]
      rw [h1,bit_one,if_neg hh,if_pos ho,BitVec.getLsbD_allOnes]
      simp [i.isLt]
    · simp [vertex,hh,ho,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else if m.testBit (j+11) then BitVec.allOnes 152 else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide),pos 8 (by decide)]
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
  (n*(n+971)) % 2305843009213693951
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

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)

def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 152) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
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

def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)

def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))

def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []

def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h

def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 152) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
theorem known_down {u es} (h : Known true es) : Known u es := fun e he => lower_down (h e he)
def lanePlace (v : Nat) (upper : Nat) := 2^153*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^153 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
theorem lanes_and {α} (f g : α → Bits) (xs) :
    combineLanes f xs &&& combineLanes g xs = combineLanes (fun x => f x &&& g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_and,ih]
theorem lanes_or {α} (f g : α → Bits) (xs) :
    combineLanes f xs ||| combineLanes g xs = combineLanes (fun x => f x ||| g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_or,ih]
theorem lanes_xor {α} (f g : α → Bits) (xs) :
    combineLanes f xs ^^^ combineLanes g xs = combineLanes (fun x => f x ^^^ g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_xor,ih]
def fullMarks (r packed : Nat) := ((packed+r) >>> 152) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (153*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^153)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 153*(i+1)-153=153*i := by omega
      have ge : ¬153*(i+1)<153 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 152 = (a==BitVec.allOnes 152) := by
  by_cases h : a=BitVec.allOnes 152
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^152-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^152 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (153*i) =
      (f xs[i]==BitVec.allOnes 152) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^153*u+x+(2^153*v+1)=2^153*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^153 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬153*(i+1)+152<153 := by omega
      have di : 153*(i+1)+152-153=153*i+152 := by omega
      simp only [ge,ite_false,di,List.getElem_cons_succ]
      apply ih i (by omega)

abbrev PackedSig := Nat × Nat
abbrev PackedCov := Nat × Nat × Nat

def packedSig {α} (s : α → Signals) (xs : List α) : PackedSig :=
  (combineLanes (fun x => (s x).1) xs,combineLanes (fun x => (s x).2) xs)
def packedCov {α} (c : α → Cov) (xs : List α) : PackedCov :=
  (combineLanes (fun x => (c x).1) xs,combineLanes (fun x => (c x).2.1) xs,
   combineLanes (fun x => (c x).2.2) xs)
def packedColumn (d : Bool) (a : PackedSig) :=
  if d then a.1 ^^^ (a.1 &&& a.2) else a.1 ^^^ a.2

theorem xor_meet (a b : Bits) : a ^^^ (a &&& b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem packed_column {α} (s : α → Signals) (xs : List α) (d : Bool) :
    packedColumn d (packedSig s xs) = combineLanes (fun x => column d (s x)) xs := by
  cases d <;> simp only [packedColumn,packedSig,column,Bool.false_eq_true,ite_false,ite_true,lanes_and,lanes_xor,xor_meet]

def packedOp (op : Nat) (a b : PackedSig) : PackedSig :=
  if op=0 then (a.1 &&& b.1,a.2 &&& b.2) else if op=1 then (a.1 ||| b.1,a.2 ||| b.2)
  else if op=2 then (a.1 ^^^ (a.1 &&& b.1),a.2 ^^^ (a.2 &&& b.2))
  else (b.1 ^^^ (b.1 &&& a.1),b.2 ^^^ (b.2 &&& a.2))
theorem packed_op {α} (a b : α → Decor) (xs : List α) (op : Nat) :
    packedOp op (packedSig (fun x => (a x).2) xs) (packedSig (fun x => (b x).2) xs) =
    packedSig (fun x => (dbin op (a x) (b x)).2) xs := by
  by_cases h0 : op=0
  · simp only [packedOp,h0,ite_true,packedSig,lanes_and,dbin,bv]
  by_cases h1 : op=1
  · simp [packedOp,h1,packedSig,lanes_or,dbin,bv]
  by_cases h2 : op=2
  · simp [packedOp,h2,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv]
  · have e (x y : Bits) : ~~~x &&& y = y &&& ~~~x := BitVec.and_comm _ _
    simp only [packedOp,h0,h1,h2,ite_false,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv,e]

def takePacked (c : PackedCov) (a b : Nat) (ka kb : Bool) :=
  let without1 := fun w => c.1 ^^^ (c.1 &&& (c.2.1 &&& w))
  let without2 := c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
  if ka then (if kb then c.1 else without1 b)
  else if kb then without1 a else without2

theorem takePacked_ok {α} (c : α → Cov) (a b : α → Bits) (xs : List α) (ka kb : Bool) :
    takePacked (packedCov c xs) (combineLanes a xs) (combineLanes b xs) ka kb =
    combineLanes (fun x => restCov (c x) (a x) (b x) ka kb) xs := by
  cases ka <;> cases kb <;>
    simp only [takePacked,packedCov,lanes_and,lanes_or,lanes_xor,xor_meet,restCov,takeOne,takeTwo,
      Bool.false_eq_true,ite_false,ite_true]

def contextWire (c : NodeContext) (i : Nat) := c.2.2.1.getD i defaultDecor
def checkAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  evalMove c op a b (dbin op a b) ka kb
def combField (c : NodeContext) (d ka kb : Bool) (op i j : Nat) :=
  let a := contextWire c i
  let b := contextWire c j
  restCov c.2.2.2.1.1 (column d a.2) (column d b.2) ka kb |||
    column d (dbin op a b).2

def onMarks {α : Type} (f : α → Bool) (mask : Nat) : List α → Bool
  | [] => true
  | x::xs => if mask=0 then true else
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 153) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (153*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
  induction xs generalizing mask i with
  | nil => simp at hi
  | cons x xs ih =>
    have ne : mask≠0 := by intro e; simp [e] at bitOn
    simp only [onMarks,ne,ite_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    cases i with
    | zero =>
      have nonzero : mask &&& 1 ≠ 0 := by
        intro he
        have at0 := congrArg (fun n : Nat => n.testBit 0) he
        simp only [Nat.testBit_and] at at0
        change mask.testBit 0=true at bitOn
        simp [bitOn] at at0
      exact ok.1.resolve_left nonzero
    | succ i =>
      apply ih (mask:=mask >>> 153) (i:=i) (by simpa using hi) _ ok.2
      simpa only [Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm] using bitOn

abbrev Batch := Nat × Nat × Nat × List PackedSig × PackedCov
def makeBatch (k n : Nat) (xs : List NodeContext) : Batch :=
  (k,n,units xs.length,(List.range n).map (fun i => packedSig (fun c => (contextWire c i).2) xs),
    packedCov (fun c => c.2.2.2.1.1) xs)
def laneWire (b : Batch) (i : Nat) := b.2.2.2.1.getD i (0,0)
theorem laneWire_at (k n) (xs) {i : Nat} (h : i<n) :
    laneWire (makeBatch k n xs) i = packedSig (fun c => (contextWire c i).2) xs := by
  simp [laneWire,makeBatch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]

theorem masked_comp (d x : Sig) : masked d (neg x) = d ^^^ masked d x := by
  apply bit_ext
  intro r
  simp only [masked,neg,bit,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_xor,r.isLt,decide_true,Bool.true_and]
  cases d.getLsbD r.val <;> cases x.getLsbD r.val <;> rfl
def constantLoss (p : Decor → Bool) (a : Decor) (keep : Bool) :=
  if keep then 0 else (p a).toNat
theorem lossBound (p : Decor → Bool) (ws : List Decor) (a : Decor) (keep : Bool) :
    ws.countP p ≤ (delOne ws a keep).countP p + constantLoss p a keep := by
  cases keep
  · simp only [delOne,Bool.false_eq_true,ite_false,constantLoss,List.countP_erase]
    split
    next h => simp [h.2]; omega
    next => omega
  · simp [delOne,constantLoss]

theorem keptCount (p : Decor → Bool) (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    ws.countP p - constantLoss p a ka - constantLoss p b kb ≤
    (delTwo ws a b ka kb).countP p := by
  have h1 := lossBound p ws a ka
  have h2 := lossBound p (delOne ws a ka) b kb
  simp only [delTwo]
  omega

noncomputable def force {β : Type} (n : Nat) (f : Nat → β) : β := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
noncomputable def forceMap {α β : Type} (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force (f a) fun x => ih fun xs => k (x::xs)) l
theorem forceMap_eq {α β : Type} (f : α → Nat) (l : List α) (k : List Nat → β) : forceMap f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force (f a) (fun x => forceMap f l fun xs => k (x::xs)) = _
    rw [force_eq,ih]
    rfl
def nmask (d : Nat) (a : Sig) : Nat := Nat.land a.toNat d
noncomputable def anyEq (m : Nat) (l : List Nat) : Bool := List.rec false (fun v _ ih => or (Nat.beq m v) ih) l
def nconst (d m : Nat) : Bool := or (Nat.beq m 0) (Nat.beq m d)
noncomputable def navail (u : Bool) (d : Nat) (pm : List Nat) (m : Nat) : Bool :=
  or (or (nconst d m) (anyEq m pm)) (and u (anyEq (Nat.xor d m) pm))
theorem nmask_eq (d a : Sig) : nmask d.toNat a = (masked d a).toNat := (BitVec.toNat_and _ _).symm
theorem beq_toNat (a b : Sig) : Nat.beq a.toNat b.toNat = (a==b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
  exact BitVec.toNat_inj
theorem nconst_eq (d a : Sig) : nconst d.toNat (nmask d.toNat a) = isMaskedConstant d a := by
  rw [nmask_eq]
  have e : Nat.beq (masked d a).toNat 0 = (masked d a == zero) := by
    have z0 : zero.toNat=0 := by simp [zero]
    rw [←beq_toNat,z0]
  rw [nconst,e,beq_toNat]
  rfl
theorem anyEq_eq (x d : Sig) (pool : List Sig) : anyEq x.toNat (pool.map (nmask d.toNat)) = (pool.map (masked d)).any (fun v => v==x) := by
  induction pool with
  | nil => rfl
  | cons a l ih =>
    change or (Nat.beq x.toNat (nmask d.toNat a)) (anyEq x.toNat (l.map (nmask d.toNat))) = _
    rw [ih,nmask_eq,beq_toNat,List.map_cons,List.any_cons,Bool.beq_comm]
theorem navail_eq (u : Bool) (d a : Sig) (pool : List Sig) :
    navail u d.toNat (pool.map (nmask d.toNat)) (nmask d.toNat a) = availableB u d pool a := by
  have x : Nat.xor d.toNat (masked d a).toNat = (masked d (neg a)).toNat := by
    rw [masked_comp]
    exact (BitVec.toNat_xor _ _).symm
  rw [navail,nconst_eq,nmask_eq,x,anyEq_eq,anyEq_eq]
  simp only [availableB,isMaskedConstant]
def unav (u : Bool) (p : BoundPool) (w : Decor) : Nat := cond (availableB u p.domain p.wires w.1) 0 1
def slowCost (u : Bool) (p : BoundPool) (ws : List Decor) (k : Nat) (a b : Decor) (op : Nat) (ka kb : Bool) : Bool :=
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let cm := ws.countP const - constantLoss const a ka - constantLoss const b kb + (isMaskedConstant p.domain z).toNat
  (((ws.map (unav u p)).sum == cond ka 0 (unav u p a) + cond kb 0 (unav u p b)) &&
    decide (k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+cm)) &&
    (availableB u p.domain p.wires z || (availableB u p.domain p.wires a.1 && availableB u p.domain p.wires b.1))
def zN (op x y : Nat) : Nat := cond (Nat.beq op 0) (Nat.land x y) (cond (Nat.beq op 1) (Nat.lor x y)
  (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y)) (Nat.xor y (Nat.land x y))))
theorem zN_eq (op : Nat) (d a b : Sig) : zN op (nmask d.toNat a) (nmask d.toNat b) = nmask d.toNat (bin op a b) := by
  have tn (x y : Sig) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
  have tx (x y : Sig) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
  have tor (x y : Sig) : Nat.lor x.toNat y.toNat = (x ||| y).toNat := (BitVec.toNat_or x y).symm
  simp only [nmask_eq]
  unfold zN
  by_cases h0 : op=0
  · subst h0
    change Nat.land _ _ = _
    rw [tn]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,ite_true,BitVec.getLsbD_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  by_cases h1 : op=1
  · subst h1
    change Nat.lor _ _ = _
    rw [tor]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,Nat.one_ne_zero,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e0 : Nat.beq op 0=false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1=false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op=2
  · subst h2
    change Nat.xor _ (Nat.land _ _) = _
    rw [tn,tx]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e2 : Nat.beq op 2=false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  rw [e0,e1,e2]
  change Nat.xor _ (Nat.land _ _) = _
  rw [tn,tx]
  congr 1
  apply bit_ext
  intro r
  simp only [masked,bin,bit,h0,h1,h2,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
  cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
def nloss (d x : Nat) (keep : Bool) : Nat := cond keep 0 (cond (nconst d x) 1 0)
theorem nloss_eq (d : Sig) (a : Decor) (keep : Bool) :
    nloss d.toNat (nmask d.toNat a.1) keep = constantLoss (fun w : Decor => isMaskedConstant d w.1) a keep := by
  rw [nloss,nconst_eq,constantLoss]
  cases keep
  · cases isMaskedConstant d a.1 <;> rfl
  · rfl
abbrev QS := Nat × Nat × Nat × Nat × Nat × List Nat × List Nat × Bool
noncomputable def quickSpec (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) : QS :=
  let d := p.domain.toNat
  let ms := ws.map (fun w : Decor => nmask d w.1)
  (d,ms.countP (nconst d),p.bound,Nat.add k p.paid,(ms.map fun m => cond (navail u d (p.wires.map (nmask d)) m) 0 1).sum,ms,p.wires.map (nmask d),u)
noncomputable def forceBool {β : Type} (b : Bool) (f : Bool → β) : β := Bool.rec (f false) (f true) b
noncomputable def forcePool {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) (f : QS → β) : β :=
  force p.domain.toNat fun d => forceMap (nmask d) p.wires fun pm => forceMap (fun w : Decor => nmask d w.1) ws fun ms =>
  force (ms.countP (nconst d)) fun c => force p.bound fun l => force (Nat.add k p.paid) fun t =>
  force (ms.map fun m => cond (navail u d pm m) 0 1).sum fun v => forceBool u fun u => f (d,c,l,t,v,ms,pm,u)
theorem forcePool_eq {β : Type} (u k ws p) (f : QS → β) : forcePool u k ws p f = f (quickSpec u k ws p) := by
  have e (b : Bool) (f : Bool → β) : forceBool b f = f b := by cases b <;> rfl
  simp only [forcePool,force_eq,forceMap_eq,e]
  rfl
noncomputable def forcePools {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (ps : List BoundPool) : (List QS → β) → β :=
  List.rec (fun f => f []) (fun p _ ih f => forcePool u k ws p fun q => ih fun qs => f (q::qs)) ps
theorem forcePools_eq {β : Type} (u k ws ps) (f : List QS → β) : forcePools u k ws ps f = f (ps.map (quickSpec u k ws)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change forcePool u k ws p (fun q => forcePools u k ws ps fun qs => f (q::qs)) = _
    rw [forcePool_eq,ih]
    rfl
def kwN (v : Nat) : Nat :=
  let n := v % 2305843009213693951
  (n*(n+971)) % 2305843009213693951
abbrev Lane := NodeContext × Nat × Nat × List QS × List Nat × Nat
noncomputable def laneOf (c : NodeContext) : Lane :=
  let ws := c.2.2.1.map (fun w : Decor => w.1.toNat)
  (c,c.2.2.1.length,cond c.2.2.2.1.2 4 2,c.2.2.2.2.1.map (quickSpec c.2.2.2.1.2 (c.1-1) c.2.2.1),ws,(ws.map kwN).sum)
noncomputable def forceLanes {β : Type} (cs : List NodeContext) : (List Lane → β) → β :=
  List.rec (fun f => f []) (fun c _ ih f => force c.2.2.1.length fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
    forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
    forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => ih fun ys => f ((c,n,l,qs,ws,t)::ys)) cs
theorem forceLanes_eq {β : Type} (cs) (f : List Lane → β) : forceLanes cs f = f (cs.map laneOf) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change force c.2.2.1.length (fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
      forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
      forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => forceLanes cs fun ys => f ((c,n,l,qs,ws,t)::ys)) = _
    rw [force_eq,force_eq,forceMap_eq,force_eq,forcePools_eq,ih]
    rfl
noncomputable def fastCost (s : QS) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (s.2.2.2.2.2.1.getD i 0) fun x => force (s.2.2.2.2.2.1.getD j 0) fun y =>
  let av := navail s.2.2.2.2.2.2.2 s.1 s.2.2.2.2.2.2.1
  let hi := Nat.add s.2.2.1 (Nat.sub (Nat.sub s.2.1 (nloss s.1 x ka)) (nloss s.1 y kb))
  let lo := s.2.2.2.1
  and (Nat.beq s.2.2.2.2.1 (Nat.add (cond ka 0 (cond (av x) 0 1)) (cond kb 0 (cond (av y) 0 1))))
  (cond (Nat.ble (Nat.succ lo) hi)
    (force (zN op x y) fun z => or (av z) (and (Nat.ble (Nat.add lo 2) hi) (and (av x) (av y))))
    (cond (Nat.ble lo hi) (nconst s.1 (zN op x y)) false))
theorem spec_get {d : Nat} (ws : List Decor) (i : Nat) (hd : nmask d zero=0) :
    (ws.map (fun w : Decor => nmask d w.1)).getD i 0 = nmask d (ws.getD i defaultDecor).1 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none => exact hd.symm
  | some v => rfl
theorem fast_slow {u k p ws i j op ka kb} (h : fastCost (quickSpec u k ws p) i j op ka kb=true) :
    slowCost u p ws k (ws.getD i defaultDecor) (ws.getD j defaultDecor) op ka kb=true := by
  have z0 : nmask p.domain.toNat zero=0 := by
    have : zero.toNat=0 := by simp [zero]
    simp [nmask,this]
  have su : (((ws.map (fun w : Decor => nmask p.domain.toNat w.1)).map fun m => cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) m) 0 1).sum) =
      (ws.map (unav u p)).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro w _
    change cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) (nmask p.domain.toNat w.1)) 0 1 = _
    rw [navail_eq]
    rfl
  simp only [fastCost,quickSpec,force_eq,spec_get _ _ z0,su,List.countP_map,Function.comp_def,nconst_eq] at h
  generalize ws.getD i defaultDecor=a at h ⊢
  generalize ws.getD j defaultDecor=b at h ⊢
  replace h : and (Nat.beq (ws.map (unav u p)).sum (Nat.add (cond ka 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) 0 1)) (cond kb 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)) 0 1))))
   (cond (Nat.ble (Nat.succ (Nat.add k p.paid)) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb))))
    (or ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) (and (Nat.ble (Nat.add (Nat.add k p.paid) 2) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (and ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)))))
    (cond (Nat.ble (Nat.add k p.paid) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (nconst p.domain.toNat (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) false)) = true := h
  rw [zN_eq,nconst_eq,navail_eq,navail_eq,navail_eq,nloss_eq,nloss_eq] at h
  have ca : isMaskedConstant p.domain (bin op a.1 b.1)=true → availableB u p.domain p.wires (bin op a.1 b.1)=true := by
    intro zc
    simp only [availableB,isMaskedConstant,Bool.or_eq_true] at zc ⊢
    exact Or.inl (Or.inl zc)
  simp only [Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨hu,h⟩ := h
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hu,?_⟩,?_⟩
  all_goals
    generalize ws.countP (fun w => isMaskedConstant p.domain w.1) - constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) a ka -
      constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) b kb = c at h ⊢
    generalize isMaskedConstant p.domain (bin op a.1 b.1)=r at h ca ⊢
    generalize availableB u p.domain p.wires (bin op a.1 b.1)=q at h ca ⊢
    cases h1 : Nat.ble (k+p.paid+1) (p.bound+c)
    · rw [h1] at h
      cases h2 : Nat.ble (k+p.paid) (p.bound+c)
      · simp [h2] at h
      · have := Nat.ble_eq.mp h2
        simp only [h2,cond_true,cond_false] at h
        subst h
        rw [ca rfl]
        simp <;> omega
    · rw [h1] at h
      have l1 := Nat.ble_eq.mp h1
      simp only [cond_true,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
      rcases h with rfl | ⟨l2,ha,hb⟩
      · simp <;> omega
      · first
        | (have : (!q).toNat ≤ 1 := Bool.toNat_le _
           omega)
        | simp [ha,hb]

theorem anyEq_iff (m : Nat) (l : List Nat) : anyEq m l=true ↔ m ∈ l := by
  induction l with
  | nil => simp [anyEq]
  | cons a l ih =>
    change or (Nat.beq m a) (anyEq m l)=true ↔ _
    rw [Bool.or_eq_true,ih,Nat.beq_eq,List.mem_cons]
noncomputable def linkAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (l.2.2.2.2.1.getD i 0) fun x => force (l.2.2.2.2.1.getD j 0) fun y => force (zN op x y) fun z =>
  Option.rec false (fun ys => forceMap (fun v => v) ys fun ys =>
    and (anyEq z ys) (and (l.2.2.2.2.1.all fun v => or (and (not ka) (Nat.beq v x)) (or (and (not kb) (Nat.beq v y)) (anyEq v ys)))
      (ys.all fun v => or (Nat.beq v z) (and (and (or ka (not (Nat.beq v x))) (or kb (not (Nat.beq v y)))) (anyEq v l.2.2.2.2.1)))))
    (fl (Nat.add (kwN z) (Nat.sub (Nat.sub l.2.2.2.2.2 (cond ka 0 (kwN x))) (cond kb 0 (kwN y)))))
theorem keySet_sum (xs : List Sig) : keySet xs = (xs.map keyWord).sum := by
  have go (a : Nat) : xs.foldl (fun v x => v+keyWord x) a = a+(xs.map keyWord).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go 0).trans (Nat.zero_add _)
theorem delTwo_sum (f : Decor → Nat) {ws : List Decor} {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map f).sum = (ws.map f).sum - (cond ka 0 (f a)) - (cond kb 0 (f b)) := by
  have er {l : List Decor} {x : Decor} (hx : x ∈ l) : (l.map f).sum = f x + ((l.erase x).map f).sum := by
    have := ((List.perm_cons_erase hx).map f).sum_eq
    rwa [List.map_cons,List.sum_cons] at this
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have e1 := er ha
  have e2 := er hb
  have e3 := er hm
  cases ka <;> cases kb <;> simp only [delTwo,delOne,Bool.false_eq_true,ite_true,ite_false,cond_true,cond_false] <;> omega
theorem fastCost_good {u p k ws a b op ka kb} (ha : a∈ws) (hb : b∈ws) (ne : a≠b) (al : allowedB u op=true)
    (h : slowCost u p ws k a b op ka kb=true) :
    scalarPoolCut u p k ((delTwo ws a b ka kb).map Prod.fst) (movedChoice op a b)=true := by
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let rest := delTwo ws a b ka kb
  have ck := keptCount const ws a b ka kb
  change ws.countP const - constantLoss const a ka - constantLoss const b kb ≤ rest.countP const at ck
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hu,hc⟩,hz⟩ := h
  have sum := delTwo_sum (unav u p) ha hb ne ka kb
  rw [hu] at sum
  have zs : ((delTwo ws a b ka kb).map (unav u p)).sum=0 := by omega
  have hs : (rest.map Prod.fst).all (availableB u p.domain p.wires)=true := by
    apply List.all_eq_true.mpr
    intro _ hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have v := List.sum_eq_zero_iff.mp zs _ (List.mem_map_of_mem hw)
    cases e : availableB u p.domain p.wires w.1
    · simp [unav,e] at v
    · rfl
  have opOK : (!(!availableB u p.domain p.wires z) || choiceOK u p.domain p.wires (movedChoice op a b))=true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hz
    rcases hz with hz | ⟨x,y⟩
    · simp [z,hz]
    · simp [choiceOK,movedChoice,x,y,al]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+(ws.countP const - constantLoss const a ka -
        constantLoss const b kb+(isMaskedConstant p.domain z).toNat) at hc
  dsimp only [rest] at hs
  have ez : choiceVal (movedChoice op a b)=z := rfl
  simp only [scalarPoolCut,ez,hs,opOK,Bool.and_true,decide_eq_true_eq,List.countP_cons,
      List.countP_map,Function.comp_def]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat <
      p.bound+(rest.countP const + if isMaskedConstant p.domain z then 1 else 0)
  cases hc' : isMaskedConstant p.domain z <;> simp [hc'] at hc ⊢ <;> omega

theorem zN_full (op : Nat) (a b : Sig) : zN op a.toNat b.toNat = (bin op a b).toNat := by
  have e (v : Sig) : nmask one.toNat v = v.toNat := by
    rw [nmask_eq]
    congr 1
    exact BitVec.and_allOnes
  have := zN_eq op one a b
  rwa [e,e,e] at this
theorem getW (ws : List Decor) (i : Nat) :
    (ws.map (fun w : Decor => w.1.toNat)).getD i 0 = (ws.getD i defaultDecor).1.toNat := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none =>
    have z0 : zero.toNat=0 := by simp [zero]
    exact z0.symm
  | some v => rfl
theorem wire_ne {c : NodeContext} {i j} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) : (contextWire c i).1 ≠ (contextWire c j).1 := by
  have gi : contextWire c i = c.2.2.1[i] := by simp [contextWire,List.getD_eq_getElem?_getD,hi]
  have gj : contextWire c j = c.2.2.1[j] := by simp [contextWire,List.getD_eq_getElem?_getD,hj]
  rw [gi,gj]
  intro e
  apply hij
  apply (List.Nodup.getElem_inj_iff nd (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
  simpa using e
theorem link_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))).any (sameWords
      (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))=true := by
  have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
    simp [contextWire,List.getD_eq_getElem?_getD,ht]
  have hne := wire_ne nd hi hj hij
  have ha := mem i hi
  have hb := mem j hj
  have hab : contextWire c i ≠ contextWire c j := fun e => hne (congrArg Prod.fst e)
  have kv (v : Sig) := kept_value nd ha hb ka kb v
  have sum := delTwo_sum (fun w : Decor => keyWord w.1) ha hb hab ka kb
  have wi : contextWire c i = c.2.2.1.getD i defaultDecor := rfl
  have wj : contextWire c j = c.2.2.1.getD j defaultDecor := rfl
  simp only [linkAt,laneOf,force_eq,getW,←wi,←wj,zN_full] at h
  generalize contextWire c i=a at *
  generalize contextWire c j=b at *
  change Option.rec false _ (fl (keyWord (bin op a.1 b.1)+(((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum -
    (cond ka 0 (keyWord a.1)) - (cond kb 0 (keyWord b.1)))))=true at h
  have tot : ((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum = (c.2.2.1.map (fun w : Decor => keyWord w.1)).sum := by
    rw [List.map_map]
    rfl
  rw [tot,←sum] at h
  have tag : keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst) =
      keyWord (bin op a.1 b.1)+((delTwo c.2.2.1 a b ka kb).map (fun w : Decor => keyWord w.1)).sum := by
    rw [keySet_sum,List.map_cons,List.sum_cons,List.map_map]
    rfl
  rw [←tag] at h
  generalize keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)=t at h ⊢
  cases hf : fl t with
  | none => simp [hf] at h
  | some ys =>
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf
    rw [hf] at h
    simp only [forceMap_eq,List.map_id',Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,anyEq_iff,Nat.beq_eq,Bool.not_eq_true'] at h
    obtain ⟨h1,h2,h3⟩ := h
    have back {v : Sig} (hv : v.toNat ∈ xs.map BitVec.toNat) : v ∈ xs := by
      obtain ⟨w,hw,e⟩ := List.mem_map.mp hv
      exact BitVec.toNat_inj.mp e ▸ hw
    apply List.any_eq_true.mpr
    refine ⟨xs,hx,?_⟩
    simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact back h1
      · obtain ⟨hw,va,vb⟩ := (kv v).mp hv
        obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw
        rcases h2 _ (List.mem_map_of_mem hm) with ⟨x,y⟩ | ⟨x,y⟩ | x
        · rcases va with va | va
          · exact absurd (BitVec.toNat_inj.mp y) va
          · simp [va] at x
        · rcases vb with vb | vb
          · exact absurd (BitVec.toNat_inj.mp y) vb
          · simp [vb] at x
        · exact back x
    · intro v hv
      rcases h3 _ (List.mem_map_of_mem hv) with x | ⟨⟨x,y⟩,m⟩
      · exact List.mem_cons.mpr (Or.inl (BitVec.toNat_inj.mp x))
      · refine List.mem_cons_of_mem _ ((kv v).mpr ⟨?_,?_,?_⟩)
        · obtain ⟨w,hw,e⟩ := List.mem_map.mp m
          exact BitVec.toNat_inj.mp e ▸ List.mem_map_of_mem hw
        · rcases x with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
        · rcases y with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
noncomputable def fallbackAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  or (and (and (Nat.ble (Nat.succ i) l.2.1) (and (Nat.ble (Nat.succ j) l.2.1) (and (Nat.ble (Nat.succ op) l.2.2.1) (not (Nat.beq i j)))))
    (or (l.2.2.2.1.any fun s => fastCost s i j op ka kb) (linkAt fl l i j op ka kb))) (checkAt l.1 i j op ka kb)
theorem fallback_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (h : fallbackAt fl (laneOf c) i j op ka kb=true) :
    checkAt c i j op ka kb=true := by
  simp only [fallbackAt,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨hi,hj,ho,hn⟩,h | h⟩ | h
  · have hi := Nat.ble_eq.mp hi
    have hj := Nat.ble_eq.mp hj
    have ho := Nat.ble_eq.mp ho
    change Nat.succ i ≤ c.2.2.1.length at hi
    change Nat.succ j ≤ c.2.2.1.length at hj
    change Nat.succ op ≤ cond c.2.2.2.1.2 4 2 at ho
    have al : allowedB c.2.2.2.1.2 op=true := by
      cases hu : c.2.2.2.1.2 <;> simp [hu] at ho <;> simp [allowedB] <;> omega
    have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
      simp [contextWire,List.getD_eq_getElem?_getD,ht]
    obtain ⟨_,hm,ok⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hne := wire_ne nd hi hj (fun e => by simp [e] at hn)
    have closed := fastCost_good (mem i hi) (mem j hj) (fun e => hne (congrArg Prod.fst e)) al (fast_slow ok)
    have cut : c.2.2.2.2.1.any (fun p => scalarPoolCut c.2.2.2.1.2 p (c.1-1)
        ((delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)
        (movedChoice op (contextWire c i) (contextWire c j)))=true :=
      List.any_eq_true.mpr ⟨p,hp,closed⟩
    simp only [checkAt,evalMove,closeChild,cut,Bool.or_true]
    repeat' split
    all_goals rfl
  · have cut := link_sound nd hfl (Nat.ble_eq.mp hi) (Nat.ble_eq.mp hj) (fun e => by simp [e] at hn) h
    simp only [checkAt,evalMove,closeChild,cut,Bool.true_or]
    repeat' split
    all_goals rfl
  · exact h
def swapIdx (v t : Nat) : Nat := cond (Nat.beq t (v &&& 15)) (v >>> 4) (cond (Nat.beq t (v >>> 4)) (v &&& 15) t)
def validSwap (v : Nat) : Bool := and (Nat.ble ((v &&& 15)+1) (v >>> 4)) (Nat.ble ((v >>> 4)+1) 9)
set_option maxRecDepth 8192 in
theorem swap_table : ∀ v : Fin 144, validSwap v.val=true → ∀ t : Fin 9, swapIdx v.val t.val<9 ∧
    wordMove (swapRows v.val) (inputs.getD t.val zero) = inputs.getD (swapIdx v.val t.val) zero := by decide +kernel
theorem swap_input {v t : Nat} (hv : validSwap v=true) (ht : t<9) : swapIdx v t<9 ∧
    wordMove (swapRows v) (inputs.getD t zero) = inputs.getD (swapIdx v t) zero := by
  have lt : v<144 := by
    simp only [validSwap,Bool.and_eq_true,Nat.ble_eq,Nat.shiftRight_eq_div_pow] at hv
    omega
  exact swap_table ⟨v,lt⟩ hv ⟨t,ht⟩
def idxOf (perm : List Nat) (t : Nat) : Nat := perm.foldl (fun t v => swapIdx v t) t
theorem idx_move {perm : List Nat} (ok : perm.all validSwap=true) {t : Nat} (ht : t<9) :
    movedWord (perm.map swapRows).reverse (inputs.getD t zero) = inputs.getD (idxOf perm t) zero := by
  rw [movedWord,List.foldr_reverse,List.foldl_map]
  induction perm generalizing t with
  | nil => rfl
  | cons v perm ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨lt,e⟩ := swap_input ok.1 ht
    rw [List.foldl_cons,e,ih ok.2 lt]
    rfl
noncomputable def decodeN : Nat → Nat → List Nat → List Nat
  | 0,_,ws => ws
  | n+1,bits,ws => force (zN ((bits >>> 8) &&& 3) (ws.getD (bits &&& 15) 0) (ws.getD ((bits >>> 4) &&& 15) 0))
      fun z => decodeN n (bits >>> 10) (ws++[z])
theorem decodeN_eq (F : Sig → Nat) (F0 : F zero=0) (Fb : ∀ op a b, F (bin op a b)=zN op (F a) (F b))
    (n bits : Nat) (ds : List Decor) :
    (decodeBank n bits ds).map (fun w => F w.1) = decodeN n bits (ds.map fun w => F w.1) := by
  have gd (ds : List Decor) (i : Nat) : (ds.map fun w => F w.1).getD i 0 = F (ds.getD i defaultDecor).1 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ds[i]? with
    | none => exact F0.symm
    | some v => rfl
  induction n generalizing bits ds with
  | zero => rfl
  | succ n ih =>
    rw [decodeN,force_eq,decodeBank,ih,gd,gd,←Fb,List.map_append]
    rfl
theorem selectLive_map {α β : Type} (f : α → β) (bits : Nat) (ws : List α) :
    (selectLive bits ws).map f = selectLive bits (ws.map f) := by
  induction ws generalizing bits with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,selectLive,selectLive]
    split
    · rw [List.map_cons,ih]
    · exact ih _
noncomputable def fastState (g : Forest) (k i : Nat) (perm : List Nat) : List Nat :=
  let raw := (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*depth
  force (forestRecord (g.levels k) (selected g.mask).length i) fun rec =>
  selectLive (rec >>> len) (decodeN depth (rec &&& ((1 <<< len)-1)) raw)
theorem fastState_eq (g : Forest) (k i : Nat) {perm : List Nat} (ok : perm.all validSwap=true) :
    fastState g k i perm = ((stateSet g k i).map (movedWord (perm.map swapRows).reverse)).map BitVec.toNat := by
  let ms := (perm.map swapRows).reverse
  let F (a : Sig) : Nat := (movedWord ms a).toNat
  have F0 : F zero=0 := by
    change (movedWord ms zero).toNat=0
    rw [moved_eq_rename,(rename_constants _).1]
    simp [zero]
  have Fb (op a b) : F (bin op a b)=zN op (F a) (F b) := by
    change (movedWord ms (bin op a b)).toNat = zN op (movedWord ms a).toNat (movedWord ms b).toNat
    rw [zN_full,moved_eq_rename,rename_bin,moved_eq_rename,moved_eq_rename]
  have raw : (wiresOf g).map (fun w => F w.1) = (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat := by
    simp only [wiresOf,rawDecor,List.map_map]
    apply List.map_congr_left
    rintro ⟨j,a⟩ hm
    obtain ⟨hj,rfl⟩ := selected_entry hm
    exact congrArg BitVec.toNat (idx_move ok hj)
  have len : (wiresOf g).length = (selected g.mask).length := by simp [wiresOf,rawDecor]
  unfold fastState stateSet readNode
  rcases g.levels k with ⟨a,depth,b,c,d,e,f,data⟩
  simp only [force_eq,storedDepth,len]
  rw [List.map_map,List.map_map,selectLive_map,←raw,←decodeN_eq F F0 Fb]
  rfl
noncomputable def linkedFast (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Nat) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).bind fun perm => cond (perm.all validSwap) (some (fastState g k pair.1 perm)) none
noncomputable def flOf (g : Forest) (k : Nat) : Nat → Option (List Nat) := fun tag => (g.index k tag).bind (linkedFast g (k-1))
noncomputable def batchMove (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) (ka kb : Bool) :=
  let (k,n,r,_,cov) := b
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  if len>k then true else
    let a := laneWire b i
    let b' := laneWire b j
    let z := packedOp op a b'
    let mask := fullMarks r (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b') ka kb ||| packedColumn (!u) z)
    onMarks (fun c => fallbackAt fl c i j op ka kb) mask xs

theorem batchMove_at {fl u} (k n) (xs : List NodeContext) {i j op : Nat} {ka kb}
    (hi : i<n) (hj : j<n) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (pass : batchMove fl u (makeBatch k n xs) (xs.map laneOf) i j op ka kb=true) :
    checkAt xs[q] i j op ka kb=true := by
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  have eval : checkAt xs[q] i j op ka kb =
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 152 then true
      else if !properB (dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1 ||
        xs[q].2.2.1.any (fun v => v.1==(dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1)
      then true else closeChild u xs[q].2.2.2.2.1 xs[q].2.2.2.2.2 (k-1)
        ((delTwo xs[q].2.2.1 (contextWire xs[q] i) (contextWire xs[q] j) ka kb).map Prod.fst)
        (movedChoice op (contextWire xs[q] i) (contextWire xs[q] j)) := by
    simp only [checkAt,evalMove,budget,arity,mode,len,combField] <;> rfl
  by_cases small : len>k
  · simp [eval,small]
  · let r := units xs.length
    let a := laneWire (makeBatch k n xs) i
    let b := laneWire (makeBatch k n xs) j
    let cov := packedCov (fun c : NodeContext => c.2.2.2.1.1) xs
    change (if len>k then true else onMarks _ (fullMarks r
       (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b) ka kb |||
        packedColumn (!u) (packedOp op a b))) (xs.map laneOf)) = true at pass
    rw [if_neg small] at pass
    have ca : a = _ := laneWire_at k n xs hi
    have cb : b = _ := laneWire_at k n xs hj
    dsimp only [r,cov] at pass
    rw [ca,cb,packed_op,packed_column,packed_column,packed_column,takePacked_ok,lanes_or] at pass
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 152
    · apply fallback_sound nd hfl
      have m := marked_ok _ _ _ q (by simpa using hq) (by
        rw [mark_at _ _ _ hq]
        exact beq_iff_eq.mpr hit) pass
      simpa only [List.getElem_map] using m
    · rw [eval,if_neg small,if_pos (bne_iff_ne.mpr hit)]

noncomputable def batchPair (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) :=
  let f := batchMove fl u b xs i j op
  f false false && f true false && f false true && f true true
noncomputable def batchRow (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i : Nat) (js : List Nat) :=
    js.all (fun j => (opsOf u).all (batchPair fl u b xs i j))
noncomputable def batchRows (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) : List Nat → Bool
  | [] => true
  | i::js => batchRow fl u b xs i js && batchRows fl u b xs js

theorem batchRows_at {fl u} (k n) (xs : List NodeContext) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (js : List Nat)
    (bounds : ∀ j ∈ js, j<n) (allRows : batchRows fl u (makeBatch k n xs) (xs.map laneOf) js=true) :
    testAll xs[q] (js.map (contextWire xs[q])) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [batchRows,Bool.and_eq_true,batchRow,List.all_eq_true] at allRows
    simp only [List.map_cons,testAll,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_map]
    have hi := bounds i List.mem_cons_self
    refine ⟨?_,ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) allRows.2⟩
    rintro _ ⟨j,hj,rfl⟩ op hop
    have hj' := bounds j (List.mem_cons_of_mem _ hj)
    rw [mode] at hop
    have pass := allRows.1 j hj op hop
    have check := @batchMove_at fl u k n xs i j op
    simp only [batchPair,Bool.and_eq_true] at pass
    simp only [testPair,Bool.and_eq_true]
    exact ⟨⟨⟨check hi hj' hq budget arity mode nd hfl pass.1.1.1,check hi hj' hq budget arity mode nd hfl pass.1.1.2⟩,
      check hi hj' hq budget arity mode nd hfl pass.1.2⟩,check hi hj' hq budget arity mode nd hfl pass.2⟩

noncomputable def runBatch (fl : Nat → Option (List Nat)) (u : Bool) (k n : Nat) (xs : List NodeContext) :=
    batchRows fl u (makeBatch k n xs) (xs.map laneOf) (List.range n)
theorem runBatch_at {fl u k n} {xs : List NodeContext} {q} (hq : q<xs.length)
    (hb : xs[q].1=k) (ha : xs[q].2.1=n) (hm : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (hn : xs[q].2.2.1.length=n)
    (pass : runBatch fl u k n xs=true) : testAll xs[q] xs[q].2.2.1=true := by
  have all := batchRows_at k n xs hq hb ha hm nd hfl (List.range n) (fun _ => List.mem_range.mp) pass
  have eq : (List.range n).map (contextWire xs[q]) = xs[q].2.2.1 := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp [contextWire,List.getD_eq_getElem?_getD,h2]
  rwa [eq] at all

def contextOf (g : Forest) (k i : Nat) : NodeContext :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  (k,ws.length,ws,preCov g.mode ws,rules,ls)

theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag, ys=xs.map BitVec.toNat := by
  change ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, _
  unfold flOf at h
  cases hp : g.index k tag with
  | none => simp [hp] at h
  | some pair =>
    simp only [hp,Option.bind_some,linkedFast] at h
    simp only [Option.bind_some,linkedSet]
    split at h
    · contradiction
    next v =>
      cases ha : g.autos[pair.2]? with
      | none => simp [ha] at h
      | some perm =>
        simp only [ha,Option.bind_some] at h
        cases hv : perm.all validSwap with
        | false => simp [hv] at h
        | true =>
          simp only [hv,cond_true,Option.some.injEq] at h
          refine ⟨(stateSet g (k-1) pair.1).map (movedWord (perm.map swapRows).reverse),?_,?_⟩
          · simp [v]
          · exact h.symm.trans (fastState_eq g _ _ hv)

def prelim (T : Sig) (c : NodeContext) :=
  let ws := c.2.2.1.map Prod.fst
  decide ws.Nodup && !(ws.contains T)
theorem from_context (g : Forest) (k i : Nat) :
    nodeVerified g k i = (prelim (targetOf g) (contextOf g k i) &&
      (if k=0 then true else testAll (contextOf g k i) (contextOf g k i).2.2.1)) := rfl

theorem makeBlock {g k start n} (h : ∀ (i : Nat), start ≤ i → i < start + n → nodeVerified g k i = true) :
    block g k start n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [block,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i le lt => h i le (by omega))⟩

def contexts (g : Forest) (k start n : Nat) :=
  ((List.range n).map (start+·)).map (contextOf g k)
def header (g : Forest) (k start n ar : Nat) :=
  (contexts g k start n).all (fun c => c.2.1==ar && prelim (targetOf g) c)
noncomputable def rowCut (g : Forest) (k start n ar lo len : Nat) :=
  let xs := contexts g k start n
  let b := makeBatch k ar xs
  forceLanes xs fun ys => (List.range len).all (fun d =>
    let i := lo+d
    batchRow (flOf g k) g.mode b ys i (List.range' (i+1) (ar-(i+1))))
theorem rowCut_at {g k start n ar lo len} (h : rowCut g k start n ar lo len=true)
    (i : Nat) (l : lo ≤ i) (r : i < lo+len) :
    batchRow (flOf g k) g.mode (makeBatch k ar (contexts g k start n)) ((contexts g k start n).map laneOf)
      i (List.range' (i+1) (ar-(i+1)))=true := by
  simp only [rowCut,forceLanes_eq] at h
  have ha := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using ha

theorem rowCut_merge {g k start n ar lo a b}
    (h : rowCut g k start n ar lo a=true) (t : rowCut g k start n ar (lo+a) b=true) :
    rowCut g k start n ar lo (a+b)=true := by
  simp only [rowCut,forceLanes_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have jlt := List.mem_range.mp hj
  by_cases first : j<a
  · exact rowCut_at h (lo+j) (by omega) (by omega)
  · exact rowCut_at t (lo+j) (by omega) (by omega)

theorem cutsRun {g k start n ar} (h : rowCut g k start n ar 0 ar=true) :
    runBatch (flOf g k) g.mode k ar (contexts g k start n)=true := by
  let xs := contexts g k start n
  have go (lo num : Nat) (eq : lo+num=ar) :
      batchRows (flOf g k) g.mode (makeBatch k ar xs) (xs.map laneOf) (List.range' lo num)=true := by
    induction num generalizing lo with
    | zero => rfl
    | succ num ih =>
      simp only [List.range'_succ,batchRows,Bool.and_eq_true]
      refine ⟨?_,ih (lo+1) (by omega)⟩
      have ok := rowCut_at h lo (by omega) (by omega)
      simpa only [show ar-(lo+1)=num by omega] using ok
  unfold runBatch
  rw [List.range_eq_range']
  exact go 0 ar (by omega)

theorem cutsBlock {g k start n ar} (hd : header g k start n ar=true)
    (h : rowCut g k start n ar 0 ar=true) : block g k start n=true := by
  apply makeBlock
  intro i lo hi
  let xs := contexts g k start n
  have hm : contextOf g k i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i,List.mem_map.mpr ⟨i-start,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  obtain ⟨q,hq,e⟩ := List.getElem_of_mem hm
  have one := List.all_eq_true.mp hd _ hm
  simp only [Bool.and_eq_true,beq_iff_eq] at one
  have hb : xs[q].1=k := by rw [e]; rfl
  have ha : xs[q].2.1=ar := e ▸ one.1
  have nd : (xs[q].2.2.1.map Prod.fst).Nodup := by
    have p := one.2
    simp only [prelim,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [e]
    exact p.1
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat := by
    rw [e]
    exact fun tag ys h => flOf_ok g k i tag ys h
  have hm : xs[q].2.2.2.1.2=g.mode := by rw [e]; rfl
  have hn : xs[q].2.2.1.length=ar := by rw [e]; exact one.1
  rw [from_context,Bool.and_eq_true]
  refine ⟨one.2,?_⟩
  split
  · rfl
  · exact e ▸ runBatch_at hq hb ha hm nd hfl hn (cutsRun h)

def boxes (g : Forest) (k start n ar lo num : Nat) : Nat → Prop
  | 0 => rowCut g k start n ar lo num=true
  | d+1 => boxes g k start n ar lo (num/2) d ∧ boxes g k start n ar (lo+num/2) (num-num/2) d
theorem boxesCut {g k start n ar lo num d} (h : boxes g k start n ar lo num d) :
    rowCut g k start n ar lo num=true := by
  induction d generalizing lo num with
  | zero => exact h
  | succ d ih =>
    have v := rowCut_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self num 2)] using v

def cells (g : Forest) (k start n ar rows : Nat) : Nat → Prop
  | 0 => header g k start n ar=true ∧ boxes g k start n ar 0 ar rows
  | d+1 => cells g k start (n/2) ar rows d ∧ cells g k (start+n/2) (n-n/2) ar rows d
theorem cellsBlock {g k start n ar rows d} (h : cells g k start n ar rows d) :
    block g k start n=true := by
  induction d generalizing start n with
  | zero => exact cutsBlock h.1 (boxesCut h.2)
  | succ d ih =>
    have v := block_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using v

def listPieces {α} (f : α → Bool) (xs : List α) : Nat → Prop
  | 0 => xs.all f=true
  | d+1 => listPieces f (xs.take (xs.length/2)) d ∧ listPieces f (xs.drop (xs.length/2)) d
theorem pieces_all {α f xs d} (h : @listPieces α f xs d) : xs.all f=true := by
  induction d generalizing xs with
  | zero => exact h
  | succ d ih =>
    have ap : ((xs.take (xs.length/2)) ++ (xs.drop (xs.length/2))).all f=true := by
      simp only [List.all_append,ih h.1,ih h.2,Bool.and_self]
    simpa only [List.take_append_drop] using ap
theorem slice_self {u} {raw : List Sig} {T : Sig} {L : Nat} (pT : proper T) (h : Lower u raw T L) :
    Slice u raw T one L := by
  refine ⟨id,raw,fun r => bit_one r,fun a ha => ?_,observe_proper pT,h⟩
  exact Or.inl (List.mem_map_of_mem ha)

theorem plainA {u} {m q cap : Nat} {prior : Nat → Nat} (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (e : (graphGoal q == graphGoal m && (varsX q == vars m) && (prior q == cap+1) && properB (graphGoal m) &&
      decide (vars m).Nodup && poolCut u one (cap+1) cap 0 (vars m) (vars m)) = true) :
    Impossible u (graphGoal m) cap (vars m).toFinset := by
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩ := e
  have h := low q
  rw [e1,e2,e3] at h
  exact poolCut_sound (slice_self (proper_of _ e4) h) [] rfl e5 e6

theorem cut_root {u} {m cap : Nat} {prior : Nat → Nat} {ws : List Sig}
    (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q)) (ci : ColumnInfo)
    (ok : colCheck m ci prior = true)
    (cut : (decide ws.Nodup && poolCut u (subcube ci.1 ci.2.1) ci.2.2.2.2 cap 0 (varsX (rawMask m ci)) ws)=true) :
    Impossible u (graphGoal m) cap ws.toFinset := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cut
  exact poolCut_sound (col_sound ci prior low ok) [] rfl cut.1 cut.2

theorem index_root {u} {g : Forest} {m cap i : Nat} {prior : Nat → Nat} {ws : List Sig}
    (hm : g.mask=m) (hu : g.mode=u) (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g cap)
    (idx : indexedRoot g cap i ws = true) : Impossible u (graphGoal m) cap ws.toFinset := by
  subst hm
  subst hu
  exact root_index low geom blocks (Nat.le_refl _) idx

def essOK (m hints : Nat) : Bool :=
  let xs := graphPairs m hints
  properB (graphGoal m) && checkEssential (graphGoal m) (vars m) xs && (xs.map Prod.fst == vars m)
theorem plain_low {u} {m hints cap : Nat} (ok : essOK m hints = true)
    (a : Impossible u (graphGoal m) cap (vars m).toFinset) : Lower u (vars m) (graphGoal m) (cap+1) := by
  simp only [essOK,Bool.and_eq_true,beq_iff_eq] at ok
  apply lower_impossible (proper_of _ ok.1.1) (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 _ a
  intro v hv
  apply essential_ok ok.1.2 v
  rw [ok.2]
  exact List.mem_toFinset.mpr hv

def sixInputs : List Sig := vars 63
def sampleSix (r : Row) (i : Fin 6) : Bool := bit r (sixInputs.getD i.val zero)
def sixEdge (x : Fin 6 → Bool) := (x 0 && ((x 1 && (x 2 || (x 3 || (x 4 || x 5)))) || ((x 2 && (x 3 || (x 4 || x 5))) || (x 3 && x 5)))) || (x 1 && ((x 2 && (x 4 || x 5)) || (x 3 && x 4)))

theorem sixTable : ∀ r : Row, bit r graph = sixEdge (sampleSix r) := by decide +kernel
theorem sixList : List.ofFn (fun i : Fin 6 => sixInputs.getD i.val zero) = sixInputs := rfl
theorem sixSampled (r : Row) : List.ofFn (sampleSix r) = sixInputs.map (bit r) := by
  rw [← sixList, List.map_ofFn]
  rfl

theorem sixEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sixInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSix r))).getD i false := by
  rw [← b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sixSampled]
  rfl
def neighborRow (i : Fin 6) : Nat := [6, 5, 3, 3, 3, 3].getD i.val 0
def absentRowRow (i : Fin 6) : Row := Fin.ofNat 512 (neighborRow i)
def presentRowRow (i : Fin 6) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| neighborRow i)

set_option maxHeartbeats 1000000 in
theorem requiredInputs :
    (∀ i : Fin 6, bit (absentRowRow i) graph ≠ bit (presentRowRow i) graph) ∧
    (∀ i j : Fin 6, i ≠ j →
      bit (absentRowRow i) (sixInputs.getD j.val zero) =
      bit (presentRowRow i) (sixInputs.getD j.val zero)) := by decide +kernel

theorem binaryLower (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : PEqualNP.MetaComplexity.circuitFun 6 C = sixEdge)
    (no : ∀ k, k ≤ 11 → ¬Live true graph k sixInputs.toFinset) :
    12 ≤ C.gates.countP (fun g => !isNot g) := by
  have goalEq : (execute C.gates sixInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sixEval C legal C.output r).trans ((congrFun computes (sampleSix r)).trans (sixTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sixInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract C.gates sixInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : sixInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sixInputs) : ∃ i : Fin 6, sixInputs.getD i.val zero = a := by
    rw [←sixList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sixInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sixInputs (sixInputs.getD i.val zero) sub (absentRowRow i) (presentRowRow i)
        (requiredInputs.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply requiredInputs.2 i j
      rintro rfl
      exact hn rfl
  by_contra! small
  exact no k (by omega) (eq ▸ run)

def g2062Y : Array (Bits × Bits) := #[(0x0,0x0),(0xffffffffffffffffffffffffffffffffffffdd,0xffffffffffffffffffffffffffffffffffffd1),(0xffffffffffffffffffffffffffffffffffffe7,0x24),(0x3a,0xa),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2062C : List ColumnInfo := []
def g2062A : List (List Nat) := [[]]
def g2062D3 (j : Nat) : Nat := 0x7
def g2062L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g2062D3)
  | _ => emptyPacking
def g2062I (_ _ : Nat) : Option (Nat × Nat) := none
def g2062 : Forest := ⟨2062,3,fun i => g2062Y[i]?.getD (0,0),g2062C,g2062A,g2062L,g2062I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2062P3_0 : block g2062 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2062B3 : block g2062 3 0 1=true := g2062P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2062T : checkedTables g2062 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2062 0 0 0 = true)
  · exact (rfl : block g2062 1 0 0 = true)
  · exact (rfl : block g2062 2 0 0 = true)
  · exact g2062B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2062G : graphValid g2062 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2062 : Lower true (varsX 2062) (graphGoal 2062) 4 := lower_forest (g:=g2062) (i:=0) (hints:=268961792) (before_sound [] baseKnown) g2062G g2062T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2062 := extendKnown [] 4 [(2062,[]),(2070,[67]),(2086,[83]),(2090,[50,82]),(2092,[50,33,81]),(4117,[67,16]),(4121,[50,66,16]),(4133,[83,16]),(8211,[67,32,16]),(8227,[83,32,16]),(32775,[48,32,16]),(65543,[48,32,16]),(98311,[48,32,16]),(98315,[32,16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2062 : Known true K2062 := extend_ok (m:=2062) baseKnown low2062 (by decide +kernel)
def g23Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffffee7,0xffffffffffffffffffffffffffffffffffc6c5),(0xfffffffffffffffffffffffffffffffffffdf9,0xffffffffffffffffffffffffffffffffffc969),(0xf5e,0x3d16),(0x0,0x0),(0xfffffffffffffffffffffffffffffffffff3bf,0x22ba),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g23C : List ColumnInfo := [(0,4,8211,0,4),(0,2,4117,0,4),(0,16,32775,0,4),(0,1,2070,0,4)]
def g23A : List (List Nat) := [[],[66],[33],[65],[16],[32],[64],[16,66],[32,65]]
def g23D3 (j : Nat) : Nat := 0x8028023ca621021e02108010
def g23D4 (j : Nat) : Nat := 0x4088058702f90810bc42043e08010
def g23H4 (j : Nat) : Nat := 0x7000000000004200
def g23D5 (j : Nat) : Nat := 0x83227c10
def g23H5 (j : Nat) : Nat := 0x1090002c500000000000015cd0400000003020200000a1800000000000000000
def g23D6 (j : Nat) : Nat := 0x3904f
def g23H6 (j : Nat) : Nat := 0x3c0000000000980000000000000598000015000000000002c000000000000000000000002100000000000000
def g23L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g23D3)
  | 4 => (3,2,2,0,0,5,0,g23D4)
  | 5 => (1,1,2,0,0,0,0,g23D5)
  | 6 => (1,0,2,0,0,0,0,g23D6)
  | _ => emptyPacking
def g23I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g23H4
  | 5 => lookupWord 1 31 0 10 2 4 g23H5
  | 6 => lookupWord 1 43 0 9 1 4 g23H6
  | _ => fun _ => none
def g23 : Forest := ⟨23,6,fun i => g23Y[i]?.getD (0,0),g23C,g23A,g23L,g23I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23P3_0 : block g23 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g23B3 : block g23 3 0 2=true := g23P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23P4_0 : block g23 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g23B4 : block g23 4 0 3=true := g23P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23P5_0 : block g23 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g23B5 : block g23 5 0 1=true := g23P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23P6_0 : block g23 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g23B6 : block g23 6 0 1=true := g23P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23T : checkedTables g23 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g23 0 0 0 = true)
  · exact (rfl : block g23 1 0 0 = true)
  · exact (rfl : block g23 2 0 0 = true)
  · exact g23B3
  · exact g23B4
  · exact g23B5
  · exact g23B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23G : graphValid g23 (boundsBefore K2062) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low23 : Lower true (varsX 23) (graphGoal 23) 7 := lower_forest (g:=g23) (i:=0) (hints:=206159219206) (before_sound K2062 V2062) g23G g23T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K23 := extendKnown K2062 7 [(23,[]),(39,[84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V23 : Known true K23 := extend_ok (m:=23) V2062 low23 (by decide +kernel)
def g2094Y : Array (Bits × Bits) := #[(0x0,0x0),(0xffffffffffffffffffffffffffffffffff7437,0xffffffffffffffffffffffffffffffffff0013),(0xbb86,0x304),(0xc2f8,0x30a8),(0x0,0x0),(0xffffffffffffffffffffffffffffffffffed49,0xcc40),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2094C : List ColumnInfo := [(8,0,2086,0,4),(4,0,2090,0,4),(32,0,2062,0,4),(2,0,2092,0,4)]
def g2094A : List (List Nat) := [[],[83],[50],[82],[33],[49],[81],[33,83],[49,82]]
def g2094D3 (j : Nat) : Nat := 0x8028023ea6a1221e12148110
def g2094D4 (j : Nat) : Nat := 0x4088058702fd0910bd42443e48110
def g2094H4 (j : Nat) : Nat := 0x8080000000000000e0
def g2094D5 (j : Nat) : Nat := 0x83227d10
def g2094H5 (j : Nat) : Nat := 0x101003c50000000000800003100200186000dc0000000000000d000000
def g2094D6 (j : Nat) : Nat := 0x3904f
def g2094H6 (j : Nat) : Nat := 0x401b00000a80038800330000000004a80000
def g2094L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g2094D3)
  | 4 => (3,2,2,0,0,5,0,g2094D4)
  | 5 => (1,1,2,0,0,0,0,g2094D5)
  | 6 => (1,0,2,0,0,0,0,g2094D6)
  | _ => emptyPacking
def g2094I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g2094H4
  | 5 => lookupWord 1 23 0 10 2 4 g2094H5
  | 6 => lookupWord 1 25 0 9 1 4 g2094H6
  | _ => fun _ => none
def g2094 : Forest := ⟨2094,6,fun i => g2094Y[i]?.getD (0,0),g2094C,g2094A,g2094L,g2094I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094P3_0 : block g2094 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2094B3 : block g2094 3 0 2=true := g2094P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094P4_0 : block g2094 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2094B4 : block g2094 4 0 3=true := g2094P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094P5_0 : block g2094 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2094B5 : block g2094 5 0 1=true := g2094P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094P6_0 : block g2094 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2094B6 : block g2094 6 0 1=true := g2094P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094T : checkedTables g2094 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2094 0 0 0 = true)
  · exact (rfl : block g2094 1 0 0 = true)
  · exact (rfl : block g2094 2 0 0 = true)
  · exact g2094B3
  · exact g2094B4
  · exact g2094B5
  · exact g2094B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094G : graphValid g2094 (boundsBefore K23) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2094 : Lower true (varsX 2094) (graphGoal 2094) 7 := lower_forest (g:=g2094) (i:=0) (hints:=70369013139456) (before_sound K23 V23) g2094G g2094T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2094 := extendKnown K23 7 [(2094,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2094 : Known true K2094 := extend_ok (m:=2094) V23 low2094 (by decide +kernel)
def g4156Y : Array (Bits × Bits) := #[(0x0,0x0),(0x0,0x0),(0xfffffffffffffffffffffffffffffffffff8cd,0xfffffffffffffffffffffffffffffffffd1841),(0x10f3a,0x14b4a),(0xfffffffffffffffffffffffffffffffffe0ff7,0x284b4),(0x3f02a,0x2e6aa),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4156C : List ColumnInfo := []
def g4156A : List (List Nat) := [[]]
def g4156D3 (j : Nat) : Nat := 0xf
def g4156L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g4156D3)
  | _ => emptyPacking
def g4156I (_ _ : Nat) : Option (Nat × Nat) := none
def g4156 : Forest := ⟨4156,3,fun i => g4156Y[i]?.getD (0,0),g4156C,g4156A,g4156L,g4156I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4156P3_0 : block g4156 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4156B3 : block g4156 3 0 1=true := g4156P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4156T : checkedTables g4156 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4156 0 0 0 = true)
  · exact (rfl : block g4156 1 0 0 = true)
  · exact (rfl : block g4156 2 0 0 = true)
  · exact g4156B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4156G : graphValid g4156 (boundsBefore K2094) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4156 : Lower true (varsX 4156) (graphGoal 4156) 4 := lower_forest (g:=g4156) (i:=0) (hints:=141014517940224) (before_sound K2094 V2094) g4156G g4156T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4156 := extendKnown K2094 4 [(4156,[]),(16407,[49,48,80,65,32]),(16435,[49,65,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4156 : Known true K4156 := extend_ok (m:=4156) V2094 low4156 (by decide +kernel)
def g16423Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffff775,0xffffffffffffffffffffffffffffffffe00045),(0x18fada,0x8631a),(0x31aae,0x17b2a2),(0x0,0x0),(0x0,0x0),(0xfffffffffffffffffffffffffffffffffc1dab,0x1edda8),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g16423C : List ColumnInfo := []
def g16423A : List (List Nat) := [[],[82],[33],[81],[33,81],[81,33]]
def g16423D3 (j : Nat) : Nat := 0x2790e219d43887948421af42442b10910ae42042b50810
def g16423D4 (j : Nat) : Nat := 0x1f887e90fc21fe21f843e887c10
def g16423H4 (j : Nat) : Nat := 0x1a280000000003900000000000000000040800206002972000000000a0800e321564800612
def g16423D5 (j : Nat) : Nat := 0xf
def g16423H5 (j : Nat) : Nat := 0x3520021c0000000000368000000000218003d600000138d391800000000025b000001780000000000000000000000e0a6600000000000030550c000020cfb800002d900000000c0a36018775100000000000000000000000d0000000000000144000001
def g16423L : Nat → Packing
  | 3 => (7,2,1,0,0,0,0,g16423D3)
  | 4 => (7,1,1,0,0,0,0,g16423D4)
  | 5 => (1,0,1,0,0,0,0,g16423D5)
  | _ => emptyPacking
def g16423I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 3 29 1 10 3 3 g16423H4
  | 5 => lookupWord 4 79 1 10 3 3 g16423H5
  | _ => fun _ => none
def g16423 : Forest := ⟨16423,5,fun i => g16423Y[i]?.getD (0,0),g16423C,g16423A,g16423L,g16423I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16423P3_0 : block g16423 3 0 7=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16423B3 : block g16423 3 0 7=true := g16423P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16423P4_0 : block g16423 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16423B4 : block g16423 4 0 7=true := g16423P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16423P5_0 : block g16423 5 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16423B5 : block g16423 5 0 1=true := g16423P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16423T : checkedTables g16423 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g16423 0 0 0 = true)
  · exact (rfl : block g16423 1 0 0 = true)
  · exact (rfl : block g16423 2 0 0 = true)
  · exact g16423B3
  · exact g16423B4
  · exact g16423B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16423G : graphValid g16423 (boundsBefore K4156) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low16423 : Lower true (varsX 16423) (graphGoal 16423) 6 := lower_forest (g:=g16423) (i:=0) (hints:=35184372351490) (before_sound K4156 V4156) g16423G g16423T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K16423 := extendKnown K4156 6 [(16423,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V16423 : Known true K16423 := extend_ok (m:=16423) V4156 low16423 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffc7f0fbbcffc9,0xffffffffffffffffffffffffff83448294e5c1),(0x79ff3657bbb6,0x18a835059b16),(0xffffffffffffffffffffffffff8ebbddae4cdd,0xfffffffffffffffffffffffffffcb33d6a0c8d),(0xfffffffffffffffffffffffffff0ddf1f9a26f,0x5ffff1f9226c),(0x7f1f5ec3753e,0x6757cae2703a),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(4,2,4121,0,4),(16,1,2062,0,4),(8,4,8211,0,4),(8,16,32775,0,4),(8,0,23,0,7),(0,8,16407,0,4),(8,1,2070,0,4)]
def g31A : List (List Nat) := [[],[16,66]]
def g31D4 (j : Nat) : Nat := 0x333b14c428a8155dcd6214540aaae6310a2a056675c8621503a3a9e4310a8196d4c6048540ce0a230242a054e7218553102a6b90c2a9881d154f21884408b8eca9a4220659531812110339288c09088117dd95308440
def g31D5 (j : Nat) : Nat := 0x1430030800830421430430410020850821410050020c304204004f0f0f0f0f0f25a59c8f030f002a2e9faa10909f8f0f258f000313939f9c9813908f0f0906030027e61141429f59721d03e621c8740f9c8621903776214540dd98851503756214540dd188515027e65c8540d7d4f215037451c8540d7d4e21503745188540f9c86215027c6548540d7d4d21502f86048540d7d89531035c6254c40d7d85531035c6154c409f597211035d53c8440d754e21103765188440f9c86211027f6548440b7d8d211035d5348440dd94521102f860484409f594211035d53084409f596418827f65508109f19542042f86050810bd98620042cd6308620
def g31H5 (j : Nat) : Nat := 0x1080001e5000000000000025aec84380000011fa4000000708000083001480000000004a00003cf0bf8a
def g31D6 (j : Nat) : Nat := 0x4400c6208040f001846200830804208010c0100410c40e0441002613801044184401041007c0803184210420982284200420802001422f8a8bdc2e117b856e83178bc9e2f07793617ca4451d4ea60001408000000c040100000001ff21d03fe43207f88640ff90a81fe21503fa42a07fc8440ff10881fd21103f842207f90620ffa9021fd52043fa84087f88010bf284857c5050afca3a05f14540bf288817e51883d843105f14520bf284215d5310abea6a05bd4940b6292817751502e8a2a05754c40aea9e415f53442dea4885b14910
def g31H6 (j : Nat) : Nat := 0x5100000041b51f804000000000012038c000002ebba300000000000b3b04000000000000000d6000c900000000000000000000000000000009080000000000000000000000000000000000000000000000000c0800000000000e340000000169800000000001c1a4b10da000000002c61c0000003c000007c664a00149800000000108000000000000000000204800000000000000340000000000145dc50000004440000000000000000000670459200000000000000000000000d0a0010a00000000000000232000005a2000254000000000000000000000000000000000000000000000000000147c000000000000008213000000000c900000038ef240010180
def g31D7 (j : Nat) : Nat := 0x1300c8058431090804c520c110c04840210cf0404c100ccb0405be541aa89a806a1a5442002c1a00fe42fd42fc42ff40fe40fd40fc40ff20fe20fd20fc20fe10fd10fc10
def g31H7 (j : Nat) : Nat := 0x50c00000000000000004850000000030c00000000000000001810000002540000000000000000b2800000000d2200000000bc200000000000000000000000000000000000000000000002a68000000000000000000000000000a840000000000000000000001cf80022e00000000000d7c0058f0000000000000001c000000000000049c3b800000000000000000000000010b0000000000000000000000000000c0400000001f5c00000000d480018300000000000000000000000000000000000000000000000000000000ac0000000000000000000000003c460b880350000000000000000000000000000000002c68000000000000000000110009000000000000016600031e001640000000000000000000000000000d8384c0000000162800000836003510000018100000000000000000000000007de000000000000000000000013a0000040e00164b2d800000000000000000000075a5000000000000066800000000000000000000000000000000000000032000000000000000000000000000000000000000000000024100
def g31D8 (j : Nat) : Nat := 0x203f
def g31H8 (j : Nat) : Nat := 0x8d190000000000000000000068800000000001aba48000000000000000bc248011300229c274c200310002000000000013400000000000000025487a5eb5758e004b80000000000000000000001ac000000000007e8000082f
def g31L : Nat → Packing
  | 4 => (14,4,3,0,0,0,0,g31D4)
  | 5 => (39,3,3,0,0,8,0,g31D5)
  | 6 => (35,2,3,0,0,9,0,g31D6)
  | 7 => (14,1,3,0,0,8,0,g31D7)
  | 8 => (1,0,3,0,0,0,0,g31D8)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 3 37 1 9 4 1 g31H5
  | 6 => lookupWord 9 191 2 11 6 1 g31H6
  | 7 => lookupWord 9 295 2 11 6 1 g31H7
  | 8 => lookupWord 4 79 3 9 4 1 g31H8
  | _ => fun _ => none
def g31 : Forest := ⟨31,8,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P4_0 : block g31 4 0 14=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B4 : block g31 4 0 14=true := g31P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_1 : block g31 5 1 38=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : block g31 5 0 39=true := (@block_merge g31 5 0 1 38 g31P5_0 g31P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_0 : block g31 6 0 11=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_11 : block g31 6 11 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_20 : block g31 6 20 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B6 : block g31 6 0 35=true := (@block_merge g31 6 0 11 24 g31P6_0 (@block_merge g31 6 11 9 15 g31P6_11 g31P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P7_0 : block g31 7 0 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B7 : block g31 7 0 14=true := g31P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P8_0 : block g31 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B8 : block g31 8 0 1=true := g31P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : checkedTables g31 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g31 0 0 0 = true)
  · exact (rfl : block g31 1 0 0 = true)
  · exact (rfl : block g31 2 0 0 = true)
  · exact (rfl : block g31 3 0 0 = true)
  · exact g31B4
  · exact g31B5
  · exact g31B6
  · exact g31B7
  · exact g31B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K16423) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 9 := lower_forest (g:=g31) (i:=0) (hints:=206561872390) (before_sound K16423 V16423) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K16423 9 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V16423 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffff07ff9fcef,0x1008fcec),(0xfffffffffffffffffffffffffffecf8f3fc73d,0xfffffffffffffffffffffffffffe558315421d),(0xffffffffffffffffffffffffffff0ff1c67371,0xffffffffffffffffffffffffffffabfdf81131),(0x1f001ff99d6,0x1fd49f78952),(0x0,0x0),(0x1fffe062f9a,0x1fe6ea62782),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(8,32,65543,0,4),(8,4,8227,0,4),(32,1,2062,0,4),(2,1,2092,0,4),(0,1,2094,0,7),(8,0,39,0,7),(0,8,16423,0,6),(8,2,4133,0,4),(4,1,2090,0,4)]
def g47A : List (List Nat) := [[],[82],[33],[81],[33,81],[81,33]]
def g47D6 (j : Nat) : Nat := 0x8617948421
def g47D7 (j : Nat) : Nat := 0x4008c4100f408a61011518d0d200fe21fd21fc21
def g47H7 (j : Nat) : Nat := 0xc000
def g47D8 (j : Nat) : Nat := 0x2a05f
def g47H8 (j : Nat) : Nat := 0x3d800000000000000000000000004800000000000000000000000000000000000000a680001060041400000000000000000000007500000003700000c2007580000000000000000000000000000000000000000000036400000000000000000000700000141000000000000000000000000000
def g47L : Nat → Packing
  | 6 => (1,2,4,0,0,0,0,g47D6)
  | 7 => (3,1,4,0,0,7,0,g47D7)
  | 8 => (1,0,4,0,0,0,0,g47D8)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 8 0 8 1 3 g47H7
  | 8 => lookupWord 2 103 0 9 2 3 g47H8
  | _ => fun _ => none
def g47 : Forest := ⟨47,8,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 1=true := g47P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P7_0 : block g47 7 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B7 : block g47 7 0 3=true := g47P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P8_0 : block g47 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B8 : block g47 8 0 1=true := g47P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g47 0 0 0 = true)
  · exact (rfl : block g47 1 0 0 = true)
  · exact (rfl : block g47 2 0 0 = true)
  · exact (rfl : block g47 3 0 0 = true)
  · exact (rfl : block g47 4 0 0 = true)
  · exact (rfl : block g47 5 0 0 = true)
  · exact g47B6
  · exact g47B7
  · exact g47B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 9 := lower_forest (g:=g47) (i:=0) (hints:=105553519708678) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 9 [(47,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffc3fbeffab,0xfffffffffffffffffffffffffe919009386a2b),(0xffffffffffffffffffffffffff7c7ffff1fd77,0xfffffffffffffffffffffffffe2421d285b553),(0x0,0x0),(0x18787c3df2edc,0x147cee7768c9c),(0xfffffffffffffffffffffffffff807fce149dd,0x1fb773de949cc),(0x1fff800ce92fa,0x1fe7fbace92f0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(32,2,4121,0,4),(16,1,2090,0,4),(0,48,98315,0,4),(0,8,16435,0,4)]
def g59A : List (List Nat) := [[],[16,84]]
def g59D4 (j : Nat) : Nat := 0x9759631083e02108010
def g59D5 (j : Nat) : Nat := 0x20084121088100401020c402a48243a60813201c02fca310778c620eea98417e51083bc62107b88420f6108417e52042f8a4087e08010
def g59H5 (j : Nat) : Nat := 0x378000000
def g59D6 (j : Nat) : Nat := 0x41911a0446406110c80bca9b300fe20fc20fc10be40bc40
def g59H6 (j : Nat) : Nat := 0x9000000000049c000000000000000000c2000000001660000000000000000000000000b400002460000000000000002880000000d2000000000000000000000000001880000000050000000000000000b0000000000000000000000000000000000000007540000410000000fc0000000
def g59D7 (j : Nat) : Nat := 0x1207f
def g59H7 (j : Nat) : Nat := 0x30000000fb0000c46800003923000000004100dc0000004200
def g59L : Nat → Packing
  | 4 => (2,3,2,0,0,0,0,g59D4)
  | 5 => (10,2,2,0,0,7,0,g59D5)
  | 6 => (5,1,2,0,0,6,0,g59D6)
  | 7 => (1,0,2,0,0,0,0,g59D7)
  | _ => emptyPacking
def g59I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 9 0 6 1 1 g59H5
  | 6 => lookupWord 2 119 0 9 4 1 g59H6
  | 7 => lookupWord 1 25 0 8 3 1 g59H7
  | _ => fun _ => none
def g59 : Forest := ⟨59,7,fun i => g59Y[i]?.getD (0,0),g59C,g59A,g59L,g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P4_0 : block g59 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B4 : block g59 4 0 2=true := g59P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_0 : block g59 5 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B5 : block g59 5 0 10=true := g59P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6_0 : block g59 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6_2 : block g59 6 2 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B6 : block g59 6 0 5=true := (@block_merge g59 6 0 2 3 g59P6_0 g59P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P7_0 : block g59 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B7 : block g59 7 0 1=true := g59P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact (rfl : block g59 1 0 0 = true)
  · exact (rfl : block g59 2 0 0 = true)
  · exact (rfl : block g59 3 0 0 = true)
  · exact g59B4
  · exact g59B5
  · exact g59B6
  · exact g59B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 8 := lower_forest (g:=g59) (i:=0) (hints:=105759677354506) (before_sound K47 V47) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K47 8 [(59,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V47 low59 (by decide +kernel)
def g4157Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffe8701e85f,0xfffffffffffffffffffffffffffffe0000001d),(0x0,0x0),(0xffffffffffffffffffffffffffffff780e91a3,0x806c0a2),(0xf0e7e4,0x2254e5e0),(0x180ff1e28,0x1c4a91a00),(0x1ff0007d0,0x1f7c90740),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4157C : List ColumnInfo := [(36,0,4121,0,4),(24,0,4133,0,4)]
def g4157A : List (List Nat) := [[]]
def g4157D6 (j : Nat) : Nat := 0x105f
def g4157L : Nat → Packing
  | 6 => (1,0,1,0,0,0,0,g4157D6)
  | _ => emptyPacking
def g4157I (_ _ : Nat) : Option (Nat × Nat) := none
def g4157 : Forest := ⟨4157,6,fun i => g4157Y[i]?.getD (0,0),g4157C,g4157A,g4157L,g4157I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P6_0 : block g4157 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B6 : block g4157 6 0 1=true := g4157P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157T : checkedTables g4157 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4157 0 0 0 = true)
  · exact (rfl : block g4157 1 0 0 = true)
  · exact (rfl : block g4157 2 0 0 = true)
  · exact (rfl : block g4157 3 0 0 = true)
  · exact (rfl : block g4157 4 0 0 = true)
  · exact (rfl : block g4157 5 0 0 = true)
  · exact g4157B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157G : graphValid g4157 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4157 : Lower true (varsX 4157) (graphGoal 4157) 7 := lower_forest (g:=g4157) (i:=0) (hints:=35253226045444) (before_sound K59 V59) g4157G g4157T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4157 := extendKnown K59 7 [(4157,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4157 : Known true K4157 := extend_ok (m:=4157) V59 low4157 (by decide +kernel)
def g32815Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffec73c1ff3b5,0xfffffffffffffffffffffffffffe0014132695),(0x179c7e7edca,0x802a4410a),(0xffffffffffffffffffffffffffff81f8f89a69,0x1e5e8489860),(0x1fe0f008e76,0x1f7ad118e64),(0x0,0x0),(0x1fff000919c,0x1fffa869998),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g32815C : List ColumnInfo := [(4,32,98315,0,4),(40,0,32775,0,4)]
def g32815A : List (List Nat) := [[]]
def g32815D4 (j : Nat) : Nat := 0xafa9a216f52442baa6085b54810
def g32815D5 (j : Nat) : Nat := 0x102ff10fe10fd10fc10
def g32815H5 (j : Nat) : Nat := 0x66900000002ba000000
def g32815D6 (j : Nat) : Nat := 0x105f
def g32815H6 (j : Nat) : Nat := 0x12c00000000788400069
def g32815L : Nat → Packing
  | 4 => (4,2,1,0,0,0,0,g32815D4)
  | 5 => (4,1,1,0,0,0,0,g32815D5)
  | 6 => (1,0,1,0,0,0,0,g32815D6)
  | _ => emptyPacking
def g32815I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 15 0 7 2 1 g32815H5
  | 6 => lookupWord 1 11 0 7 2 1 g32815H6
  | _ => fun _ => none
def g32815 : Forest := ⟨32815,6,fun i => g32815Y[i]?.getD (0,0),g32815C,g32815A,g32815L,g32815I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P4_0 : block g32815 4 0 4=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B4 : block g32815 4 0 4=true := g32815P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P5_0 : block g32815 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B5 : block g32815 5 0 4=true := g32815P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P6_0 : block g32815 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B6 : block g32815 6 0 1=true := g32815P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815T : checkedTables g32815 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g32815 0 0 0 = true)
  · exact (rfl : block g32815 1 0 0 = true)
  · exact (rfl : block g32815 2 0 0 = true)
  · exact (rfl : block g32815 3 0 0 = true)
  · exact g32815B4
  · exact g32815B5
  · exact g32815B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815G : graphValid g32815 (boundsBefore K4157) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low32815 : Lower true (varsX 32815) (graphGoal 32815) 7 := lower_forest (g:=g32815) (i:=0) (hints:=316659617497602) (before_sound K4157 V4157) g32815G g32815T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K32815 := extendKnown K4157 7 [(32815,[]),(65567,[84,16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V32815 : Known true K32815 := extend_ok (m:=32815) V4157 low32815 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[(0x31cfc3cc1a33ef7bdf727b1eb7fee4,0x8100023048239c42650ea3da64),(0xffffffffde703cf3eddc3cfe2bdf86fd4bfd1b,0xffffffff02004c81894c14d8029402f103b513),(0x9ffc3f7c77eff104c4dcb9636472de,0x7dee36787487a304421d98624460ce),(0xffffffffe07fc07f8600fbdd7a2957e498a3f9,0xfffffffffb7f647ef6c5e39d7a2b37641822b9),(0xffffffffff80007fff0f3de6ed67a4b1ae0bad,0xbdfbbbef7b1bfd66fd63a491ac0ba8),(0xffffffffffffff8007f03e6971e9484af105bb,0xfffffffffffffbffddfa3e7aa1e94808f00599),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(16,8,16423,0,6),(40,4,8211,0,4),(18,1,2092,0,4),(36,2,4121,0,4),(4,48,98315,0,4),(8,48,98311,0,4),(40,2,4117,0,4),(16,1,2094,0,7),(40,0,23,0,7),(1,2,4156,0,4),(20,1,2090,0,4),(40,1,2070,0,4),(4,0,59,0,8),(0,32,65567,0,7),(24,4,8227,0,4),(24,2,4133,0,4),(48,1,2062,0,4),(0,16,32815,0,7),(0,2,4157,0,7),(32,0,31,0,9),(24,0,39,0,7),(4,8,16435,0,4),(16,0,47,0,9),(24,1,2086,0,4),(32,8,16407,0,4),(24,32,65543,0,4),(40,16,32775,0,4)]
def g63A : List (List Nat) := [[]]
def g63D5 (j : Nat) : Nat := 0x690081a0408020041000e400280280000000000000000000000000000000170060000060000009b42819194c611813291d694915d1711813283eea580200764c951a1da8076205544c95185d6a091550704c951c1de1c915513218151c1d21c915513218151a9c285542013218151c1be97985c87218131c1be63955c87218131a1baa5855c8721813183dea581204764c95083dea581204764c940b26a80911d9434c94083bea582208764c54083bea5822087654530a5a6969161f63c8220b3268c915d863c8220c5c65581204704c920a17e9592e1d6318c10a27e9192e1d6318c10a1be9593e1d6218810a2be9193e1d6218810c1be1f9560d6218810c2be1f9460d6218810d0b5d79460d6218810d0be557460d6218810b1ae91655887054810f0a591545887054810e345d88120132cc410e645d08120132cc410e31e19624c9718c010d235d39258e620c010a27aa0865d1320c010e645d081201320c010a1ee9586dd93244010a2ee9186dd93244010a1e69798dd93244010a2e69398dd93244010
def g63D6 (j : Nat) : Nat := (if j<2 then (if j<1 then 0x32042d9b2d29ac499021e4d6554d624c810f46b2286b12640863d61b76dc5320431eb0cb2ee2990214f796553714c810c7dbb50038a640853d65a871c5320439ceecb10e2990219f287600714c810c7cc36edb82640853e65b71dc132042be32db8ee099021cf196dc7704c810cf8c36e3b82640877494f71dc1320431eeed408e0990218f776604704c810e75bb2c4382640877498c711c132043ba4a6388e099021de2621c4704c810ef0b10e2382640853ee59541c132042be122aa0e099021cd96558c704c810e6cb1ac4382640873a595621c1320439d2c8b10e099021a3f865514254410a5fcb2a8b94820858fe595454a4104353f0ca1a652082147f9560976cc410c6fc3f0c9966208727e19744cb310439390cba26598821ccd7658932cc410ec6ba2c499662087355d8814cb31043b2ae840a6598821cd976e0132cc410eccba7009966208676e1c804cb310439b2ec4026598821d997420132cc410de8409009966208733dd9624c93104317f0dba264908218df86e157308410e664c2e6b104208733e5573588210431ef0cb12e3280216cd9298e628c010c6fc32ea99460084b7a63654ca300431ef0cb12e3180219d7864c9718c010ee2b1264b8c600851fe55825d83004333ae9c12c61802199d7460e620c010c6ec3ac731060087275d16398830042d9f24b1cc418021ccd635ca620c010e4eba2c6b10600873358d72588300425bd30432641802199f865d1320c010e4fc32e89906008667619744c8300439390cba26418021d8d74989320c010e66bb2c499060087635d1624c830043b2ae9c0a6418021d9574205320c010eccba10099060086f4204804c8300439af2c992e218021cd4964c9710c010ee2b1264b886008774241325c4300421ff30b2ee7100210fe98dd56388010d66b1b0529c400863de19655c6200431ef0cb1ae310021acd6360a5308010a7acb4a7388400873558e539c4200426f72ac3265080213bb946193284010a7cc9707bb2200853e64f82dd9100431f6edc12c6880218fb76e0d62440108fc4bb0c99220084dee55864c91004277728c3264880211f898dd93244010c7dc36ec992200863e61b764c9100431f731bb264880218f898dd93244010e6dc9eec992200873ae4b764c9100433b10eb1a6488021cdb7658d3244010cf443ac4992200873add9624c9100433e10e40a64880210f7985c47118132c3ac2ae2388c09961d1d8815513254719b06b90c4302a3a35742055418151877cc2e4390c0a8e3360d721c8605461df30b90e43026386d855c8721813186fcc2e6398c090e17615731cc6048713b08b98e63024383e865537154940d1aaa702a90c2a063a5da80d8c21882b5329c0aed904418eb985d863c8220e34b2ac4382a40873258e621c132043992c6b10e09902189f865d1320c010 else 0x96318c10c6fc3904b18c6087175d48258c6304393ae8412c6318218df9858d7218c10c6e4c2c6b90c608733e49635c86304399924b1ae431821ccf9858d7218c10e664c2c6b90c6086975978258d5304353ac9c12c6a18214df9758e53d881087fcbb0ca9ec408537e5d6354f620425db25c32a9310218ef9760a6398810977c930d29cc4085b3e496394e6204359ac6c14a7310212ef9261a4398810b67c92c721cc4084bb66253d8a6204359b0729ec5310216ad942096558810b66c9904b2ac4084bd65b81551620423bf30b98e6b10214df965cc7358810d66b1b0529ac40862f6197494c6204393ae8b1ca6310218ef95e1d6218810c76caf0eb10c40863be4f87588620431dd27c3ac4310218ed93e1d6218810c7649f0eb10c40863be1f85588620429df2ec2ac4310218ef876156218810e57c2ae8b10c40872b61574588620431df0fc1ac431021c6d75e0d6218810e56ba706b10c40853b65e83588620431df0f41ac431021c6d75a0d6218810e56ba506b10c40853be5d83588620431df0ec1ac43102166f9560d6218810e36bab06b10c4085abe51835886204395ae8c1ac4310218ef8720d6218810e36ba906b10c40872b5d083588620429d930b9ac431021ccc835cd6218810e67cc2e6b10c408733261735886204399f2ab9ac431021ccf855cd6218810e66c2ae6b10c40853b65e53588620431df0f29ac431021cad7494d6218810e66b9ca6b10c40863be1d535886204395ae8a9ac4310212ee98d8d6294810e1fbb2c8aa2a40843fe6176d8d520434dacac16c6a9021a6d865966254810b37cb2a9312a40859be5165589520438dacbba2c4a902166f965516254810f16b22a8b12a40871b59773589520425dd31b1ac4a902157b945947054810abdcb2a8382a40874e591541c152043ad72ab10e0a9021ce9645887054810eb4aa2c4382a40870fdd96555142042d5f2caa4c4a1021caf755916250810b57cb2a8b12840878b595545894204395ac9b9ac4a102163f96551525081087fcc2edb1664084b7e6163d8b320430ff0b302ec990218bf84981764c810c3f43d0a3b2640861fa1d851d93204317d0ec20ec990218ee87608764c810d3ac2d023b264086ae612801d9320421ff30bb6ca990210fe97e19544c81087f4b90caa2640847da5f81551320431eeedc0aa8990211f697205544c810c7bbb102aa26408637a1f7698d32042d9b25b2ac6990214dc97595634c810a6f4b8ed29a6408637dda8094d320438bf2bbb2a699021c5f76595534c810e4fca6eca1a6408727dd96450d320425bf30b1ec4990218ee87dda624c810b674bcc731264086b3a1e639893204359b0cb1cc499021ccf7558e624c810b66cb4a7312640859b6547658932042d5b283b2c4990214ec97595624c810b67caac6b126408733dd563589) else (if j<3 then 0x7e0880dd9310c6abf2ac10e098863ccd82588704c431e6c482c43826218e2fe1f64550604865bf26c3aa8302438df985cc7318121e2ebaae6a98c090c3fe5d8550c6048793ae8b9a86302438df87dcd3218121e4e49b08382c610da7653851c1630879392ec20e0b184369d94e047058c21d4ec2702382c610db6a43811c16308753b08c08e0b18434de9021d6354421a6f4b900b1aa210e3721c8058d510871bf30b18e0a88438dc9858c7054421e7348f07bb24210d3b64c80dd9210862fd2e40aa8994a14f691ddb714ca50aba48aa9b8a6528637e18805cc219431ef03408ec992a18f581204764c950a7b488edb8a64a843fa60874c8615425eb2fc0a6430aa1ccf921d9324c550c7bc0d023b264a063d604811d9325029f520408ec99281c9f911d9434c940e4f488eca1a64a07276447650d32503939223b286992818be86553714c940d1fc3aa8a90c2a062fe1d544c861503d1a86b926430a812f597e053218540d5aaa702990c2a063be0a821d9315031db04410ec98a814bd93e107648540c5e438ecaa242a062f2607655121503178edc1aa890a811de97e05524ca30b3a48aa8b12a318637658874c9518c2ab92e994a2a8c611df984c87054630b5bc8aa8b14831843f65f86553218c2b3b2d41ee890c610fe97e19544863087ecbf0caa0431863be5b87484218c339f27c3a4210c612bf9461e521853095fca30ea90c2984bd65f81548614c31df05410eca8a618ed822087654530d4eb2501b8a64186a7592801c5320c353ac9408e099061c9d641c4704c830b6b48102992c2186b5204804c9610c39b72cc18e0908614f996e0c705472087f4bf0caa26310637e5b874c431882bd327c0aed904415e99320576c8220cf548b0fb1e411073a2457618f208833d130bb2a3904419eb985da31c8220cf44c2ec98e411053ea46861c1324829f52dc08e09924157b95604704c920addca302382649053ea58811c132482af32a408e0992415b994204704c920cf8c0902382649063e65c804c8614835b2e64026430a41af2912013218520d78c8900990c29073ae59821c1510839d72cc10e098841d6b95608704c42087f4c6ec992a388537e5f864cb31c431bf0fc326598e21c9f865d132cc710cedc390099663887365d8804cb31c43b32e84026598e21c9d94e19730871087f4bd01b2a650843fa5f86551328423ed2e40aa899421cf071980704ca10e2ebaae6a9cc108537e5d3254e608431bb0739ce5304214ed929ce7298210e6739a65394c10843fe5d8354a608421ff2ec1c65304212de98d95328c210e4fc32e899061087655d0814c8308438bf2a3b2a6992219f0812017298c10a6ec970eb18c608637e4b8758c630431bd25c3ac6318218dd92e1d6318c10c6e4970eb18c608637e1f8258c630438baebc12c631821c9d74e else (if j<4 then 0x4008010084550080e42985f890042020190080640ae04032057174040320102b8040080100200400801002015cb89542c8040ae0642b8040aa14c2884b43212008444c320642023907203a1e839076010020040528100203907201002004052810020040080101b833c080c20102945d06c15a29404008126190408420e81b0360100c815c250420740b41001302002000387b08aa4e1b0aa593d54a037154942a3fcab04382c399477a58805c6534ca1fd2d406e2a92658f59720554d8532a7a48aa9386c2994f52418194c614cb1eced40ee030a6559d9420e7018532a7d484ecb80c29961f9db855c0614cb17cedc22e030a651fb985c07018532c7d432e0380c29966e611701c0614ca3bf2ec0ca7b02653d89060653d8132b6d484a7b0ec09943f66271d87604ca9eb3138ec3b02658f5989c761d8132e6b29ce3b0ec09963e65e80d87604cb5b4a7406c3b02651dc9760653181329ec48303298c099567652839c4604ca3ef30b88e230265975855c4711813287fcc2ebb08c09963d61671d84604ca5bb31298c2302656d59194c6118132b6d484a6308c09953de6171184604ca4fb2a40ae8302652f49161d5418132c3fc3eeaaa0c09943f65c81550604ca1ff30baee2302654f595dc67118132a7a48aeab88c09953d245745c4604cb1eb0ab88e2302658f974a007118132a7d486edb826528e3ddda811c1329472eeeb408e0994a35779260c7155151a6f4b700b98c4a8d37a58805cc62546bad22402e6312a34dc9060c764c951c6ec1d003b264a8e3ee02801d9325471f300400ec992a347e901d9544c951cbb4b902aa264a8d3ea4376dc1325469f5203b6e0992a38f476a04704c951aba48aa838264a8e37e5d83188605471b92ec18c4302a3acd835c86218151b3a48aa9b98c0a8d9d245545cc60546ce922aa6e4302a30ff985cf7218151b3a48aa8b90c0a8c3fa63735c8605471df30b90e4302a38ed835c87218151d1fc3aa8a10c0a8e1fe1d544c8605470f90eaa264302a3674915513218151e66b9ae4990c0a8e9e550804c8605468ff2e994a2302a38bd8660c7055241c5ec3304382a920c3fa5e81d953290637d2e402a8994838bf76201544ca41a3fcab0c3826520c3f663651c1329061fd2e402ca992834bf974ca4118141d4eb250038a6598cb765a81dc132cc753ac940ee0996632dd96a04704cb31d4eb25023826598f27590711c132cc6db52040a6530663ad8812013298331a3f480ecaa2a498cbbe4987550604c70ff0fbaaa83026387c71e157218131d3dc2900b90c098e3be61721c8604c78df2ab90e43026387d87dd65218131e37baae5290c098f1b5d572548604c64ff2ac3c843026327f9561d421813187fcbb0aa10c098d97e5572cc8604c6d9f24baa643026365f955c93218131b2fcaae5188c098e3 else 0xd20050800014100c09064202805081a014204005080f014203c040805040200006081a040e010202c0e014302c0403805100101020040431c302c102c09080b004205410040008062c4ad0c0608028b410280308032c4ad0c0302822b40a00c3280b108b1028030d2d04104b424801008ad02432b40508020242280ad0801080206001080188020000301432a00008060002280100018a0103c10380101005100200c261c010801028000c0a00422b410141040101810080900c2008100c020806041a015200c05010100c03010200c100410180108040142010102810240a081500424b4030800241038104008010020040720e40200400801002004008010020040080102a85500801002004072010020040080e4020040082c00202e9cfb1d71a3900838063a040080100201900804a020041b981002004008366020040083590205f82134c1c8cfc210421c81b0080e42a8511990080c804008010020040aa0101c804008010020b68080105802959286c020c74080100d80403606c0d804008010020040080100d80403606c02004032064020000321542a8550aa0ba0840e80801008404188042020040080e40840400801002004008010020040080105fcb9c320e40c804008144020040082da5b4000080101c804008010020040080105b44800801014a040082c8020041600102a804008010020acd530640c81085d06c020a44080100200400801002019008000084a780801002004008010020550aa010020041488a502004008010020040080100200403227f02004139010020040080a50200400815c02004008010020040360100200400801002004008010020040080100200400826a0200400806c0200412e8100201b0360100d8040080100d8040080104968f8dba2c43e834ae010020570080100205700806c0d81b036010020040ae01002002036042020040210dc0200400806c1c81b1029f8020040080ba174040210420840400801001002072010020550f8008020040080e4020778e8810020040080100200400801002071008010388710db81002004008010020040080102a8190080102a8040aa01002004008064354674c81900200400801002)))
def g63H6 (j : Nat) : Nat := 0x5a000122b0200032000000000000e5400000a22c710f80000121400000000e080000000107b0ba16001c3851286932003cc000000000c380062400000000000220000000000000000000000000000e02000000000000000041b0000000000000000000000000c53918000000000000000043000000c1269200000000000000000000000000000000081f8b00000000000000002478001354745358d001094007a1726000000000010002c
def g63D7 (j : Nat) : Nat := (if j<11 then (if j<5 then (if j<2 then (if j<1 then 0xf7655142043ab59162508109f586dc5420436d5507150810cdd639c3320425fe15764c8109bf845d9320423fa1c764c810a7d851d932042af610764c8108ff865d5320427e201754c8108fe87d95320423f21d654c8108ff865d1320427e201744c8108fe87d9132042b761a534c810cdf7694d3204337dd9534c810cdf7690d3204337dd9434c810ece6398932043b358e624c810ecd63589320427d61b714c810df371dc1320433b588704c810df3711c1320437c1c4704c810dda631c1320437658c704c810dea621c1320437a588704c810df2811c1320437c604704c8108fe87d8951042afe195490410abd8690a410436b5ca4290410ead6290a41043375d932cc410d9d744cb310423fa1f624c410cdf764c931043b3589324c410cdd635c8310423f61f63c84108fe87d95210423fa1f6348410cbf74d8d210432fdd16348410cdf865cc210433be1d6208410ced75588210433b5cd6208410dd573cc4210429f61a5294010e6d6294a500427de197194010add86cca30042b7e19328c010ecd624ca300427de19718c010dd5325c630043675d1630c010cdd635c830042b7e19320c010d9d744c830043754c9710c0109f7865c6200423f61f6308010aed82d8c200433b5d56208010ced73588200433d58e7108010cf7635c4200433d58d71080109f9870c020043b658c3008010cfb85dd9100433ee0f7644010cfb82dd9100433edd96544010cfb7658d100433edd962440109f8874c9100433edd93244010bf1820c5100421fa187155151c76861c5545469d2055418151caf8758a4290727dd9434ca41c3f765515190727d9173189418df8758c6388637e1d630c6218fb87580608868fe1573d9121a3f855c364486a76107058c21ccd635ca51087275d163cc421c3d7655241943335cf6208550c9c7650d325030f1d954545408dc865cc215023761f63085408dd8718c2150327dd33258630c9f744c9618c32759173c84308bd86dd1210c3275917308430a9d84dc563c83275d163cc7208df8758c638823de1d61186209e987d97208827a61f63c8220ce97698f208827a61c63c8220ce97618f20882ea61063c8220ec96318f208827a61f61c8220ba984d87208827a61c61c8220ba984cc7208828fe1173d9520a3f845c7654830fd9574cc520c3f65dd121483275d163cc420c9d7458c300828fe1173d9510a3d849cb6544297a0e72d9510a5d839cb6544317d967308510c9f649cc2144317d957308510c9f645cc214423761f63085108dd8718c21443339cf6208510ccd73d88214423b60876550108df8758c63043175d56318c10c9d7458c630433358d7218c108ef87588620431b5d56218810cad7458862043335cd6218810ce5621c54204339588714c810ce9621c132043335cd6208410c9d7458c300433958a7188010 else 0x7d8d618823f21d32586208ff8758461882dd20554546208fe87d8d51882afe195490620cbd7655241882ede055490620cbd74987318823fa1f654c6208fe809d83188277e1d310c6209ef87546218823fa1e6148620cbf74985218827b61f6508620ced76d94218827b61f6308620ced76d8c21882faa0363086209ed8718c21882eb6106308620bea8018c218827b61e53086209ed87d8421882eb6136108620bea80d84218827b61f3108620bad84cc4218826fe117194220d7571946508826fe11718c2208fd87984308832f5d2610c2209ed87084308836b5d0210c220deb855db208837ae0d76c8220deb815db208837a20576c8220be98398720882fae0d61c8220de976947208837a5d951c8220beb83547208837a5da31c8220de9764c7208829f60673d95208fc865c6534823fa1b71549208fc865c7324831fd9571cc9208fe86dc5324831fd97714c920cfa861c1324823f61e53185208fd87cc861482bde053218520af8804c8614823f61c61cc520cbd74187314833d61c61cc5208fc865d6314823f219738c520c7f655ce314823f219754c520cdc76cc93148397d97324c520cdc764c93148397d95324c520cbf74185214823f6187155020cdd639c2530823f21d6354420cf773985510827b6087054420cf6611c1510837a6087054420cf573986410833758e70cc4209ed821c1310833d984704c420de9821c1310823f61a71940208fd869c630082afe11618c020add868c630083b5586318c020add860c6300832f5d2610c020dad74884300823fe19738cb109f8805ce32c423fe19754cb109f8805d532c42b761a534cb10cf9861c132c43675d132cc7108ff865d631c423fe19728c710cdf76cc931c423fe19720c710cdd635c831c432fdd163487108ff865cc21c4337e197308710cbf76551428436d5507150a10ade80d8f328423fa1f654ca108fd8794e608423f61f32982108fd870ca60842af613628c210d9d744c830842fca065088210adf825d76344337d8d7294d108fc865ce324431fd95738c910cbf645ce324423f219754c910ade8694d32443371da534c910cdc7654d324431fd95720c510cbf645c83144337d8d720c510c7f655cc214432fd917308510cdc865cc214433b5cf62085109f586dc55404337e1d6318c10cdd635c8630433758d7294c10cdd639c253043975956354c108ff865d5430427e2017550c10e9d6458d43043375ce6398810aed8298e62042bbe096398810aed8218e62042bb60f62988108fe87d8d620423f61e6318810cdd7398c620431f5d56318810cbd7458c620433be1d6218810ced75588620433b5cd6218810a7f86551520431fdd95454810e6d65589520433b5887054810d79651c1520435e5507054810de9621c1520423fe1975508109f8805d542042afe195450810cb) else (if j<3 then 0xc860486bd2053218121af8804c8604863fa1c3118121afa800c4604863f6187055021cbd841c163086b7a037558c21adc8055163087a76107058c21cdd639c2530873721d6354421cdd631c1510873758e70cc421cef84dd9210873be0f7648421cec80dd9210873bdd95448421afa80dce60086af6107398021afa801ce600863fa1e5398021af880546600863fa1f3198021abd84cc660086bea033198021af8804c6600874f5507150a508ff874ca619438f55142586508fc874c9619432fdd1325865097f874ca519429fe193294650e7532586519425fa1e524c650c7f76949319432fddb74486509f8805cd219432fdd2614865097e879452194337e1973086509ef87484219423f219718c9508fe86dc5325423fe1d3218550af7814c8615423f219728c550cdc764c931543b3d89324c5508fd87187215423f2197288550cbc76dd1215423f21973485509f8805cd215432fdd061485508fc865cc21543372197308550ced73d88215426fe1d3290640adf815d763502b760672d8d40adf815cb63502b760a71d8d40adf825c7635023f2197194940cdf635c6525023fa1b7154940d3d54dc55250337d8f71549408fc865c6325032f1d9544c9408fe86dc5325038f5d55418540abf8355061502bd6065218540e3d5454861502bde0552185408ff874c861503a750d3218540af7814c8615038f55061545408fc865ca315032f1d9544c5408fd87187215033d61c61c85408fc865ca2150337d8d7288540cbf841d9215032f1db7448540cbc7655121503a7dd36348540cbc7650d215033e61870487309bf845c6528c3735c93294630b7481551518c23f21d62546309dc874c9518c23fa1e6154630bb781552418c36b5ca42906309dd8794a318c277e09760c6309bf845d5218c27e20175486308fc87595218c32fddb7448630cbc76dd1218c367a0f7448630d9d83dd1218c367dd37348630d9f741cd218c367dd33248630bd681cc9218c337dd93248630d9f744c9218c2f52053248630cbf74985218c277a1e3148630d9f748c5218c277a1c3148630d9f740c5218c27be1d21086308fc865c6524c26fe1171949308fe86dc5524c2afe117218530af781548614c23f61c61c8530cf587187214c23f21972885309bf845ca214c23f21975485309bf845d5214c27e2017548530cbc76dd1214c32fdd06148530e9d64dc5320c3a7590714c830e9d641c1320c33721d3258430ed4814c9610c33be1d62c8430cbd649c3210c33b58a70c8430cbd649c2210c32f5907048430ced621c1210c33d9847048430dd9831c1210c32f5927008430abf84486600c33e6187054720cf9861c131c833be19720c7209fa801c554882af6106398620abd84d8661882af61273986208fd8794e618823f61f3298620af8804ca618823fa1f65586208fe8 else (if j<4 then 0x6190f1f55270d8552e3d745506054b4f5537154942d3d541c15250b8f5d55418542e3d545486150abea037298332afa80dc660cca3fa1b71551328fe861c5544ca3fa1870551329dc805c6534ca3fa1b71549328fe86dc5424cabd20554d85329dd8794c614caf56065318532af781550614ca7761e53d8132bda8094f604cb3d9c761d8132afa80d87604caf6a02531813297f855c4604ca6fe117118132cf671d84604cb3d5c46118132af880550604cabea037118132cf7719c4604ca9fe157118132abf845c4604cabbe097118132a7d851c4604caaf6107118132cf5711c4604cabea007118132afa80dc6600ca3fa03764ca51d75831c5545475d60871551518fc805cb635474f55071509518fe861c1425463fa1a764c951cdd831d9325463fa00764c951c7c7655132546dd205544c9518fe861c1325467da04704c951a7c864ca51546b760c6218151ced72188605478f5d15418151cef729c860546af6107218151add831c8605473b5c87218151afa801c8605478f5514218151af880508605463fe1d32181518fc874c860546be2013218151cbd861c1549063fa037258e41d3d541c1529063fa03764ca418fe87d95329066f21d544ca41cbf7655132906ede05544ca41d3d541c1519063f20172d8d418fc87595325063fe1d3218141af8804c860507a7590714cb31e9d64dc132cc737dd8704cb31e9d641c132cc737e1d3298331cdc874ca60cc7b6e013298331ed8804ca60cc63f2017694a318fe80dd9528c63f2017690a31cdd629c3318c63fa1870551318fe801d9524c71f1d954549318fc865d5424c72f1d954509318fe861c1424c63fa1b759053197f855c8604c73b5c86218131ade86cc8604c6be2015418131cef729c8604c69fe157218131a7d851c8604c6af6107218131ced721c8604c6bea007218131af880508604c6b760a3118131cdf82dd9310c737203764c431cdd621c1310c6bea0372980318fd861c154c867b6087055321cdd639c253c86af6107398321afa801ce60c863fa1e5398321aed8294e60c86bea0031983218fe80dd9518871fdd954546218fe87d8d518863fa1f644c621cfb831c1654873e60c7059521b9d83dc364486afa0273d9121cbc76d91544863fa1870551219f6811c1544873ee147058d21cf9851c1634872fd927018d21cbf649c2534863f2197550d21cbf649c33248737d8e70cc9218fe861c5324872fd90714c921cf6861c5324872fd90704c9218fe809da514863fa1b7590521abc86552414872f9d954905218fe809da314872fd92700c521cbf645cf604872fd917318121cdd7318c60486be2015418121cdf739cc604869f6147318121abd841cc60487375cc7318121aed821cc60486bea0073181218fe8794c604863f61e5318121aed8294c60486bea0253181218fd87c else 0x433fe19720c410cfd855db210433f61176c8410cfd835db210433f5d965c8410aff86553210433f5d954c8410cfd7658f210433f5d56388410afd8694e21043b758e5388410afd86cca21043b758f3288410aff864ca21042fe2013288410cff76595210436f5977448410aff86551210433fdd96348410dbf7458d210436fdd16248410aff864c9210436fdd13248410ddf855cc210433f5d563084109fd8794c21042bf61a5308410ddd7394c21043b758e5308410dfa539c0210437e54e7008410cff874ca60043bd2053298010d7d655ce500427fe097394010e7d6558e500435f5957294010e7d6558a50042df61a5294010e7f6394a500439f58e5294010f6d6294a50042bfe193294010df5625c6500427fe09758c010bdd8298e30043775d5638c010edd6558e30042f7e09638c010ddd635ca30043b798e628c010edd6358a30042bfe19528c010bdd86cca30042f7e19328c010ddd764ca30043775d5328c010edf654ca30043b7595328c010fce624ca30043f3589328c010df5625c6300433f609760c010bdf8258c300433fe19720c010cfc865c8300437758d720c010df8805c8300427f61e620c010dbd7498830042f760e620c010edd63988300437b5ca620c0109ff87588300427f61d620c010cfd76588300436f5d1620c010edd63588300437b5c9620c010bdf864c830043b7e19320c010bdd864c830043b7219320c010ddd764c830043f3989320c010fcd624c830043f5e05320c010fd4814c830043f6201320c010df5625c4300433f5977388010cff655ce200433f5957388010cfd75d8e200433f5d96388010cff7558e200433f5d56388010afd8694e20043b758e5388010bed8294e20043bb98e6288010eed6398a200437b5d56288010eed6558a200437b5cd6288010eed6358a20042bf61b3288010edd63cca20042bfe193288010df6539c6200437d54e7188010df5655c6200437d58d7188010cfd855d8200433f60d76080109ff87594200433f5d96508010cfd75d8c200427f61e6308010ddd7398c200427fe1d6308010cfd7658c200433f5d563080109fd8794c20042bf61a5308010ddd7394c20043b758e5308010bed8294c200437b5d56208010eed65588200437b5cd6208010eed63588200437d94e7108010df5539c4200437d5957108010df5635c420042bfe096384010aff864ca10043bb5893284010bf9828c210043f64ca3084010bf98388210042fee096384010bfb8358a100437ee1d3284010bfb864ca10042fe6193284010fd9634ca10043fa5893284010ff0814ca10042fee096344010bfb83589100437e21d3244010bfb864c910042fe6193244010dfb764c910043f658d3244010fe9624c910043fc20532440108fc805cb635523f20172185548fc805ca6194ebea0371982538fc805ca))) else (if j<8 then (if j<6 then 0x3b71da634c810bdf8558d3204377dd5634c810edf6558d32043b7595634c810ede6058d32042f761a534c810ddf7694d32043b7dda534c810ddd7694d32043b71da534c810bde8094d3204377dd9534c810f5d6554d3204377dda434c810ddf7650d32043e7591434c810cff76d8932043b758f624c810bee8798932043bbdda624c810eec76989320437bdd6624c810ded75989320437bdd2624c810ded7498932043f398e624c810fcd6398932043f394e624c810fcd5398932043f390e624c810fcd43989320433fdd9624c810edd6358932043bbdd9624c810eec76589320437bdd5624c810ded7558932043bbd95624c810eed65589320437bdd1624c810ded7458932043bbd91624c810eed6458932043f3e0d624c810fcc8358932043f398d624c810fcd6358932043f394d624c810fcd5358932043f390d624c810fcd4358932043bb041624c810cff76549320433f1d9524c810cff7650932042bf61b714c810cff76dc532042fd61b714c810ef586dc5320437dddb714c810df775dc532043f598f714c810fd653dc532043f998b714c810fe562dc5320437d597714c810df564dc5320437d553714c810df562dc5320437d50b714c810cff761c532042fea00714c810df6871c5320437ddd8714c810df7751c532043f598c714c810fd6531c532043f9988714c810fe5621c532043fca00714c810ff1801c5320437d548714c810bf986dc1320437eddb704c810dfb75dc132043f698f704c810fda53dc132043fa98b704c810fe962dc1320437edc7704c810cff761c132042fda04704c810bf5811c1320437d1c4704c810cfd651c1320437edd8704c810dfb751c132043f698c704c810fda531c132043fa988704c810fe9621c132043fca04704c810ff1811c1320437e1c4704c810df9851c1320437e594704c810df9841c1320437e590704c810df9541c1320437e588704c810df9521c1320437e508704c810aff864ca51042fe2013294410d7d54dc9510433fd8f7254410cfd63dc9510433fdd96254410def72589510433fdd16254410e7d5458951042bfe194254410f3d54509510427f21d3254410aff864c9510427fe097590410bbf83552410427fe097390410dbd545ca410433f5d56290410ebd5458a41042bf61a5290410eed6294a41043cf5515290410bbd8390a41042bfe193290410f9d434ca41042fe2013290410dfa529c2410437e54a7090410aff864c9410433f60976cc4109fd8758b310433f5d962cc410dbd7458b310437b5c962cc410ddf874cb31043b7e1932cc410edc864cb31043775d932cc410fcd624cb31043f520532cc410fdb804cb31043f620132cc4109ff825d631042bfe19544c410cff64dc9310433f593724c410cff76589310437bdc9624c410aff865093104377dd9324c410fcd624c931 else (if j<7 then 0xf5db6394810bed82d8e520427fe1d6394810cfd7658e520437be1d6294810ded7458a52043bbd916294810eed6458a520437b5cd6294810eef6358a52043bb58d6294810cfd639c2520427fe097654810b7f84595520427f61b7454810d7d65dd1520433fddb6454810bed82d91520433fdd96454810b7f86551520435fdd95454810f3d64551520427f61b7354810d7d65dcd520433fddb6354810cfd76d8d520439f5976354810bed82d8d520433fdd96354810cfd7658d520439f5956354810cff7650d520439f5976254810bed8698952043db5966254810f6d5498952043bbd8e6254810eed63989520439f5956254810f6f8558952043db5956254810def7458952043bbd916254810eed6458952043db5516254810def7358952043bbd8d6254810eed63589520433f58c7054810df9641c1520437e58c7054810df9431c1520427fe1d6590810cfd76596420427fe1973908109ff8758e420433f5d96390810ded7558a42043bb5956290810ded7358a42043bb58d62908109fd86dd5420427fe197550810cff76595420436fdd56450810bbf86551420436fdd95450810f3d65551420427f61b7350810dbd64dcd420433fdd96350810cfd7658d42043af5916350810cff7654d420433f1d95350810ded7598942043eb5526250810eed6398942043af5916250810def75589420437b5d56250810eed6558942043ebe116250810fad54589420437bdcd6250810eed6358942043cf5515250810df565dc5420437d58f7150810df5531c54204377e1d63cc810cfd76d8b32042f760f62cc810edd63d8b320433f5d962cc810bdf8358b32043b758d62cc8109fd87d96320433f5db658c810bed82d96320427fe1d658c810cfd76596320427f61f648c810cfd76d9232042fb60b648c810cfd7659232042bfe19548c810afc8655232042fd205548c810def8758a320437b5d5628c810eef6558a32043bb595628c810ded7458a32043bbd91628c810eed6458a320437e203764c810cff85dd9320433f617764c810cff84dd9320433f613764c810cfd82dd9320433fa07764c810cfe80dd9320433f203764c8109ff825d9320433f981764c8109fe871d932042df614764c810bbd841d9320433fa1c764c810e7e851d9320439f614764c810ebd841d932043bb608764c810afe811d932043bda04764c810afe801d932043bea00764c810cff76dd5320433f1db754c8109fd86dd5320427fe19754c8109fe87d95320433fddb654c810cfd76d9532042fb60b654c810afe87d95320427f21d654c810cff76595320433f5d9654c810afc87595320427fe19744c8109fe87d91320433fddb644c810bed82d91320433fdd9644c810aff8655132042bf219544c810cff7655132042fde05544c810bf48155132042f7a1e634c810edf7698d3204 else 0xc72594109ff825d7640427fe0973d90109fd82dd9540427fe097655010b7f82595540427f61b7355010d7d65dcd540436f59373550109fd82dcd540427f61b7255010d7d65dc9540436f59372550109ff825d763042bfe0965d8c10cfd655cb630437de057298c10df4815ca630437ee017298c10df8805ca630427f60b7558c10afd82d95630439fdd56558c10aff8459563043b7e0d6558c10aff8259563042bf6176458c10afd82d9163042bfe195458c10afd86551630439f5955458c10ebd6455163042fde055458c10cff65dc9630433f5977258c10cff64dc9630433f5937258c10edf8258c63043b72096318c109ff825da530433fe097694c10cfc825da5304377e1d6394c10bdf8258e530427fe197294c10ddd635ca530427fe097654c10f5d6558d53042f7e096354c109ff825da43042f7e096390c109ff865ca430427fe097650c109ff865d5430427fe097550c10edd6558d43042f7e096350c10aff83597620433f59573d8810cff8758f62042bfe1563d8810cfd7558f620427f61e53d8810afd8694f62043775ce53d8810edd6394f62042bf61953d8810e7d6554f62043b758d53d8810cfd7659662042fbe096598810aff86552620433f5d76398810ddd7398e62042fb60a6398810bef8258e620433f5d56398810cfd7458e620427f61e5398810afd8694e62043775ce5398810edd6394e62042fb60a5398810afd8690e62043b758e4398810bed8290e62043bb94f6298810eed53d8a62042fe2017558810afd83d9562042fbe096558810e7f7559562042bfe116558810aff8359562043bbe096558810eec8259562042bf6176458810afd83d9162043afdd16458810aff8655162042bf6195458810e7d6555162043af5915458810bf781551620433fd977358810cfd65dcd620433f9837358810ddf739cd62042dfe157358810bbf845cd62042fe2017358810ddd731cd62042bfa1f6358810afd85d8d620433fdd76358810ddf7398d62042fb60a6358810bef8258d62042bfe156358810cff7558d62042bfe116358810cff7458d62043b7dcd6358810edc7358d62043bbe096358810eec8258d620427fa1e53588109fd8794d62042bf61a5358810edd6394d62042fb60a5358810afd8654d620439f5955358810edd6354d62042bf61a4358810edd6390d62042fb60a4358810afd8650d62043af5914358810edd6350d62042ef6127058810afd830416204377e157318810cfd7558c620427f61e5318810afd8694c620436f5d25318810ddd7394c62043b758e5318810dbd7454c62043bbe156218810eed8558862043bbe0d6218810eee8358862043bb60d6218810eec8358862043bb94d6218810eed53588620427f61f6494810cfd76d9252042fb60b6494810cfd76592520427fe1973948109fd87d8e520433)) else (if j<9 then 0x618c220edd658c6308837ee04704c920dfa811c1324837e604704c920df8811c132482bfe0d7518520aff855cc614833f5d57318520afd8794c61483b75ce5318520afd8754c61483b75cd5318520afd87cc861483b75cf3218520aff874c861483b75cd3218520cff831d9514833f60c7654520cfc76dcd514833fdcc6154520cff851d9314833f614764c520aff83552610833f58c7054420df9831c151082fbe09758c420aff8655231082fbe09548c420cfd659c2310837e610704c420bef83552210833f5ce6194020ded7388650083b7596318c020dec815c8300833f617764cb10cff76dd532c43b7dda534cb10cff7654932c42bf61b714cb10cff761c532c42fea00714cb10ef9861c132c437edd4704cb10fda531c132c437e1c4704cb10df9851c132c437e548704cb10aff864ca51c42fe2013294710cfd83dd951c433f60b7654710cfd63dc951c427f21d3254710cff764c951c4377e1d32cc710edf864cb31c43f620132cc7109ff825d631c42fde09518c710cff865c831c433f5d56388710afd8694e21c42bf61b3288710edd63cca21c42bfe193288710bf8804ca21c42fde0d5188710cff764c921c436fdd13248710ddf855cc21c433f5d563087109fd8794c21c42bf61a5308710ddd7394c21c437e94e7008710df9539c021c433f60e70d9610cfd829c3658427f60b73552109ff825d5438433f58e7094a10cff7654d428437d54c7150a10afe801d9328433fddb754ca10cfe60dd532842bfa1f654ca10afe80d9532842bfe19544ca10bf48155132843b7dda534ca10bde8094d32843bd983714ca10afd861c532842fd618714ca10ef5861c5328437ddd4714ca10fd6531c532843bd980714ca10aff861c1328433fdd8704ca10bf6811c1328437d1c4704ca10efa601c1328433f594704ca10aff835d6608433f5cd7598210afd829ce60843b74ca7398210afd8794e60843b75ce5398210afd8294e60843b74ca5398210afd8754e608439f5d55398210edd7354e60843b74c95398210afd839ca608433f9ce7298210eed329ca60842bf61e5298210afd8394a60843bb5ca5298210afd8754a608439f5d55298210afd8354a60842bf61f3298210edd73cca60842bf61e3298210afd838ca60843bb5ca3298210afd870ca608427fe097394210e7d6394a508427fe09758c210ddd754ca30843b7d95328c210edd654ca308433fe19720c210edf864c830843f5205320c210cfd65dce208433fd957388210cfd655ce208433fdd56388210cfd7558e20842fb60a5388210df6539c6208437d54e7188210efb864cb108433fe14764c910cfd851d9324433f1db754c910edc7694d32442bfa18714c910cfc761c5324439fd94714c910ebf641c5324427fe0973d94109fd82dd1650427f60b7359410bbd841c965042f76 else (if j<10 then 0x4ca40cff655ca319033fd97724c640dbf72905319033fe04764c940cfe811d9325033f604764c940cfc811d9325033fd97714c940dbd54dc532503af5517318540aff825cc61503afe117218540ebd545c8615033f5cd7218540ebd435c861502bf61e5218540aff8754861502bf61e3218540eed728c861502bfe1d3218540ebd544c861503bb9c93218540eed724c8615033fd95728c540dbd545ca315033fe08764c540cfe821d9315033f608764c540cfc821d9315033fd97724c540dbd54dc931503af550614c540cff7218531503bd60c61c8540bbf83552215033fe0c7648540cfd831d921502bfa1f6548540bbc8755121503af1d95448540bbf8355121503b7a1f6348540ebd5418521502bfe055458a30afc81551628c36f5507150a30bdf81549328c2f7205524ca30bdc80549328c377548714ca30aff82552618c2bf6125298630aff8454a618c39f5515298630afd8590a618c2bfe154298630afd8550a618c3af5514298630cfd7458a518c3774ca7094630cff76dc9518c33f1db7254630ddf73dc9518c33fdd87254630afc87589518c33fdd16254630e7d54589518c2f721d3254630cff72985518c39f58a5154630f5d32945518c3774c87054630cff7558a418c33f5d56290630ebd5458a418c33fdd56250630cfd75589418c3af58a4150630bdf82546318c377201720c630aff86553218c2bfe195488630bbf84586218c27fe1d5188630aff86546218c33f5967088630ddf329c2218c3774ca7088630aff86551218c33f5947048630ddf321c1218c3774c87048630aff86550218c27fe1d6108630bbf84584218c2bfe195108630f5d32946508c2f760a3194230f5e528c6508c2bfa1b7154930afe861c5524c2bfe097518530afd859c8614c2bfe157218530cfd755c8614c3afe117218530afd87948614c2bfe1d5218530afd87548614c3bde055218530ef481548614c33fe087654530cfe821d9514c33f6087654530cfc821d9514c33f1db7254530afe861c9514c33f1d87254530afe87d89514c3bb1cb6254530cff72185514c3bd61461c8530cff851d9214c33f6147648530afe80dc5620c3b760c7158830afe801c5620c2bfa047058830cfc711c1620c2f7a03714c830edd861c5320c2f7a00714c830bde811c1320c3771c4704c830edc804c9610c33fa017608430dfb831c151c837e60c7054720dbd641c554882bfe0d7598620aff8355261882bfe157398620afd8550e61882bfa036394620cfd639c2518833fddb7354620def731c9518833fdce6154620e7d63945518833f58c7054620bbf8355241882bfe19548c620aff86546318833f596708c620aff86551318833f594704c620ddf321c131883774c8704c620bef8355021882fbe0d5108620cfd73986508839f58e5194220ded73086508833f5d6 else 0x131aff85508604c6bf6154218131ebd74508604c7af5514218131ef880508604c7b7dcb3218131edd72cc8604c7b7dd53218131edd754c8604c7b7dc93218131edd724c8604c7af5d24118131ebd54904604c7b75d63118131edd728c4604c7b7201624c431ddd821c1310c6bf60f7598321aff8355260c867fa037355221cfd861c1548877d60470552219fc805d5438873f1c15458a21cfd861c132886efe0d5490621aff8355260886bf6154398221cfd831c1654873f60c7059121afe861c154486fda047055121cfd851c163487afe1764d8121e7d75d9460487af5d36418121ebf85d9060487af5d76418121ebd75190604867fe1d5418121afe8655060486bf2195418121ebf6455060487afd917318121ebc645cc60487b75cf6318121edd7318c60486bf6137518121afd83dd460486bfe117518121aff835d4604873f1c57518121afd85dd060486bf60f7418121aff855d060486bfe0d7418121aff8755060486bf61d5418121e7d7555060487af5d15418121aff8355060487be2015418121afd85dcc604873f5d77318121afd84dcc604873f5d37318121aff855cc604873fdd57318121cfd755cc60486bfe117318121cff745cc604873f5d17318121cfc715cc60487be2017318121afd8794c60487b75ce5318121afd8754c604879f5d55318121edd7354c60486bf61e4318121edd7390c60486bf61d4318121afd8550c60487af5d14318121edd7350c60486bf61f3218121edf73cc860486bfe1d3218121edf734c860487af5524118121eed7588460487bb5ce21181219fe80dcd540873f6187055021cfd851c163087b7e147058c21edd851c163087b7e047058c21edd811c163087b72016354421cfd631c1510877b6147048421ded831c121086bf60f7598021aff8355260086bfe0d5198021afe81dd932942bfa04764ca50b7c81551329433fddb714ca50d7f75dc5329433f593714ca50d7d54dc5329433fdd8714ca50cfc761c5329435fdd4714ca50d7f751c1329433fe1d3298650e7f854ca619433f21d3258650d7f874ca519439fe193294650cfd645ca319435f551728c650d7e529c2319433f593724c650d7d54dc9319435f948704c650ddd321c1319433f58e70c8650cfd639c221942bf21d6448650b7c87551219433f58c7048650ddc805cc219433f58e7008650afe811d9325433fe04764c950cfe811d9325433f604764c950cfc811d932542bfa1b714c950cfc76dc532542bfa18714c950cfc761c5325433fe1d32d8550ef4814cb61542bfe097318550afd839c861542bfe0d7218550cfd735c861542bf61e3218550aff874c8615433fe1d3218550afd874c8615433f21d3218550edd734c861543bde053218550ef4814c8615433fe08764c550cfd821d9315433fe0c7648550cfd831d921542bfa0765)))) else (if j<17 then (if j<14 then (if j<12 then 0x1cfd861c1329473f590704ca51df6811c1329477d604704ca51cff874ca609479fe153298251ddf805cc62547772017318951cff639c062546bfa03764c951afe801d9325473fe00764c951cfe801d9325473f600764c951cfc801d932546bfa1b704c951cff76dc1325473f1db704c951afe861c1325473f1d8704c951bf6811c1325473fd90704c951d7d541c1325479f2193294551cfd73d8b60546bfa1932d8151afc864cb60547b75cf6318151cfd73d8860547bb5cb6218151afd8318860547bb5c862181519ff874c860546bfa193218151afc864c8605479f5537318151afd82dcc605479f5517318151aff825cc605479f5537218151afd83dc8605473f5cf7218151afd839c8605479fe157218151e7d545c860546bfe0d7218151cff735c8605473f5cd7218151ef8805c860546bf60c7218151afd8790860546bfe1d4218151afd878c860547bb5ca3218151aff874c8605473fe1d3218151afd874c8605473f21d3218151e7d544c860547b75cd3218151eee724c860547bb5c93218151efb804c860547be2013218151e7d73944605479f5ca5118151e7d32944605476f60c7055241dbd821c154906bfa07654ca41afe80d9532906ef201544ca41cfe861c1329073f618704ca41cff651c1329073f594704ca41dbd541c1329073f60c7059541cfd821c165506bf201654c941cff651c1325067fe1d3218141aff825cc605073f5cd7218141afd8794860506bf61e3218141aff874c860507af4ca4118141bde801c532cc6f7a07704cb31edf861c132cc6f7a04704cb31ddc711c132cc7b721d3298331edc814ca60cc7b720132983319fe80dc9658c73f60870596319fe80dc9548c73f6187055231afc80551628c73f6147058a31cfd841c1628c73f5507058a31d7d541c1528c67f2017550a31cfd861c1428c6bfe095498231afd8494a608c6bfe115298231e7d5454a608c6bf6164298231aff8550a608c6bf6154298231ebd5450a608c73f6087059531cfd821c1644c6bfa187055131afc80553624c6bfa187050931e7d75d94604c6dfe157218131eed72d88604c7bb5c86218131afd84dd4604c6bf60b7518131aff845d4604c6bfe097518131afd85dd0604c6bf60b7418131aff855d0604c6bfe097418131aff87550604c6bf61d5418131e7f75550604c7af5d15418131aff82550604c7be2015418131afd85dc8604c73f5d77218131afd84dc8604c73f5d37218131afd849c8604c6bfe157218131e7f855c8604c79f2157218131cff755c8604c73f5d57218131aff845c8604c73fdd17218131cfd745c8604c7be2017218131afd841c8604c6bf61e5218131e7f75948604c6bf6125218131eed72948604c6bf61d5218131e7d75548604c79f5515218131eed72548604c6bf61e4218131aff87508604c6bf61d4218 else (if j<13 then 0x3c0036002dc0000027c01f8017400600002bfe097318554cfd735c861552bfe097318154cfd735c8605533f5ce7118154cfe729c4605533f5ca7118154cfd735c460552bfe097118154cfd725c4605533f6087058653cfd821c16190f3f6087059543cfd841c16194b3f60c7058652ded829c36154b3f61270d8552cfd839c36154b3f60a70d85529fc805cc6154b9f5517318152cfd851c16190b3f60c7058642cfd539c66090b3f60c70595429fe80dc55250baf5517318542cfd539c06150b3f5d67118142cfd739c46050b3f54e7118142cfd529c46050b3f5d57118142cfd735c46050b3f6087058732cfd861c5548ca7fa007155232cfd861c1548ca7fa047055232cfd851c1618cb3f6107058632cfd541c1618cabf2055498232afe86dc5544ca7fa037155132afe861c5544cb3fa1871551329fe801c5544cabfa187055132cfe861c1544ca7fa0470551329fe80dc5524ca7fa0071549329fe811c1424caf7a0253d8532cff659c3614cb77a0e70d8532dde539c3614cb7ba0a70d8532ded829c3614cbbd20554d8532cfd859c3614cb3f61270d8532cfd549c3614cb3f60a70d8532cfd429c3614ca7f2017518532e7d75d94614caf761e5318532bde8094c614cabfa036118532cfe76dc0614cafda077018532dfb709c0614cb3fd967018532ddc839c0614cb7794e7018532cfe765c0614cadfe157018532bbf845c0614cadf6147018532bbd841c0614cafda047018532df9701c0614cbbde055418532cfd529c0614caf760653d8132cff659c7604cb77a0e71d8132dde539c7604cb7ba0a71d8132ded829c7604cabf61761d8132cfd75d87604cbb794f61d8132cfe71d87604cbbea0361d81329fc815d4604cb9f5d76518132bde8794c604caf76065318132bde8094c604cafea037118132df7719c4604cb3fd967118132dde839c4604cb7794e7118132b7f855c4604caefe117118132b7d851c4604caef6107118132df5711c4604cafea007118132afd85d84604cb3f5d76118132afd85184604cb3f5d46118132ede53184604cbbd9c46118132ef571184604cbbea006118132ef980184604cabf6137518132aff845d4604cabf2057518132afd85dd0604cabfe157418132afc815d0604cabfe1d5418132afd87550604cb9fdd55418132ebd74550604cabf2055418132ef880550604cabf2055218132afd85dc4604cb3f5d77118132afd84dc4604cb3f5d37118132cfd759c4604cb3f5d27118132cfd529c4604cabfe157118132cfd755c4604cabfe117118132cfd745c4604cabf6147118132cfd751c4604cabf6107118132cfd741c4604cb3f6187050a51afe80dd932946bfa00764ca51d7f751c5329473fddb704ca51d7f75dc1329473fdd8704ca51cfc761c1329475fdd4704ca51bf6811c1329473fa18704ca5 else 0xc91e0c1c8c12006f0c0c01c44c03c0c6031a4276c276cbfb85214276c80a0bf34beb0be2cbda88610861086108610bc407d10861091e0bc408610bd240c607d10bca0bc4066f0bb74b97cbaf0ba24b97cb8d4b850b7f0b76cb6a0b5f8b550990c801cb4ccb4487f38b3e86108b388b304b25cb1b4b10c8d60b088b004afa4af2062f4aec00c00ae3c7824adb8ad10ac680e88abe4ab60aadc276caa58a9b015cc27cc27cca92ca884a800a77ca6f80c60a698a6140930a5905274a4e80930a464a3e0a35ca2d898aca230a188a0e0a0389a5c9f6c9f0c9e649de09d149c909be89b409abc9a5c98ac9990990c98ac97bc96f013c88100966c960c956494bc941457fc936c92c461ec9240569456940c0091e0915c90d890787df48ff48f708f100fb48e448dc078248d608d0061ec8c7c8bd40e8888b08b2c8a3c89947cb08934000088b08808876086948610856884e4843c83948310828c820871f41d4c7df481608100810080a0801c7f987f387ed8027c7e7871f471f471f47df47d707d100e880e887cb0027c7c087b847b007a5879b031a444b8792c7884782477a071f4774076981d4c761471f41d4c0e8871f4756c0e880e8874e8748874887404733872d8725471f41d4c0e88714c70a46ffc6f546ed007506e4c6dc86d446cc06c3c0d2044b844b80e280e286bdc6bdc6b5869cc0e286ad46a2c0c6069cc69cc027c0c6069480fb468c4694868c4681c679866f0666c65c4656444b864e0645c081063d80cc0635462f45cd05cd0624c61ec618c60a8610860a860245f645fc45f645f045e5c5db457fc276c5d305cd05cd05c285b805ad85a5459d0594c58a457fc5778571856941e78563407b007b0521455b05508546053dc535852d45274527415cc5214521407500c602e2004c80444514850c450404f504ea84e244d584c8c4be44b844adc4a3449b049b04908486047b803c0471046b04608451844b84434438c4308426041dc4134408c402c2e203f603f003e583db03d083c603bb83b103a6839c039183870305437ec3768370836a8362435a034b033c032d02e20322831a4190830d830542fac2f042e5c2e202dc0027c2d182c942c102b8c2b082a602a00297c28b0282c276c27cc276c26c4261c2550027c027c0c6024cc244823c423642304228021d82178211820701fa41f201e781dac1d4c1cc81c441bc01b3c1a941a10198c1908186017dc17dc175817dc17dc175816d4162c15cc156c150c14881428142812c0111c0c600c600c6013c81344101408100a1412c00810126011dc0810117c111c08700a1408d0109810140b1c0b1c000000000fb40ee80e880e280d800c000d200cc00c000c600c000b7c0b7c0b1c0a980a14099008700930087008d0087008700810081007b0075006f00690063005d0054c04c80444036)) else (if j<15 then 0x58024402d7fa17f417f4135b535b57ee1203d7e8126fd06757e214a3d7d557c897c297b817ad97a31798978e1209d7839209d77b56879775576d14a3c1099764d758175217479741973717311728d720935b5711935b570716f396e6d4f056da16d416cbd6c156bb56b316a6569e1695d209cfea168fcfb7d687967f567956710fea1411966b1662c782565cd654964c5641d632d6285619560ed60680c015fe553cd5f615eb8b3e95e115d455cc15bd15ae15a39599158a157b1570956a9564955a154d40c01545153cd5349527d51f9517550f1506d203d4f05500d4a3d08e5499544a948ed4f6509a509a54f042e200e894e814ac14dd94d5508e54cd14c4d4bc94b454ac0fc9c62f415cd4a3d08e5499544a948ed4844fb7d47c1476146dd4659458d450908e5220544a9442543a1434142bd423941d8fb7d41554119409540353fb13f2d3ea93e0139f80c013d593cd462f53c753bcd2e593b253a592e5939f9397538f00c01384937a00931376536bd361535b5350d3465209d1e15203d33e117fd335c62f462f532b5325531acb3e8b3e9312930a4c0c123a92eb8ff60117c62f462f53044b3e92fc12d75088409312f3d08852eb92e58fdbd2db00c012d752cf12c6c62f4828d088508852c0d06152bac62f52b292a5d29d905b52931288927e1275d1e151f7d1e1526fd22e92679261925dd25351e150e9d24d51e15242d17fd23a9232522e92288ff60c78d2205215d20d9209d203d1ef902d91fb91f7d1ef91e511e1462f51d901d4d1ce91c651be11b391ab519e9196518bd185d17fc62f51755168915e115811520fc61149cb3e913f5134d128111d911302e2110d0ff6110280c0106150fc90f210e9c5f650df50d710b6062f50cc90c690be50b610add0a5909f909bd09a509a5094508e462f508850801077d06d50675061505b50531048903e1035d02d9027901d1012900807489002027ccffc0ff60fe40fedcfea0b304fea0fea0fea0276cfe40fdbcfd5cfcfc276c5214fc9ccf00fc60afa4fbb815cc0360fb7cdf080c6006f053dc06f0fad4fa50f9a8b004f924f8a07d10f840da04f774f6ccf66cf5c47cb0f540f4bcf438f3b4f330f2d0f24cf1a4f120f078efac1908ef04ee5c19082e20edb4ece87d10ec1ceb502e201908eaf0ea6ce9c4e91cdaac90d8c1c8e850e7a8e700e67ce5d4e52c7e78e4a8b850cf60b76ce424aec0e358e2d4adb8e2086564e160e0b8dfecdf8cdf08de3cddb8dcecbfb8dbfcdb3013c8daacda049e64d980d8d8d854c0c0d7acd704d680d5d8d554d4d0d470bc40d410d344d2c0d23cd194d110d068b3e8cfe4cf60cf00ce58cdd4cd08cc60cbb87488cb34ca68ca08c960c894b3e860a8c7ecc78c08d01d4c8f1008d027cc13c8c6e4c660027cb3e85694c5b8c4ec80a0c420c3787824c2f4c24 else (if j<16 then 0x12d75e2adf89c5719f861d149f801f7a1f6f9f651f5f1f549f4e99e61f489f3e18e29d0280c000c01f2f1f2480c018b7df1a109bdf11df07509a50945eff1ef48c0c078247825ee7dedd4c0c1ed740361eccdec48893509a5d149eba108e5eaf90945ea2de9a9752108e5209d08e509bcff61e92526fd08e58b7de87d82f51e151e151f7d09a41d4dd14909a456351e142e21e7f9e774000108e50945e6f1209c0c6109bd08e509bdbe6509bc0c6108e5dbb108e508e509450945e625e57d91b8fb7de51d09a47825e4991f7cb3e909a51e15e414c78d24d40871d149dc35e3914ac1e2ad09bdd7e57e8109a5d149e30d91b906153cd5e2ade205db0926fd09a4fea00c01209dd149e1a40c01e1452c6ccf61e0c11f7ddff5df4d29d80871dea5de21ddc11e1509a5dd61dcddd1840c018b7d8b7d09bddc34aec1dbb11f7ddb09da3dd9711e14fc9dd8a5d820276d26fdd7e51e15d73d68794d547825d6ddd635d5b10615d52db93dd485209d91b923a9053109bd0885061502d9b9c17521d3dd209dd35862f51e14aec1d28d209c8f111f7dd1e462f5d149d185d1480c00fb7dd0e827ccd4111e15d089d029afb9d02926fd8b7c276d1e1509a4fb7caec1cfa5cf20ca091e147ed9cec021192679ce619e00aec0aec139f938f1cdb80c0139f8fea1cd35ccb1cc0909bdcba9cba923a80c01cb01c9d5ca7dc9d5c951c8cdc825c7c5c741c6e1c65dc5d9c531c465c3bdc2cdc1dcfb7cff61c158ff61c0d4fb7cfb7dc051bff1bf4922e8c0c109bd9c5c0c01bec5be65bde0c0c0fea00c0176d181a5bd81bd21b079bc9d2d75ae75bc1944a91f7d44a82e2109a5bb71baed82f462f5ba45ae75b9c1b93c62f505b58025aacda0e9aacdb8ddb859b7d5b775b6cc7489b66d3cd5b31862f5b5e9b589b529b4c9b469b3c1b31852740cc1b271b1a5b0d91e15b079b019afb9af7c0c000c0062f509a52d75aed5ae7535b5adf10c69ad91ad31acd1ac71a815abedab8dab2daacdaa6da9c5a91d998da599a899a815a76da6e9a61da599a515a49062f5a3e9a34105b5a2bda1f1a16da0e9a0419fbd9f8102799d4109a59efd9d4102799e9c09319e60f9240930fea19e01209cff6106759d7d816980858024402d8f6d9d419cbd9c5c62f59bfd209c7489917d9b559af408719a719a10fea0aec1209cfb7d998d98e51521061598609078aec062f47f3997b908019734aec062f596b02a019609956194b862f59435938d92c1921991b9917c2a00aec0fea1911d9099027990158f6d8ee9209d76d18e8871f58e298da58d20fea009318cc18c618bdd8b7d8af98a09896188dc09300e8987c98721869d85f40e89854d84a4fb7cfb7d09bd22e91e14ff602e2183fcff618378aec11e1582f462f4aec135b4fea0f92535b5822981a5209d8169027905b580e5808 else 0xe8110fea1afb82e218b7d26fe80b2802e7fce3a9e7f4a7ec5500d09a58e29d028fb7c08727e406e4e7dbe7d1408d12e591e1509a67cb67c31e6f24b65d7e4f2d27bad2d767b04fd5c08727a8279fe797a78f509a6132508859c5e782a775ceaf276b675ea7566749a712e4302677a427df5f1d4864086738673023e46723671b0ca0908842e22712de9a8782478240871f5f270863a9e6fba6f366e6a3a9e6d9d209e6cf66c4c62f66ba66afe6a56698a68e268802dc19c5e67fc2dc267791e1526fc117e66f41d4e667265ee6546649e63ae62e2625de51e61b6613260642e225f9a5ecd1f7de2ae5e265d7ddd625cd40c025c2c65652e59db0a5b625a5a5aba5a59f6fa59d4ff602e22592ddcde58aa142c2dc25801dcde57a1d029209d1f7c0c02571e5699764d687a5616559254e9998e546653e1209c08d07825dd61e51e5316524a51a250f841de5009fc464f61dd61dcde4eba4e364dd4ff624d2d209d1f7e03064caa4c4a4bc64b652d764abe4a5e49b6495648d1ddc1e51d26fdbe64ff623a9d2e5a482a4780fea00c00117c907a46da46558b7e45ae4529dcdddcde44a5be664445088643e462f643863cf582f6430062f6427e41d5f5f2410a40863f723eee3e463d79304582f4aec23cf63c723a9caec062f462f582f582f63a9e3bca3afc62f63a9d1e151e15149c62f51e14aec239f462f51e16399638ee386a37e6378636b930451e151e14aec0aec11e151e16365a35b0fb7d1e1415cceaf10616352e34a80cc0b3ea33de3312328e3209eaf9ea2e31a9dd622fd5f8607d12310109462586303509440fb62fd62f2e2e862dde2d7d08e508e59c5e2cf9e6f22c7508e4fb7e2bf226b22b4a25262aa229d6292e288627962735e6f1094626b22585094508e5e6f22586252626b0fb7d08e509bd9c5d09bd094508e5209d08e5917e25e625862525be65be640cc00cc2247d09bd09be23d49a5e235222aa2224027c027e217e20d4fb7c5215b07a20081d4e1f6178e21edcb0061e5a1db21d2e1caa1c021b5909461af926fc27cd209d209e1a993bcd2d74ff621a1533e00870fb7d09bdce61e51de6f219901d4e18e8276c276e17fa172e1685d5b2160215351e1526fcff62148e142e13851f7d158011dd764d75205276132526fc62f582f508e5dbb212592e58ff6211fa115210aa0f960ec92e58ddb924d60e20111e0d7a0cd0142a0c71209d9a100c0203060bca0afe0a552e59fb9e09ae090607f207252e5a06c524d605f909a6059a05160515e51e049203ea036603060281be65bd22002862f601fd8c611e140c01149c907a015408718b7e00ae00298e2815cc5f640c01ffa5ff210945fe79fdd1dd605f65fd4c0fb5fca4ff61fc45fb9dd028ff61fb18c0c1d149e51c0cc00361e2ac5f6509bdbe64027dfa71e6f1be65f9c9f92))) else (if j<20 then (if j<18 then 0x2060a0081033000408182802020c140e0186c70084000a80430800c1c1854014c07080b07040b0280c30280c021b1c040190080a018383000140802100809058609204a008202408148008030c02040186094000c39000806180406101698090788150785200304020481030702421002c1218258e102c1210602e111c02000488050000c16208008060c16020802042003c400814120a1002040102840782806183c060a0c0a0303060900018082004081807880f0a82c30502c2048181c180c12102c0d200c1606100144100b58e06101e180306030b8183058800c18140410280c100812800306050085c30182c51200e50101883806201a50200202441a08004182c0c04340805560280674340a0a018102a21a00410102a02300801300140422b0d0020c06ad0105440181404151006a056808401ab54002100610085b28a380c4598278e03012b4601838216824061aa08e2d0188010480c3000100387100205048602020c42025ce68100508b10104015a0c414021416150b8e01020804638040820102004030804010240b201004091001440800e5020100a010002440801800051004099401040806406201001470286041a06039a4a02104a0294082681d1c41340e580204ad006a81804090a81006a018580900f1c04a0180c011051c407024021eb00c4700880500880121aa02a200488ac00c801222b24001048809040c09080004188404028081c183c06020e620207060a1a00c30282c1c03101c030816200187c700808072014508001060403040203040f00810122038084003082000812580214060101062d01828301cb40218081610542e161c16200c060200c8040482c21000c2140d00c0210041514025002ca30f340d0e040083c4c3804140b018a0a048440030543008082a180d5a010c04a00086150200980230008090c08c0030601000243030002a091006020306060100c34380c0c1824060f0308060104020d041a0804050204030781020203c20209c0a183c08050c8e0408040402860a0284040104060081430100008181002102812154380450082820b8042048381401101c0b08060108040108020408200402860b0204042381430180008182400040c0a0a080c04080605080404082e0608060a081e010814030820010850020a4028010620140083500a004180d5a020c06020806a00106010104090700435000404180404b10003c50871c140109bd224d2dbe66138691ce91487826907c0cc28fb28e4862f68f2e5a5908e68ece5a5906168e4951768dc5088625258b7ddd609a5d09458b7c782478258b7c08728d1e8c5062f68bf14f051f7c782509463a9d2e5a8b4a44a68a7d1be28a1e890a44a68886879686ee8646859d1e168518190a849684128369d02908863a9e82e40c009a5e826123a91e1681d else (if j<19 then 0x48803c001412203d00030282456400b0005048bc8022000a09141603081c05030604500142022800a04080820080240c0414400a01810407017100910400f02061a084800a2000060504880902018304854061b2000090200c50480c08189c1402078105008141548100004a40244a40040004048a020804090285430803c0a03020a010283c3940242080028b2808000080f028c1004816000f140c050a861004a000c200480090c16030700440303816182c0c010708020210016202c08010c04062002c4200182e183c0c150c060f0900060b100400a001228000a030c800501861004a000220400a010c0204400244d381406182402030c0c03082b4880024404e00061e9c0205c000c50481700031012054000c404800061d500215800245018182058241e01100605008241e28000a090208010484000280806201002020c1206008144100144e04070a0a04804080e14000400824404c000618240d0000880404814308024080e100c01081c03010606080103100181c18801e010c40090086050082430a83c0218380c150c1c060b5005c600012280a00040fe604c60080028080c040c08400500c08200008030d000308040f020609018081e061408060102440100c1e041008020a86680481030100c23a00c2000080618400a020208000282c122028060508080b0181430801406181820102c08060c0a030812200186090200c301018400410040303010401b1c0c185691870c03870306c71000c36380c09201012c70086090331c0220100a020c05480506020202830261c2058100a182c0a150c080f8002c4028280818101e050d8e0f0206c70281030000816041012030283c4028081604100a042a04044383c060b020b870205870181480221c80040c1204080041e280816040c02050a8084008001605101e0405060a02040a0005c080e14080a0486040705730111c200f020c400291c080e141201078606a00404a00400a20000a1505881001c208020100b0007880f02c001c205600170c0c0e088006070601010143070142028241c18280c0e0c2a06080c02021001c290004010c160f08800f080209078603030241e2024020407880e050050005010c1500e1c0c20001410180a0a0c0209638144030058e0510120600b1c0a28241e010c1c04030084638041e182c0c0e008806238041c200c14010c800300862c048183048000c0e10020608020f0814090206800303830200c20000c2048082008241c182802150c1201080c0a0a8005020404200240218001e0a0c020a0203c4800140809101c010486060700c1220081210041c090c120e081201018104048280218400c010208090700c30480c20581012182c08050480c50b80c204804141824141008060102080201804142010020a04880400808142180020a0c0601 else 0x8a02188b40a101402200812049406ac008800a20a008102450ad0c04010aab412280a40040c12020186039404000181430200c021ca000100640040c0820080615008605500409022a03502a008182402a802080200a8008a8048cb4008114022d004010202540300802a00488a801024300aa008180568040e50200180440480650a0102a0200a801228115a010c04a056810020918040300a815a091802ad0128040081162a010040158811400918040a00a8162091802a05880840a8b02960b02960094009138e0200854122a8008010c02a002060e022803010054004048a0302ca030700c0818280b340c160900060900040200c8012204012151c04200c12010188040300840180802200c300300860200c8030080a40180812060c200610060204804002008120190080900c8004251c12200c1347080d470486011051c3010040a09030a0b0488030c00420480640180413200c04470a8e0623860103080300c00223838401880100824001ab002100600030c0200050728008143048048006100c01020004008b406183d6210400a02008802080040820408004008805070102078142018142a0e0c060108014408014060e12620a1c1c05018800020141c201440100c1c040789280703c40202c02030c020201860a0300c02202a50102800030288020580430101802182c0a171c2a020c14000306311684030801420300002ad1004090006150c0615200610188440030440940803200100409008a200c01030c08008011030010202c405810300110312d0086060004050a80435682c259820201ab41420141614a04001028900020043050044018a019002c20480440180816a00089870001430282101004040085430202020080c3010042b2010060e1c02060c0601050144c381440181802800c1401102a0400aa0121aa014000580c5000182a1aa0140104881554042d0184090301002261c0415048045c3828020910018708012808020a0286020500406261c040a008987010041400140401050004030041400100b20080200018144002b420300002051016010206010202c0c20042a090f0e020480c40a82420502404182806150c14400a8787008283798042008200140210000210140c100406040c06015606ac008001220055810000c100d5a106008010c30010201840c01808011030010306060200435680c2010055a031002a0020244012800209118004098006080215081203010600040d8708000203060001052001040b030587040406018244030267468401e20380a030d8e0a078104008141418280a030c0c150b100902841002808138840091401841004838062024060f0c0c0e0c07000180430081804180c1c0b0e000b08030053860600c014e202c1c180f4e09036004538240c80028a0104c000c20040b000)) else (if j<21 then 0xa0a6380c02200a0010080c0005080a03100304a00080e101c0100014404808060e028a020302430782808180400040808090a8043058800218000a010c04030280008281412010a8810020447078803050040c18258e200c020204860b0004400282440202e80110006100c02090c16000102402281414092008061000408206016090c3004080005080c010206c7048042a200008010c2009008544188b40406000a02188b4200f158e020480400280800060c3008080c01000947100410048040020080a060c0005030602008001220080215048801028543000080809008a02008242a20540a102c1000102018002030142100140c18800a030e4003080947081401018b44140142018d00a100c00010a8144020402008540aa810142000860a0188002200c40010c5a04940601000125020194011c433280c0c6d08000494060036aa03008101f20102000188b6502808000594082801040da059a0c3401040e205940c1502aa030a81568180407280c0818080c0116860405ab450185402100415280e6920082a0e080b20340600569a0301c800a09100d2d048631020b420202c00060c140101861803046800824302018c01818c011a002043008600204063680430c9c42029802019b42009b4201804206d100601029804389b4020a10046d080141c2808e210028045001a0200c8020080020a820300818da2014d012b014090c306d0802ad08c071081cb108040000860330040130041834042d0204011680cd02060032d340920369a030318002180c0231300801989803009806204048a03009803101c4e8183cc00e0c0601031804100143004103003340618078045a061412030286040c1a0300800312d102b680286ad05400a0186a056840a042b2808002d9406a00540015686050484c702040e008240820168e151c0c050c80040802040486400202402200c2aad0c140101810401a80081f1c06090c140156824400ac55a0210200e56810400ab412180c0ca056880200014120614120316814404818207020e56040018cd03072c55a182402045008a0072c4302dcc2010142b98400a180802040c013408000b0814025886010284000081430102806010481060500c02041014a00206020700562ad020247052b5620210040e05060200ac408200814b15008010501406200c02155408a00100c300814061804622d020405000040818b0100a815a1ac414102962131c0c200c0aa80808a8080c20082006080805014801228100a0210024504880201816401a1003200201440d00008051002049001440102416001012000331c4100165018045a10400c2d0c0c05080602168101201140805085a20024a0402ca02032800a10114004082006188610078803010c4080504c806010142000100400188b412040800489a082501002 else (if j<22 then 0x45a40081e0a028a09008000a2008120600081010018082018000400880b048140c20080c000482c5000180a01100588080c02028602008243030800a182402150c1200028609020141420401220028809030041420028c100488006051412040286091001414201016050c0a0b048800c283c0200028245010400c20028a05080240020800a090508010201400202c12010a88200802408011401480202440283c2078380818400a00640801538103008100006119015082000028609025203080101c18540a090e90010a82440480400184002000c0406000400a28400009028085048000a10101e0102c00403000140900814607aa00a09102009028004800180a184080100400046a08020002430340020100c02182c021008160003080105840b0180880210016101800040c060e0283c408018000910d8800283c48000c0a1824000203080a6401430801500184100169f00101012152100050e00c80287000280c122018021502400508016001d2020030001416061c0d000287480289c12202c12030701050301500182802090e900a000144a400c0205400a0540041007014062016001028000b030900008143938240a180012102816100181450103c2048400a0f100a00020620080143010400604048a0a048042005140600008606018103048142028041327104e09070040a28164e10240205938809008124e20244e01028820008573538143b98154e1c9c0af30de60500c9c4b9828020512e61003028022c9c0a7304880002dcc122028120e008000a309c0a10000a0e0c1401048000a28141c10001c10241e05030809100400a240150040c30f3800104803cc0818080c4002080b04804002028120500010501004000510041002860b0280430c8000a06118e100286040100c3100080c041016200200840202c20c81426380c021813a6200c04010051c40102c0c01100146010180204028ac7010100a20100c050c0220030100428180a006408006404010001190200800100800090284050780c2010100a06100c000280840102c0c0e000168e38081606026505008540954102001798104008100ac01080050802020202c4aa0068004010a01a001004200008050088010001408202c1e01020000b471c1601000100a28041c103c0215020145340102000101c183802040c040e00810400014a81814801041e6040c160002066c01a000a2008000b0488010282c3000100a190016090c0200078144080000a01100c05008610008540820680a10400205070802000143008000a1710040b050044000100a1011000b0486100406c7080cc7080215025204080180ac8100ac808140102840405008202e1c20800c000f102006008108005180240020144200140204100240028615030040821000a010c060a04804401018000b048 else 0xa02048804010243010180a00058a0204818020a14200102078d0184014680c3018141c18080c100208020301400171500040a0004048284010000a10048a1a400402004461a05048407c4015001802230dc402404331c0a090a88038681800202a220b0008040081430c00408180700090c0380020244030400a180009480c16030c06a7048180500143005082000030605c0040902e0030481500180400020c0380010601c001004229c0c10000b480d4e01000602048040a269c0b800d4e0540060202e003010150018082009028185014000203020a02030260020080c0104c0050580a00182c1201014005a404012000282c02380600050c0a020b81812282c00050c0205400727048040a25200c0002a9c50101590181803000201)))))
def g63H7 (j : Nat) : Nat := (if j<1 then 0xc69fc4ce8b80000000000078ed606fc3468640000a14c0000c83e922a058000203a000000000003cc580000001c6d5827b1d4000005e80138000c1f7c6ce4558000d10c00000000000808b040606301ea0000000000000000001e1f80000000838760b402a00bb0001a4184b12976000001fc00018e1000144dc000709bb0bbe574000220500008561040898c316ba539cdd5885000000000000000e261639e4f230a0000000010017970b104000000070af0001a2e800000000000000000000000000000000011190001404c00000000000000000061d7000000024a4f011138200000000000000147940005064000000000000000b0d40000cd5b98f000000000000000933041ce502000000000002c73006cf315a2540000000000020a64fe00000000a72800000002342874c0000000000181dd4d4f9505362c0840000000000000030ffb0eb906946c8c60790b83a5a32cc20800080640000cb3a993000000000004847e0700002ce700000000000288a598e0001e49800000000000000206781a6713a000209a38bf000000000000000c05d41440000000000003fc0005159000000000000000000027bc000000000000000000000081bc00000000000801c235e4fc8000c2a800000000000000026fc0004104e273e4014d7b14a314461c685a40be0000000000051e20001a35042fd0ee419c000000068f8b2704514000213b0001a7740000080000082a400000000000c4be00200000000000000040ec00000000000000000000003c468000000000000006931000000008b7000003e2000000000000000000000000000001212a8c091cb91abe09800000000000e3620f06844501941f40fbd0f9b23ba1884d41948b21a000000000008254849008f000072220000000000003c7a051c03899600000000000783100000000000690f3182e58440f0000708600000007890840600000000000319b22f643480000000000000000004074000000069910000000000060da1226000386e000030c600030648000000000014a900000000000247b295a12396101ced8000a0a702df495800000016634c06e85c0001c778000214fc0dc0000ccd8015439ee6038fdc04b000000020ba589e22fa000000000000000000000010120000e57c4e63184d19400020e2495c9313051c01fd1645051476800021e6f3f4c461cbf59d07278000147528700001e3f7c2bb186b1c4000000000000000000000000000000000000021690000000000052020001e65105ca81d52c6000186d8000000107c000039c0e10e000000000000000000148d8000000023c80eaa089d310e1e30f684a000d238dc0109d2000009081823a860114004a508695803006638a03a00040002405467014a100000088e45480300c0c010003040008423114680884000803 else 0x18126861800022840000000619d2146000000001b400016330c79a93f23ec85180001059e2ee0002c47d0a5c39a000207d0000a12c00000000000e01e0003c0080000000a02400000001354000188f8000000005c6c90b072d29600000000000000004240000000000083c141980000000a8034280000715105ae8ecd87903e800014333140c0ac0000000716ab3b8000000058030001445c0000000000064cc8880000000000000000000e1d1068d0d16805315a00000000132000000028f90008000000030ca8000502e000286b11080250000280c888c000021568e2919c503524380006943e2f600018db00007372000103468d0000020d64707160000065f1c968000000000000001105d24a00000000000439000000000000000081b40000000217922c3cdd992cf1160000000000000000001ccd00000000000000031290000000000051b02378a3d2081b884f3fb87bb8de98970000000144f90b10001660c0d2d0d91240c7ac00030c5e2a7202800019b70001e7d4c93d05e728226e000020f50001e1390748000e128c0a8ce108df0000a61400051e8b076000000040a10000e4d400000005358000000028c210f6002f826800073c3e01800000000000000000000000000000000028aa009800000000000d27a0000000000000012090000308851de0003063800000000002c4c000000000001c620000d348000000040420000000000038a4000040d800008f72325a5cb824685b000141f08a88999000000014b300000001238d0b6a9160000000043d00008159607000000000000000000000000000000000000000204844800049d1000000000000000f25c00000000000716404fa0ada8b60001268000000000001679cc69e0e4d2f0000000000000000464385700000000a5bc00000750001453400000000000e377c00281690ecc5794c38000f26c0002ce350180000000000041d60000000000071fe000000000001891000000000000000c03e00034ba80000000818400029ae70a40000000000000000000000395700c000000000000a07200028f6783e204401bc000000082fe80404fc0000b1a40000c2c51dfa1f80000417810ae35a000000039230001e6f8000001bb2ca0000000502300000002c23702062ac0003c418000814e00008ec0000000000000000000d3d300f0000313ac1260002c7f19c7105702ce0cf31f30000000000078e50000a5cc0000000000082728bcc85a0000c24b4c10000b2988554000000092d1c5100000000e04a00000005201b2180000000319700000002c8a8000c39200000000000e11c60c384d000000000001c1e80000000c3c4035988a00000000000219f0000000000058670001a5b0000411ac0ca00000000)
def g63D8 (j : Nat) : Nat := (if j<15 then (if j<7 then (if j<3 then (if j<1 then 0x2fb38c41086ed6208210bece2104213f5cb654433f39eca8867d73d9510cfce5b2a219f5cb654427eb96c6886dd75d8d10dbce5b1a21b75cb634427f3b4a6886bf6494d10dbec729a21afd915344377baec4886ed75d8910ddee7b1221bb9cf6244376b9ec4886ec73d8910ddca7b1221bb54f6244377298c4886ed53189109fced29221afd92524436fb1ca4886ef62949109f8eca9221afd91524436fb1aa4886ef62549109fced992219fd97324435fb2664886df63cc910ddec5992213f9da324433fb2c64886bf648c910ddec5192213f1d9324433fb2a64886bf644c910ddec4992213f9d8324433fb2864886bf640c910dbec619221bbd8832442fb38864884fe7694510d7ec928a21b7d8e5144377b14a2886ec62945109fced18a219fd96314435fb2462886ef628c510dd8c518a213f9d8314433fb2862886bf640c510dbec618a21bbd88314437631062884fe7688510cfecb10a21afd92214436fb1c42886dc6388510ddec510a213f9d8214433fb2842886bf6408510bbce610a21775cc214436fb1842886dc6308510ddec410a213f5cb650427f38eca084fe70d94109fee4b28213f5cb640427fb92c8084ff76550109f8ecaa0217ddc554042fa38aa8084fd72d8c109fce3b18213f9c3630436fb1cc6084ff7258c10afaea318216f5d0630436eb18c6085ee7218c10bdae4318213f9da530427ebb4a6086dd6394c109fce3b1021bd9c7620427f386c4086fa70d88109faed31021bbd8a6204377b92c40857d7518810b7ae831021779cc62042eeb98c4086ed62188109fced290213f5da5204376b14a4084ff76548109f8eca9021bb58952042fc382a4084fe76908109faed21021bb58a420427fbb284084fc7650810ddac4a10217ddc542042fa38a84084fe76cc8109faed99021b758f320427f3b464084fd768c810ddac5190213fdd9320427e3b264086ed624c810beee2990217d1c532042fc38264084fe760c8109faec190217e9c2510427fbb2a2085fa70904109faed988216f5d331043eb98c62085fa708c4109feec98821b758c31042fd38062084fd76c8410ddac5108217e9c2210427fbb242085bf7448410bbce610821775cc2104376b1042085fa70084109fae5300217d9c650042fab8ca0085f6718c010beae3180213f5d830042deba060086dd630c010bece2180217d5c43004376b1440085f67188010beae3100213f9d8200427ebb040086ed6208010bece2100217d5c420042fdbb220087f03144010fe442880212fdd16194a5fba2c3195747155151b6ee2aa483ab58a429074eb226598cdf764c43197ee8b2a4337dcd654867c382ca90cbe76191218feeab1a432fdd1634867c382c690cef764842197ee8b0ca19d586519425fba2c31869d644c830bd2ed904412fdd1610825eba6c5084fb7644010 else (if j<2 then 0xdbec731c413f1c563882deba0c7106dd6318e209fced29c413f5da53882f6b94a7105f87054a20bf0e0a1441b758f32882fd38665105f8704ca20b7ae9b0c41bdd86618837ab08c3104fe76946209faed28c413fdd9518827e3b2a3105ef72546209fced20c413f5da418827fbb283104fc7650620bdee4a0c413f9db318827ebb663105bd74cc620bdae598c413f9da318827ebb463104ff764c6209f8ec98c417bdc9318827f3b063104fd760c620decc310c41bd58621882fd38443107e66188620fcac310c41fa9c221883f4b8443105bf7448620decc290c417e1c121882f6bb043105ed7294220bdae5184416f5d0308836eb1861105ed720c220fd6cb90441fa59720883f5b1e41107ea63c8220fd2c790441fa18f20883f529e41107e953c8220fd6c390441fa98720883f4b0e41107e861c8220fd4a390441fa54720883f598e41107ea31c8220fd26390441fa0c7208827f38eca9067e73d9520cfae7b2a419f5cb654833f38eca9067d71d95209fce3b1a413f9da53482fc382a4904fe76cc920cfecb99241b7d8f32482fd386649067f654c920bf0e0992413f9da514827e3b2a2904fe76cc520cfecb98a416f5d3314837a30e62904fe768c520cfecb18a413f1d9314833fb2a62904fe760c520cfeca18a41b7d8c31482f6b9062906f7610c520de8c218a419fd96214837bb0c42906f46188520bf4e110a419fd9521482dfba242906f46148520bf0e090a413f1c5650827e38ac8104ff7655020bdee4aa0413f1c5630827ebb4a6106dd6394c20bdae5298413f5da510837b30ca2106f561944209feeca88417bdc9510837b30aa2105f870544209faed20841bd986410837ab0c82104ff7650420bdee4a0841bd985410827ebb662105bd74cc420dbac7988417b5cb310827ebb462106f6618c420deac3188413fdd931082f7b9262106f6614c420bf0e0988413f5d83108376bb442106ee2198020bdae5280417b5ca300827ebb060105bd740c020dbac6180417b5c8300827fb92cb884ff7258f109faed29e213f5da52c427fbb2a5885f87054b109faed99621b758f32c427ebb465884ff764cb10bf0e0996213f5d832c42fb38865885f5710cb10bf4e128e213fdd951c42deba663885fa708c710dbac618e217e9c031c4376b1443885fa7088710b7ee890e21779cc21c42eeb9843886ed6208710fca4210e217e9c021c427eb96cb084fe70d96109fee4b2c213f5cb648427fb92c9084ff7655210be8e2aa4213f5cb638427fb92c7084fd7694e10bbce731421775ce628427ebb4a5084ff7654a109faed214213fdd942842fa38a85084fd76cca10dbec7994213f5da328427fbb265085f4714ca109faec194213f5da51842ef39843085dd7308610bece3284217d9c630842deba061086dd630c210bece218421bb58a2084 else 0x427ebb643284ff76886509faed10ca13fdd921942dfba243284fd7608650bbae610ca17e9c0219427eb96c6a84fe71d8d509fce3b12a13f9da3254377b1464a84fc764c950ddec4992a13f5cb615427eb90c2a84fe768c5509f8ec98aa13f9db215427f3b442a84fc7688550ddec510aa13f1d921542dfba242a84fe7608550bbae610aa1bbd8821542fd38042a84fd72d96409fce3b2c81775cc21902fd38043204fd72d95409fce3b2a816fdcd545027eb96c6a04fe71d8d40dbaebb1a81b79cb635036eb96c6a06de71d8d40dbae3b1a81af553625027f38ec4a04fe7694940dbec7292813f1d9525039eaa2a4a06df63549409fced192813f1d932503cea1a64a04fd72d8540d7aa830a81af50c615027eb90c2a04fe7694540dbec728a813f1d9515039eaa2a2a06df63545409fced18a813f1d9315027f3b642a06df63c8540db8c790a81bd187215027f3b442a04fc7688540dbec710a81b718e2150377b1442a04fc7648540dbec690a81b718d215027f3b042a05dd7308540dbec610a81b718c2150377b1042a06f76108540de8c210a817e9c0215027e38ac5984fd72987309fee4b0e613f5db21cc27fbb443984fd7688730ddac510e613fdd921cc2dfba243985f870487309faec10e61775cc21cc376b1043984fd72d96309fce3b2c613fdc9658c27e38acb184fd72d92309fce3b24613fdd9548c27e38ac5184fd7694a309feeca94613f5da428c27fbb285185dd76cca30bbce399461b7595328c2ee38a65184fd7298630b7ee8b0c613fdc9618c36f992c3186dd32586309faed28c613fdd9518c27ebb483184ff7650630bbae518c61775d8318c2eeb9063184fd76c86309feed10c613f5da218c27fbb243185bf74486309faec10c613f5cb654c27f38eca984fe71d89309fced292613f1d9524c27eb96c2984fd72185309fced28a613f1d9514c27f3b642986f461c85309fced10a613f1da214c377b1442984fc7648530b7ee890a613f9d8214c377b1042986f76108530de8c210a613f1c5620c36fbb264185dc714c8309fae5308613fdc9610c36e992c2186dd768c430bbae5188613f5db210c35eb2642185dd73c8430ddac5908613fdda210c27ebb442186bd6488430bbee710861bd986210c37ab0c42184ff7648430b7ee890861af591210c2efb9a42186ed6248430decc2908617e1c1210c27ebb042186bd6408430bbae6108613f1c565c827e38ac7906df7558f20dbee2b1e41b71c563c827ebb4a7906dd6394f209faed28e41b758e51c827fbb2a3906dd6354720bf0e0a8e413f5db31c82deba663906dd63cc7209faed18e413fdd931c82fc38263904fd760c720dbac618e417b5c831c827eb96cb104fe71d96209fce1b2c413f1c5658827f38ec9104fc71592209feecaa4413f1d954882f7b92a9104fe71d8e2)) else (if j<5 then (if j<4 then 0x419fce1b1283afd9062506eeb98c4a0cfe76949419f8eca92833f9da325067e3b264a0cfe7694541d7ecb20a83afd8e415067eb90c0a0ebe41181419f8e0b1663b7dd932cc6ee38a6598cfd7298331dba65306633f5cb658c67f386cb18cff72596319f8e0b2c633f5cb648c67f386c918cff76552319f8e0b14633f5da528c67fbb2a518cfd7690a319feeca1463775db318c76eb166318dde70cc6319fae5304633f5cb654c67f386ca98cff72595319f8e0b2a633fdc9644c67e382c898cfc76551319fce1b12633f9da524c67e3b2a498cfe76909319f8eca1263779db324c6ef38e6498edf654c931bb8e299263775ca314c67eb90c098edf3218131dba6430263b78c4604c67e382c418edd624c431bb8e0988633f5ca600c67e382cb90cfc70593219feecaa6433f1c163c867ebb4a790edd6394f21bdae529e433f5da51c867ebb48390cfd72d96219fce3b2c433f9c3658867e382cb10cfd72d92219fce3b24433f9c3648867e382c910cff76552219f8ecaa4433f9c3638876fb1cc710cfc7058e21afaea31c43b758c638867f3b4a710cfd7694e21beee2a94437d1c552886fbb8a8510df47150a21dbac7994437d9c732886fab8e6510df7714ca21be8e2994437b5ca518867fbb2a310ded72906219feeca0c436f5d3318876fb1e6310ded728c621fae6318c43b758c31886f6b906310ded76c8621bdce190c435f5d7608877db04c110ddf7358221bb8e6b0443be580608867f386ca90cff72595219f8e0b2a433f9c3644875fb2ec890ebd75d9121d7ce7b2243af5cf644875eb96c890ebe70d9121d7ae1b22433fdc9644867e382c890ebf6519121d7ec4322433f1d9544875fb26c690cfe70d8d219fee4b1a433f1c1634875fb20c690cfe7694d21d7ec929a437b5ca534875fb22a690ebf6454921be8e2a92437d1c5424867f3b66490ebf64cc921dbec7992437d9c7324875fb226490df4714c9219fced28a43afd92514867f3b48290cfe768c521d7ec918a433f9d8314875fb206290ebf6488521d7ec9b0243afd90604875e320c090eee21181219f8e0b28433f1c1640867fbb2a810cfc7058c21dbeeab1843b7551630876e38ac610edf7058c21db8e0b18433f5da530876eb1ca610edd6394421bdae5288433fdd9510876eb1aa210edd6390421bdae5208433fdd9410876eb1a8210cfd76cc421b7ae998843b758f31086f6b946210cff764c4219faec18843b758c31086f6b906210fe43148421bd8e0908433fdc9649427e38ac92857c71552509fee4b1ca13f1c563942eeb9cc52867d5458a509f8e2b14a15f5d252942bf38ca5284fd7690a509feeca14a1cf551429427ebb465284ff764ca509fae530ca16fdd1619433eaa2c3284ff7258650afae928ca13f5da419439eaa483284ff76506509faed18ca13fdd9319 else 0x437eb1842087f73108410dfa6530021df59650042feb9ca0086ff6394010dfac7280217f5ca500437fb14a0086fd6294010efca5280217f5da30042ffbac60085fd758c010dfecb18021bf59630043ef31c60087dd638c010bfae518021bfd8a300437eb1460087df328c010fba65180217f5d830043eeb1860085fd720c010fba64180217f5da20042ffbac40085fd7588010dfecb10021bf59620042ffb9c40085fd7388010dfec710021bf58e20043f731440087ed6288010bfaec100217f5d420042feb9840086ff6308010dfac610021fb58820043fc18040086fd6584010dfac708021bf58a10043fd28420087fa3084010ff44108021fe59610043fcaa420087f96384010ff2c508021fe50a10043fc99420087f96544010ff2c688021fe58910043fc99220084fd72d8d549fce3b1aa93f9c3635527f38ec4aa4fe70d8954bbae6312a93f5cb615527f386c2aa4fd72185549fce030aa93f5c8605527f388c0aa4fc7158a539f8e0b14a73f5ca6194e7f384c329cff72586539f8e0b0ca73f5ca6094e7f38cc129cfc7158a439f8e0b14873f5ca6190e7f384c321cff72586439f8e0b0c873f5ca6090e7f38cc121cff72595439f8e2b2a873f1c16550e7e38ac9294fc70592529f8e2b1ca53f1c16394a7f384c3294fc70586529fce3304a53f9c76454a7f386c8a94fe71d8d529fce1b1aa59f5536154a7f386c2a94fe7018552cfaa8302a53f9c46054a7e38acb214fc70596429f8e2b1c853f1c16390a7f384c3214fc70586429fce3304853f9c76550a7f386caa14ff72595429f8e2b2a853f1c16550a7f38ec6a14fe70d8d42e7aa8a92853f9c36150b5eaa0c2a14fe70185429fce2302853f9c261cca7e382c3994fe71983329f8e2b2c653f1c1658ca7fbb2a9194fe70986329f8e0b0c653f9c6608ca7f38eca994fe70d95329f8e2b2a653f1c1654ca7e38ac8994fc70591329f8ecaa265779da534caeeb8ca6995de7094d329fce1b0a653f9c0614ca7f388c0994fe70984329f8e0b08653f9c6600ca7fb92c928cfc70592519fee4b1ca33f1c1639467e382c528cfd7690a519feeca14a33f5da3294776b146528cff764ca51ddac4994a33f5ca609467eb96c8a8cfe70d9151af8e2aa2a33f5cb635467f386c6a8e7d54d89519fce1b12a3775cc625467f3b484a8cfc7650951e7aa8a12a33f9da325467e3b264a8d7d7494551cfaa8302a33f5c8605473f288c0a8cfd72d96419fce3b2c833f9c3659067fb92cb20cfc7059641b7ee6aa4836f1c1549067fb92c720cfc7058e41d7aa8b14833f1c1629067ebb4a520cff7654a41e7aa8a94836f5d642906deb9c8520dbe7090a419faed194833fdd932907cea1a6520cff7654641e7aa8a8c833f5ca609067eb96caa0cfe70d95419fee4b2a833f1c1655067eb96c6a0cfe70d8d) else (if j<6 then 0x910bfaea99221bfd9532443ef29a64887dd534c910dfec518a217f5c8314437fb1c42885fd7308510dfec610a217f5cf65042feb96ca085ff7459410bfee6b28217fdc965042febaec8085fd73d9010bfae5b20217fdd954042febb2a80877d6555010f7ac8aa0217fdcd54042ffb92a8085fd75d8c10dfacbb18217f5cb63042feb94c6085ff7558c10dfecab1821bf59563042ffba2c6086ff6458c10dfac8b18217fdc9630437e082c6085fd7218c10bfaed29821f758e53042feb94a6085fe7094c10bfaeca9821df59553043eeb1aa6085fd7690c10fbac7218217f5ca43042febb286085fd7550c10f7ac8a1821f758d43042febaec4086fd65d8810bfae7b1021bf58f620437eaa6c4085fd7598810bfae9310217f5ce620437fb1cc4086fe6398810dfac731021bf18e62042ffbaac4086ff6558810dfacab10217fdd1620437fb22c4086fd6458810bfee6b1021bfd8d620437eb1ac4086fd5458810df8e2b1021bf1c1620437e082c4085fd7518810bfae631021bf98c620437eb18c4085fd7694810bfae9290217f5ce520437fb1ca4086fd6394810fdac5290217f9c252042ffbb2a4085fd7654810efacaa90217fdd152043beaa2a4085ff7354810dfec6a9021bf58d52043f7312a4087ed6254810bf8e0a90217f5da42042febac84085fd7390810fdac5210217fdd942042febb284085ff7550810bfaeaa1021ef59142043deaa284085ff7350810fdcc4a1021fb58942042febb664087dd63cc810bfce1990217f5da32042febac64085fd748c810bfae719021fb58a32042ff38464085ff764c810dfeec990217f5d9320437e3b264085ff754c810bfaea99021bfd95320437eb2a64085ff744c810bfae899021bfd91320437eb2264087de634c810fbac699021f794d32043eea9a64087de434c810fba8699021fb98932043f6b1264087f7714c810fe8e299021fedc132042fe38264087f8704c810bfaec190217f9c032042feb9ca2086fd6394410bfae528821bf58a51042ffbb2a2085ff7454410efaa8a88217fdcd510437fb1aa2086fd6354410bfee4a8821bfd89510437eb12a2085fd7590410f7aa9208217f5ce41043dea1c82085fd7290410dfac520821ef90a410437eb1282085fd76cc410bfae598821f74cb31042febac62086fd658c410bfae518821bf58a31042ffbb262085ff754c410dfeca98821bf59531042ffba262086ff644c410dfac8988217fdc9310437fb1262086fd624c410fbe6498821f74c931042feb9062085fd76c8410bfaeb908217f5d321042feb9e42086ff63c8410dfac790821fd0c721042febac42086fd6588410bfae710821bf58e21042ffbb242085ff7548410dfeca90821bf59521042ffba242086ff6448410dfac8908217fdcd210437fb1a42086fd6348410bfaea108217f5cc21 else 0x1482febac62906ff658c520bfae718a41bf1d931482ffbaa62905fd754c520dfeca98a41f7cc931483ee99262906fc614c520df8c290a417fdcd54082fe38aa8105fe7194c20bfce1298417f9c6430837eaa4c2106fe5398420dfaa730841bf90e610837ea1cc2106fd5458420dfac7288417fdcd510837eb1aa2105fc7054420bfae7208417fdcd41082ff38662106fd658c420dfac9188417f9c2310837eb2262105fc704c420bfce2188417f9c031083f6aa442107ee5388420fdaa710841fb90e21083f6a1c42106fe5198020dfaa330041bf8c6600837e98cc0105fd7394020dfac7280417f9c6500837f30ca0106fd6194020fdc4328041bf59630082ff38c60106fe618c020dfac318041f78c630083ee18c60107ee218c020bfce218041bf98430083ef18860107ee210c020bfae529e217f5ce52c437eb1ca5885ff7354b10dfac6a96217f5d632c42feb9c65886ff764cb10bfeea996217f5d532c437eb2a65887de534cb10fbaa699621fe1c132c42feb9ca3886fd6394710bfae528e21bf58a51c42ffb9aa3886fd6354710bfee4a8e21bf58951c42feb9663887dd32cc710bfaeb18e21bf59631c42feb9463886fd628c710feaa318e217fdd531c437eb2a63885ff724c710dfac498e21f7cc931c43ee99263887f6514c710bfae418e217f5d721c42feb9e43886fd63c8710bfaeb10e21bf59621c42feb9c43886fd6388710feaa310e21fd4c621c42ffbaa43886fd6548710bfee690e21bf58d21c43fb28a43887f63148710bfaea10e217f5cc21c437eb1843887bd6455210bfee6aa4217fdc954842feb94c7085fd7294e10bfce129c217f5ca43842febaa87086fd54d8a10bfae731421bf55162842feba4a5085fd7394a10dfac7294217f9c252843beaa2a5086fd6354a10bfae7214217fdd542842febaa85087bd5450a10bfee6a14217f9c332842feba465085fe708ca10dfeec99421bf1d932842ffbaa65085fd754ca10dfeca99421bf59532842ffba265085fd744ca10dfec899421bf59132843ef29a65087dd534ca10fbc8699421f750d32843fbb8a65087f4714ca10bf8e0994217f9c032843deaa483085fd720c610bfae610c21bf5d6608437f39cc1086fe5398210dfaa730421bf9ca608437f294c1086fd5298210dfe6530421bf8ca608437e194c1085fd7394210dfec728421bf58e50842feb94a1086ff6294210dfac528421df94a50842ffbac61085fd758c210dfecb18421bf59630842feb9461086ff628c210dfac518421f7cca30843ee99461085fd720c210fba64184217fdd620842febac41086ff6588210dfacb104217fdce20842feb9c41086ff6388210dfac710421fe94220842feb9841086fd6308210ff265884217f5ca53442feb9ca4886ff6394910dfec6a92217f5ce324437e3b264885ff754c))) else (if j<11 then (if j<9 then (if j<8 then 0x4530df8c2a8a617f5d7214c37e30e42985fd7588530dfecb10a617f5ca214c37e3b242985ff7548530bfaea90a61bfd95214c3dfba242986fc6148530bfaea10a61bfdc5620c37e38ac4186fc7058830fbee299061f71c5320c3ee38264185fe70c8430bfce1108617f1c1210c2ff38042186ff2198030dfc4330061bf486600c37e10cc0186fe5398720dfaa730e41bf58e51c82ffb9aa3906fd6354720dfacb18e417f9c765882feb8ecb107bd6455220bfee6aa4417fdc554882fe38aa9105fe71d8e20bfae3b1c417f9c663882feb8cc7105fe7118e20bfae231c417f9c653882feb8ca7105fe7094e20bfce321c417f5c643882febaa87105ff7154a20bf8e2a94417f1c152882ff38e65105fd71cca20bfce1994417fdc532882fe38a65105fc704ca20bfaeb30c41bfd9661882feb9cc3106ff6398620df8c730c41bfd86618837ebacc3106fd5498620dfce730c41bf5ce618837f29cc3106fd5398620dfc8730c41bf50e618837ea94c3106ff3298620dfa6530c417fdd5618837fb2ac3105ff7358620dfec6b0c41bf551618837e992c3106fd6118620bfae928c417f5ce518837fb1ca3106fd6394620bfce128c41bfdd9518837e3b2a3105ff7454620efaa8a8c417fdcd518837fb1aa3106fd6354620fdee4a8c41fb1c9518837f30aa31077e5154620bf8e0a8c417fdd641882febac83107bd6490620f7aa920c417f5ce41883dea1c83105ff7550620bfaeaa0c417fdcd41883df20a83106fe61cc620bfce198c417fdd631882febac63106ff658c620dfacb18c417fdd231882feba463106ff648c620dfac918c41f7cc631882ff38463106ff764c620df8ec98c417fdd531882febaa63106ff654c620dfaca98c417fdd131882feba263106ff644c620dfac898c41fbdc931883f639263107df324c620fba6498c41bf98531883ef18a63105fc704c620fba6218c417f9c031882ff38443107ed5488620fdac310c41fb54621883f698c43106fe6148620bf8e090c41fbd9421883f6aa043107ef6308620fd8c610c41fb94c21883f6a9843107ee4308620fda8610c41fbd8421883f6a8843107ef3108620fda6210c417f5ce508837fb1ca1106fd6394220bfce3284417f5c6508837f30ca1106fd6194220efca328441fb88650883f610ca1105ff758c220bfaeb18441bfd96308837eb2c61107df328c220fba65184417f9c630882feb8c61106fe618c220dfac318441f78c630883ee18c61107ee218c220fd843184417f9c430882feb8861106fe610c220fbc6218441fb08430882feb8ca6905ff7154920bfae3992417fdc5324837e996c2906fd7518520dfce630a41bf5cc614837f298c2906fd5318520dfaa430a41bfcc8614837e990c2905fd7394520dfec728a41bf1d951482ffb9aa2906ff6354520df8c2a8a41bf1873 else 0x61542feb9462a86ff628c550df8ec98aa17fdc9315437fb1262a87dd324c550df8c298aa17f5cf215437fb1e42a86fc61c8550bfae710aa1bfd8e21542feb9442a86fc7648550f7ee890aa17fdcd21542feb9a42a86ff6348550df8c290aa17f5cc215437fb1842a85fd7194a40bfee2a94817f5c6329037fb2a65205ff714ca40f7a6520c81bfd9631902feb9463206ff654c640bfee498c81ef905319037fb2c43205fd7288640df8ec90c81bfd9521903dfba243207be4148640bfae3292817fdc552502feb8c64a06ff654c940f7aa8992817fdc5325037e996c2a06fd7518540dfae630a81bf54c615037f390c2a06fd7218540dfca430a81bf548615037f190c2a06fd3218540df8c2a8a81bfd9631503deaa462a05fd728c540dfec518a81bfd9531503deaa262a05ff724c540dfec498a81bf185315037fb1e42a06fc61c8540dfecb10a81ef552215037fb1c42a07bd4388540bfae510a81bf1d9215037fb2a42a07bf7448540f7aa890a81bfd8d21503dea1a42a06fc6148540dfec610a817fdc9658c2ffb8acb185fc7159630bfee4aa4617fdc5548c2fe38aa9185fe7198a30bfae3314617fdc5628c2fe38ac5186fd5458a30dfee2b1461bf1c5628c2feba4a5185fe7194a30bfae3294617f9c2528c2ffba2a51877d5454a30bfee2a94617f1c5528c2fe382a5185fd7590a30bfce3214617f5c6428c2ffbaa85185fd7550a30f7aa8a14617fdc5428c2fe38a85187dd524ca30bfae530c61bf552618c37f394c3186fd7298630dfca530c61bf54a618c37f214c3186fd4298630bfee4b0c61bf551618c37ea12c3185fd7494630bfae528c61bf58a518c3ee994a3185fe7094630dfeeca8c61bf1d9518c2ffba2a31877d5454630fbee6a8c617fdc9518c37eb12a3187dd3254630dfcc2a8c61df945518c2fe382a3185ff7590630bfaeb20c61ef552418c2feb9483186fd6290630f7c8520c617fdd5418c2febaa83185ff7250630dfac4a0c61ef905418c3ef29463187dd528c630fbaa318c617f5d7218c2feba643186fe61c8630fbc6390c61f70c7218c2ff38643185ff7588630bfaeb10c61bfd96218c37eb2c43185ff7488630bfae910c61bfd92218c37eb2443187df3288630fba6510c61fbc86218c2ff38443186ff7648630df8ec90c617fdd5218c2febaa43186ff6548630dfaca90c617fdd1218c3dfba243185fd7448630f78e890c61bfd91218c37eb2243187df7348630fb8e690c61f7cc9218c3ee99243186fe6148630fbc6290c61f70c5218c3f710a43185fc7048630bfaea10c617f5d0218c3f690843185fe7008630efca528461f74ca508c3bf28ca1187de3194230bfae3292617fdc5524c37eba8c2986fe7218530dfae430a61bf948614c37ea90c2985fd7294530dfec528a61bf1d9514c2ffb92a2986ff625) else (if j<10 then 0x98321dfc8330643bf8c660c877e18cc190f7d6555221bfee6aa4437f1c154886ff384c710dfe7094e21bfce121c437f5d5438877eaa2c510dfc7050a21bfce1994437f1c132886ffba2a310f7d5454621bfee6a8c43bfd8d51886fe382a310dfd7590621f7aa920c437f5ce41887dea1c8310dfe70cc621bfaeb18c43bf59631886ffba26310eff644c621bf8e098c43fb553218877eaa4c110efe5398221dfaa730443bf90e608877ea1cc110efd4298221dfe6530443bf4ca60886ffb9ac110fbf75d9121f7ee1b2243ef1c364486ff3b2a890dfc7655121f7ec8aa2437fdcd54486fe38aa890dfc7055121bfce031a437f9c253486ff3848690dfd7550d21bf8e2a12437f1c142486ff3866490dfc714c921bf8e0992437fdd641487deaa48290dfe700c521fdaa910a437f5d7604877fb2ec090dfd73d8121dfec7b02437f5d4604877fb28c090dfd7418121dfec8302437f5cc604877fb18c090efc6318121dfeea30243bf5d4604877fba0c090efd7418121dfaa830243bfdcc604877f398c090efd7318121df8e630243bf94c604877ea98c090efe4318121dfa8630243bfdc8604877ea90c090efd4218121dfe6430243bf4c8604877f288c090efe4118121dfc6230243bf0c4604877f108c090dff7355021bf8e0aa0437f9c253086ff3848610efd5498421dfac7288437fdcd510877eb1aa210dfc7054421bfae7208437f9c3310877eb2c6210efd644c421bf8e098843fb551210877fbacc010efd5498021dfee730043bf1ce600877f29cc010efd5398021dfc8730043bf50e600877ea8cc010eff3198021dfa63300437f9c662942feb8cc5285fe7190a50bfae3214a17fdc542942fe38a85285fe718ca50bfae3194a17f9c2329437fbb265286fc764ca50efeea994a1bf59132943beaa265285ff714ca50bf8e2994a17f1c132942feb94c3286fd4398650dfce530ca1bf5ca619437f214c3286fd4298650dfc6530ca1bf4ca61942ffb92c3286fd4258650dfa64b0ca1df4ca519437eb24632877d548c650bfae518ca1bf58a31943bf29463285fe708c650dfeec98ca1bf1d931943bfbaa63286fd644c650efaa898ca17fdc9319437eb12632877e524c650fba6498ca1bf98531943bf28a63287de314c650bf8e098ca17f5cf219437eb1e43286fe61c8650bfce190ca1df5d6219437eb24432877d5488650bfee710ca17f5ce219437eb1c43285fd7288650fde4310ca17f9c2219437fbb243286fc7648650efeea90ca1efdd121943de3a243286fd6448650efaa890ca17fdcd21942feb9a43286fd6348650dfcc290ca1df94521943f710a43285fc7048650bfae610ca1bf58c21942ff38843287ed2108650bfce010ca17f5c6325437e3b264a85ff714c950dfa65b0aa1bf5cc615437f390c2a86fd7218550dfc6430aa1bf4c8 else 0x614cb7eba8c2996fd5418532dfaa430a65bf508614cafebaec0996ff65d8132fbca7b02657f9c7604cafeb8ec0996ff61d8132bfaea30265bfd94604cbef298c0995fe7118132bfae230265bfd84604cb7e308c0996ff7518132dfaea30265bfdd0604cb7eba0c0996fd5418132dfaa430265bf508604cb7fb88c0996fe7118132dfae230265bf1c4604cb7fb8cc0196fc7198032bfce1314a37f9c242946fe3828528dfe708ca51dfeec994a3bf1d932947bfbaa6528efd644ca51bf8e0994a3bf50e609477ea14c128efd3298251dfec7b12a37f5cc625477fb18c4a8dfe7018951bfce1212a37f1c542546fe38284a8dfe708c951dfeec992a37f9d932546fe3b264a8efc764c951dfec8992a3df55132546fe38a64a8dfc704c951efa6528aa37f5cf605477fb1ec0a8dfd72d8151dfec5b02a3bfd9060546feb98c0a8eff6318151bfae4302a3bfd88605477e310c0a8eff7418151dfae8302a3bfdcc605477eb98c0a8efd4318151dfee4302a3bf9c8605477eb90c0a8efc7218151dfc84302a3bf508605477f190c0a8efd3218151bfce1314837f9c252906fe382a520dfe708ca41dfeca99483bf59532907deaa26520dfc704ca41bf8e0a8c83bf54e609077f294c120efd5298241dfc6530483bf4ca60906ff384a4a0dfe708c941dfeca99283bf59532506fe38264a0fbd3290541bfae430283bf5d4605077eb98c0a0efd5318141dfce430283bf5c8605077f290c0a0efd5218141dfc6430283bf4c860507ee38a6598fdf704cb31fb8e099663bfdca60cc77e394c198dff7259631bf8e0b2c637fdc9548c6fe382a918dfe7098a31bf8e0b1463bf551628c77fb82c518efc7058a31bfae9294637f9c2528c6ffba2a518f7d5454a31bf8e0a94637f5d6428c6ff3848518dff7550a31bfaeaa1463ef551428c6fe3828518dff7254631bf8e0a8c63ef552418c7df2148318efd5498231dfca530463bf54a608c77f214c118efd4298231bfee4b04637fdc9544c6fe38aa898dfc7055131dfaa9b12637f9c0624c6feba4a498dfe7094931efaa8a92637f9c2424c6ffbaa8498dfd7550931f7aa8a12637f1c5424c6fe3828498dff7590531f7aa920a63bfd8a414c6febaec098eff65d8131bfae5b0263bfd8b604c7ef996c098dfd7518131dfeca302637f5c8604c77fb10c098efc6218131fbe6430263bfdd4604c77eba8c098eff7418131dfae830263bf550604c77fb90c098efe7218131dfae430263bf1c8604c77f290c098efd5218131dfc8430263bf508604c77f288c098efe4118131df8e2b1063bfdc1620c77e382c418eff7298031df8e5300637fdcd54c86fe38aa990dfc7055321bfce129e437f9c243c86ff3806390eff7598321dfaa930643bfdce60c877e39cc190efe5398321dfaa730643bf90e60c877ea1cc190efe51)) else (if j<13 then (if j<12 then 0x454c10ffacaa1821ff94f62043fea9ec4087fd6598810ffaa931021ff98e62043feb1cc4087fe5398810ffaa731021ff90e62043fea1cc4087ff7558810ffaeab1021ff59562043ffba2c4087fd7458810ffaa8b1021ffdcd62043ff39ac4087fd7358810ff8e6b1021ff98d62043feb1ac4087fe5358810ffaa6b1021ff90d62043fea1ac4087fe7058810ff8e0b1021ff94c62043fea98c4087ff6494810ffac929021ffd8e52043feb1ca4087fd4394810ffec8a9021ff59152043ffb1aa4087fd6354810ffa86a9021ffd8952043feb12a4087fd6590810ffac721021ff54e42043feb2a84087fd6350810ffaa6a1021ff58942043fea9284087ff62cc810ffac599021ffd9632043feb2c64087ff648c810ffac919021ff55232043ffbb264087fc764c810ffeea99021ffd9532043feb2a64087ff644c810ffac899021ff55132043ffb1264087fd624c810ffaa499021ff50932043ffb8a64087fc714c810ff8e099021ff4ca51043feb1aa2087fd6254410ffa84a8821ff4c951043fea9c82087fe5290410ffaa520821ff8ca41043fe99482087fd3250410ffac598821ff94a31043fea9462087fd654c410ffaa898821ff58931043fea1262087fd65c8410ffaa990821ff58f21043ff29c42087fd5388410ffe6510821ff4ca21043feb2a42087fd5448410ffac690821ff58921043fea1242087fd3248410ffca610821ff54c21043feb1ca0087fe6294010ffac528021ff8ca50043fe994a0087fd658c010ffcc518021ff58a30043ff29460087fd528c010ffcc418021ff58830043feb2c40087fe6388010ffac710021ff94e20043fea9c40087fd6288010ffaa510021ffcca20043fe99440087fd6508010ffcc610021ff58c20043ff29840087fd5308010ffa65080217f9c462552feb88c4aa5fd72d8554bfae430aa9bf5cc615537f390c2aa6fd7218554bfae4302a97f9c460552feb88c0aa6fd7318154dfce4302a9bf5c8605537f388c0aa6fd7118154dfee5304a7bf1ca6094f7fb8cc129efc7198253dfa8730ca5bf50e6094afeb9ec2a95fe70d8552bfae630aa57f9c06154b7eb98c2a96fd4318552bfae7b02a57f5cc6054b7eba0c0a96fd7318152dfa86302a5bf54e6190b7ea9cc1215ff7154942bf8e2a92857f1c15250b7eba8c2a16fd7318542dfaa630a85bf5486150aff388c0a15fd7118142dfaea30285bf5cc6050b7ea98c0a16fd5218142dfce230285bf5c46050b7fb94c1996ff7198332df8e3306657f1c5548cafe382a9196fd5498632dfaa8b0c65bf552608caffb8aa8995fc7155132bf8e0aa2657fdc5524cafe38aa4995fc7054932bfee2a12657f1c5424cafe38284995fd75d8532dfecbb0a65f794f614caff386c2996fd54d8532dfa85b0a657f5d4614cb7fb28c2997de5318532dfec230a657f9c else 0x504f38279c13ce09e704fb0279c03d401ea00f5007a813a009c104e0826c81346099404c28077c03be01df013600d9012dc095f04af825201262091e048782400118608e9041182348118608b8044e821f810d608540420820b8104602c7040601fa80fd407fd01c300b1c0fd407cb03d801e6407c4078e01f101dec044e076c03aa81d08070c036f00ef816f80e560718037e81b880d8e06b0034c81a180cde0654031880a6404ee061a0303817a00b9a05be02d3816400ada054a02998145009f204d601c3012fc096004990243011ac08a002c70220810a80836041001f880f8807a603bc01ca80e1806de0364011380d900684035101a100cbc062802f5016b00b1c055002990143009dc04d80251011d0089c041001f500f50077c039001ad00cd0060c02d00155009f004ac01c40110007c8038801c400cf00580026400fc0067002a001140054001300003ffb8aa8997fc7155132ff8e0aa265ff9c3614cbfeb86c2997ff7518532ffaea30a65ffdc0614cbff380c2997fd7018532ff8e030a65ffdd4604cbfeba8c0997ff7118132ffce230265ff5c4604cbfe388c0997fc714ca51ffee0994a3ff1c132947fe3b264a8ffc714c951ffee0992a3ff1c132547fe996c0a8ffd7318151ffae4302a3ff4c860547fe990c0a0fff7255231ff8e4aa463ff1c1548c7fe3828518fff7255131ff8e2aa263ff1c1544c7fe38a8498ffc7050931ffaea30263ff5c8604c7ffb9aa910ffc7055221ff8ecaa243ffdcd54487fe38aa890ffc7055121ffaea30243ff5d060487feaa0c090ffd7318121ffee2994a1ff1c532943fe38265287fd6388650ffac690ca1ffdc532543fe38a64a87ff7154a30ff8e2a9461ff1c1528c3ffb92a3187fc7254630ffacb90c61ff553218c3febb443187fd6588630ffaa910c61ff586218c3fea8c43187fd6548630ffaa890c61ff594218c3feaa043187fd6108630ffaa210c61ff886508c3fe10ca1187ff7154930ff8e2a9261ffdc9514c3fe392a2987ff7354620ffae720c41ff5da31883febac63107fd548c620ffac318c41ff54631883feaa263107fe414c620ffc6328441ff94630883ffb9aa2907fd758c420ffaa918841ff8c650083ff28c60107ff754cb10ffaa499621ffdc532c43fe38a65887fd3294710ffa64a8e21ff94a31c43fea9463887fe5388710ffaa710e21ffcca21c43fe99443887fd3248710ffca610e21ff54c21c43fea1ca5087fd4354a10ffaa6a1421ffdd932843ffbaa65087fd544ca10ffa8499421ff1c532843fe38265087fd3294210ffca518421ff54a30843ff29c41087fd5388210ffe6510421ff4ca20843ffbaa64887fc714c910ffee8b2821ffdcd65043ffb92ca087fc7259410ffeeab1821ff59563043feaa2c6087ff7258c10ff8e4b1821ff1c163043ffb22a6087fd6) else (if j<14 then 0x14207424720d6c0919c48a82441121b0908c4818103a07d00657c47ea23de11e588ed04742238a11bb88b7846d00ab411a684dfc06c820de041188cd8463e01df013600f88460822f1116f08b2c1bba08b80a2408ac0454222a11149070ec44fe22641126888e844562210110088788439e1f7910e0086c44344218f10be085b4429421370ff28844041e220de05a38832c417020a11045081ec40a8203d10110289c401e078e013607fd004d81fe50fe307e7c3f181f7908a787d883ea608b80fa407cd411701f2205df80d90144e0364013607c4c3e081ef10f7307b4c3d801eb10f53020b83d2e1e840f3c879983c9e1e380f10875503c1c1dfb0ef4077443b741da30eca0760435b01d6e0eaf875503a721d1e04170741c39e01ccd0e5b0727c32721c840e34871481f401c3b0e1002d94382212f30dfb0208c37b61bc40dd881e3804d812f30dc906dec36c01b4d0d9f06cac36301b090d7d06b9c35b01ac100f506ab8352e1a840d388697806c814ab0d21868e00b7c15f50d108683833ee19e80cec86738337e19a40cc4865b832be192a0ca4064e4325419130c8002dfc31e218da0c61862d0314a18920c4184ef0310618700c308614808200fa00be602d4804d8183b0c12060242fe417df0be602ad004d817b1055a05e58156817770a5585da016ca17550b9f05c9c15680ab40b880289c2df216e20b6385ad02d42168a01360322c2c640ab40b398584c2cc00a270b24858c82c26160005b280f882bea15e6055a02ad02bae12e80ae002d942b4a1592014c855fc2ad8155d0aa5054dc16ca0bce0a9202d94179c150d0a81053cc29c00900013605334297414ab0a4a051f4262214390a370515c289014390a13009b0281e13fc07c684fa427ac13cb09bf84b64277813a109c704dfc26d8135d041184d38266e1320013604c4406c802c7098104bcc06c80be101f104ba025b212c2095784a70250a12620927848f0244a120a08fb847601bd011c906f4046b8232e118408b684578229e1140045c037741bba1131088f0444c220810f1086d0432c2160109d0843041bc20a810450645840e8204e100807fa83f581f660fa007c683dc815680b5207b383d301e620ab4078703bbc1dc00ed1071a0208c1d640e9b00f50330019800c8b00ef839e01cd20e520721838d01c420e1206f9837a01bba0dce06db836801b220d7e04118208c0f1c036406b582f841aa80d4106990348c04d80d040676807a819b4082303c70332c19800ca9064d0208c19160c7c03c70077c18da0c5e0625830e016fe0c2905f60289c18520c1205ff82fb016fe0be105b282f3814300ab405df82eb0173a0b8a05bf82b4816e0091e05b282d48168e0b34059282c4815fe0aff057802b8415a40abf055f82ad015320a7e05318294014820a3205190289c14300a else 0x321ca10dd486ac432b218610bd485cc0d6b216590ae0809042a12145109cc84b842412111107fc83e041d520df1065c82e0414d20971045c820040f1206d102fc8150408920391015c80904035200f1002c7ff03fd91fdd0fe8c7f083f751fb10fd3c7e783f211f830fbbc7db03ec11f590fa5c7d083e691f290f8fc7c403e111efd0f79c7ba03db91ed10f64c7af83d611ea10f4bc7a183cf11e6d0f30c79583c8d1e3b0f14c78603c1d1dfd0ef8c77983bb51dcb0edec76b83b451d990ec3c75f03ad51d5b0ea3c74f83a651d210e84c740039d11cd90e64c72e839511c9b0e45c71d838d11c5d0e27c711838651c290e0ac703037f913098df886f9e378e1bdc0de846f1c377b1bb20dd446e7c372713098dc506e0a36f21b6b88ddc6d8822de1b588da882bea368704208d9b02a9436511b1f0d88c4f72082305f08d8206be2082e08a78d7686b9608230afa8d6c01f1a082e1ad087a106af435671aaa0d0b06a72078e1a8b01e646a0e34ec05a38d354697c34931a3c0d16403be344a1a1d8d0b0682a078e19fb0cf6c04d833cc0a2405f30675a339e19c78cdf066ca334219938cc20104632ed04170cb78596832cf03c70cac00f32026c194887a1064e417cc19298c8d0644a321618fd8c760637a31bd15f88c6981cd2319b18c402d1c62da315606f402d1c16fe314718980c47419160dce18850c3fc61d030c9185b0c26c6110307912740c1881c24304304118c09060122ff604618bf5c5f802fad17c90bddc5ea82f39178d0bc1c5de00dce05a38bb5443442ebe174f8ba305ce22e5a17238b8e006c82e2916f4038485c142df716f4022e0454208b812338919c11702dd11233807a848ce0b9d16df0b6bc5b382d8d07c68b5c81bd0082316b18b5205a7a2d2e168d8b3f059d22cda06bf0289c03d41ee6166380d9018da2cb407090b2641c242c76162d8b11058622c1e05f08b02c58002bf115f101e381a462bbf15d20ae2456f42b5b15a40acd4563c2b070b508abe055ca2ad605bf837a01bd0115e06f4035ac0f1c2abf06e70aa902f982a91153f03e802f980364153580d9006c8036405f0857d454b80b6515268364407c41ad80d6c00f88547c2a27150c0a81435b0026c01f100d9006c803e200ef8a7c806c8036400ef809b006c829d707090a6c053320b4714c309e9852de0dce14ac0a4f41bba2922148980d9051f028e9146b03644516e27a614540a254510c0b7f05a3857d450e60d7e14300a144339c283e14178a070501a27f613ef89f204f7227a605f089e3c4ee0275113a109c8c4e1826f9136b09afc4d502691133d0997c4c90263513110984c4c0825f108a7897981bba08b812e9897004b62044112d10964c4b00257101b2095784a9e253812908941846ee103a127b88b7849d024d5114909328496e103a124c092)))) else (if j<23 then (if j<19 then (if j<17 then (if j<16 then 0x4d78c685835db9aea0d72a6b8620f81adccd6b86b3d354c1aca8d62e60c9357a1ab54d5746aa7354c1aa04cdb66a6e352d9a8f0d43a69fa34f39a6f0d332698234b79a530d26a692201361a43c809068f434689a2f8d156689c34449a1e804d8613034339a06cc1b860c9342c1a114d05c5d28340d9a010cfe267de33e799ef07c7e5c5333cc81e38269c41f033c502d94b8a65c5301b219ddccec8674d339f191e4ce3e670c337e99bb82aba66db2e2999b20cd5a66963343999c0ccb26642331599860cc0a65f232f199720cb6a65a232c5995d0caba654a329999480ca1264f6327199330c97a64aa324d99220c8f26466323318c2cc616645320f804bccc888642932091900cc7d063c506b584bccc75c639731c218dc406c8635e31a78fdd4c6706329318d17548c61662f81f1f8390cc5b262c2315798a70c51262723129988f0c452621a3103987d0c3aa61be30cd985f0c2ca110430ab1850cc260611d307f14fb4058e604b307598370117008b820241832480905d2830571825cc1086071302f1812cc060601d300317facbfb05fc52fd917e7cbf185f712faf17d0cbe505f112f7f17b9cbda85e872f5c97a78bd0e19002f3a17984bc840d6b2f1790ae080905e182f02977b8bbb65dc82eda97678bb165d7420240208cbac25d522e9d974a0ba325d062e7b97390b9a25cc22e5797240b8ea5c621f1001e38b8a65c402e1497048b7de26132df016f34b75c5b932dc016d84b68c37052d9196c20b5da5aca2d5981e38ac1e5a9c2d40968f0b4dc5a4f2d1e168a4b41c59ef2ce8166e4b33c598b2cba16564b27c591f2c82163b4b1b458bf2c4e16214b0d458532c2016094b01457ef2bea15ec4af44578f1b8281e38aef857652ba315c9cae2056f52b6b15aecad4056912b3b1598caca0563d2b131583cabf055e12ae3156acab3055792ab11553caa6855152a7f1536ca98054a92a47151fca8b839362a22950a8a826540029f68dbc8a7ac53bb297e14eb0a72a537e29b190970a6a85339212e007a8a64401df298594bf0a5c252ca295394a30a4ba523a290b947e0a3ba51b628cf94620a2c2513a288f94430a1da50be284d94220a0d2504e2819940609fda4fda27e393ec09f2a4f7227ab93cf09e4a4f0e277d81ff49db84ebd2747139dc9cc04e4127151383c9bf04de526e9136ec9b204d7926af134fc9a484cfd26751332c99504c8d26391313c98704c1125f512f5c14a04bc01e9792e8497144b6b25a612cc496144ae3256212a9495244a7325221288493fc49d724de1264492dc4953249a1244491ec48df245c122a4910c4863241e120148fdc47c723d011e148edc4753239811c548dec46db236011a648cf44663231e118548be445cf22d2115e48aa4453b228a11394898c44ab2242111a4889c4433220c10fe487a443b else 0x3e612408c80905c62480a23ff51fc48fcf2e29a3f00c69e8fb147d123e4d1f088f693075a3d391e7e2a9133e7983acc1d601df479223c451dfc8edf476223ab51d248e7b4726238d51c348dff46f2237451b6c8da320f823611031e8d6d46af20c451a8e8d341d7c234851a0c8cef466e2330519548c93463e2318518848c27460422f6517848ad745cfa2e0116c28b464597a2c4115fa15f5457722b5d15508a7a4546a29e914ce8a58451aa285913ee89e044e6a26e9134e899044b8a25791296893c4496a242911ee88e44466a22e9114e8888443aa2188c434884b441e0f8fd105a2af83ee21817910348807070918178d8ce87f043eaa1f090f4e878843b6a1d490e76872c438ea1c28c10886f7437021b350d5c869f4346219b50c9c863b4310218150bdc85d742e2216c50b3c859e42c3a15910a9a8532428fa14301ad684f9140e21389036a84cb421ea12d0dfe48495423f0f07508d6844c302f210f50854841341fe20f85078c83a741c420da502688352419d90ae106488311417920b4d0560829d1309a0a2904ee82642e8c8f30d04a2823a41159c299042081fd09a7207a8c61681d740e2035ad036a819e40c79714d02f8816d40ad2051d0268811d4083203cd01b880c53e299fd15016c8093403a201750084802740041ffa4ff9c7fb33fd21fe44feec7f673faa1f14cfe8a7f2e3f8d9fc00fdc27ece3f5d9fa70fd127e6e3f279f8e0fc327dfe3eeb9f710fb627d963ebb84d38fac87d493e931f42cf9d07cd13e611f29cf9187c713e311f14cf8707c153e011ef7cf7787ba93dc71eddcf6c07b4d3da69ecb8f61e7af03d6e9eb28f56e7aa43d449e9d8f4be7a4c3d1c9e888ce7c7a0b3cf41e724f35c79973cc21e5a4f2a4793f3c901e424f1ec78db3c601e2b4f124787f300e9e180f07a78223c019dfc0efba77ca3bdb9de70ef02775e3ba39dcd0ee3276fe3b6f9db10ed4276863b359d950ec7a76223b019d7c0eb8a75ae3ac79d5d0eac2753e3a959d440e9f274d63a599d270e912747a38ff1d19ce8a8743d3a131d02ce7e073d939e31a1e8e76673a439c09cd981934381839a79cce0df90732139851cbcce5b072c539571ca5ce5087271392f1c92ce460720d38ff1c7ace3b071c538d31c61c43620c9a38b81c574e284712f38901c444e1fc70eb38681c2f4e14c7087215c10120e0d87055381f1c08ce028700531a79bfc804d86fdb37e41beb4df2c6f8737ba1bd84de946f3337901bc14dddc6ed33760107c0dd426e8e37399b980dc926e320c80040e8dc466e0c36fe951fcc97a6cdd36f31b71cdb486d81325e9b374cdfa6d72325e9b374c97a6d0736af99220da986d2d36839b338da3c64bd36839b3d0d9ba6cce33bb9af18d9766bb7365419cf806c86c6736449b1d8d8ce6c4836189b078d80e67cf35f81af5) else (if j<18 then 0x7494ba335d102e82573dcb9db5cde2e6857314b97356a2ae5615a8ab9415c8d2e41c6260b8f45c6eae339717eb8ac5c44ae1b80f1cb8575c1c2e0957024b7f35bee2df156f5cb7975bc22ddb56ec4b74f5b9e2dcc56e34b6fb5b702db256d6cb69b5b422d9b56cacb63b5b142d8156bdcb5d75ae22d6a56b24b5735aae2d5256a5cb51b5a862d3a5699cb4bb5a502d21568dcb44f5a182d05567f4b3e359ea2cf05674cb38b59be2c52d66c2b3465997acc5165f2b2d6595daca716512b2765508ac97d6498b22d590b2c7ed63c8b1cd58d92c66d6310b17158af2c52d6258b111587d2c39d6180b0a9583f2c18d6070b01557ff2bf7d5f88afad57c92bddd5ea8af4157932bc0d5dc8aecd575b2ba7d5d10ae6957272b8fd5c50ae0d56fd2b74d5b78ad9956c52b59d5aa8ad4556952b45d5a08aced56672b2dd5950ac9556392b17d5888abb95612ab02957e6abcc55dcaae6956f6ab6455a2aac995616aaf05568aaad9552eaa7c5534aa949547eaa245508aa7d953b6a9c454d2aa62952ee2af8439621cb152c0a94554952a44d51e8a8e154612a26d50f8a85d541b1b57d5046a80853f6988694fb4a7c753d829e754f14892d53bda9db14ed8a75d53a529ccd4e40a70d537b29b8d4da0a6c153570cb3d4d36a6845336a99594c762d635310298154bc4a5cb52dc296954b14a56f44e6a421d4aa8a53952892938d4990a4a552471ae1948e6a44c521ca90694816a3e451e4a8ec94726a37851b2a8d29464ea3105178a8b881c867f1b5163a8ae1452aa27e5133a89314462a21e50fda87814382a1a250c3a85b142aaa1365085a83c141baa0c2504fa81e140aa57a25023280cd4040a0053194a7fb93fa69fc04fd4a7e28c4349f7b4fae27d253e5c9f174f7e27b853d9c9eb74f5027a253cdc9e574f20278953c1c3e3f4ef5a77513b829daa3064a765d3b089d654ea3274ad3a289cf14e6d2730d39489c81169ea7199388e9c204dfca6f8937869ba84dbc8b4f536c49b4b34f3a6c91361a9aee4d5fa6ac135429a8e4d3ba699134829a2e368f2685d340099dd4ce3266dd3348998506f41f9b932dc99574ca6264d5322c98ff4c7426345317c11044c55a62613102985e2df016f81308698304c0ea60292fde97dc4be0a5e892f1e97784bb2a5d292e5e97144b80a5bb92dae96c84b56a5a492cde96544b208208d2c5496174af8257752b8c95af4ac8255f52acc68454aa7a54f01ad6951d4496a540929de5d524a6e174a1299294ba4a53a524128fa94624a23a50e12842940a49f5a4f21273a938649b1a4d01263a92fe4971a4b2125429292493ba49a124b2924209a7248cd24282d2e48f8a4779238e91b41f08a4664740052fc48c102dfd22de2d3d48ae0b4f4b7c0914544e6a448921e65c53486a242f521449087483824145206c8f84 else 0xb02100c2c082010407060f1418083c30701020c0c280830d06040c400c143070d0305101c10184040087060ecc04111c185b30b0604100c002c3c4030e08080e1c0440187060dcc2c183840687010dcc2c181040604080c14283010a0800151c0c403050818011c0c412030e0c0c011c184040b060510011c1830647010c4828043030a06041028042200005060347180a8010140d1c602200405034718080d1c044120a060c2c0c1430a06082c3c0430c08030b1048181031206020c04001018085040f0b0c0c3c2c3060e0b0d303c2c31203020c4820000c08505030a0c305020281850cd3000a031418000c28412480a0c040c2830105030b1016cf1c0c041050201040c08102010004a80210180432a0200008407090306101046a0344008500040201100410082c4020608280f1c000452028020c0410a00841801040b0628341c08042c1800a06000502010a14080c2052c020110340804305032d2c0214140cb008405032c0a01140cb028044120005a8c7031844342000080c6c702b3030e011aa048251c0c5010005020e14161c0c3842c8703020e1402d017cc08286b411f30d0008020a22d047cc28085000428021000102c1854d0a07020b06ac0028182008043032c0e0a0114280cb03804502011205acc7a82020804436b02002a00880802c70e011448071c0c2480187ac010020a802191c0402b04aa08024806342c0a2814341808301040b12101437cc3c084090134030228182404c45c0ca060006020c04105c482c52800020ca00820f0005092c02061c34040830d03020c0014481828501050947310f03020624b0a00830403202c02140408209030b1010342c0838703020b102404000e1ca06010402280706341c04a00a1c0018d070128020c2c240c044a1ca070287010c37cc2808409060a0c08042090005120187180c08b0061c504032c021028241048b01a1c712030602101808203020848043c0c1458c12000e030518103440144101211030514121c04443c146031401041020500c08185120e030512cc3448380c14627120e0305144804140c0051201030013dbcc3c480c081870b12100305142c3448400c1461200170305151c5004104070a010c4a311c3c0c14647120e0305141c0c08184c2656125308cd8438c20160f73075d8390c1b160cd3060d82e0c15d60a5304cd8230c10160753032d8158c0a16049301fd80c0c049601b3008d8010bfed5feb2fefd7f58bf995fc12fdcd7ec0bf515f9f2fcad7e30bf055f792fb8d7d98bebd5f532fa3d7cf8be615f272f8cd7c38be055ef92f76d7b88bda95ec92f5ed7ad0bd515e9b2f48d7a08bcf95e732f31d7970bca55e472f1bd78b0bc395e132f02d77e0bbd15ddf2eead7728bb7d5db52ed4c06c8bb3c5d8e901217614baeb5d6a2eb05754cba935d3e2e985)) else (if j<21 then (if j<20 then 0x102200014b03c2c508020d0e0b16b000103c382c609ac470f01051800082cb05c50104020b101420001408042868847030c084410061c38606010402884718081400182850240060a100814290018051c7ac0f0105471420001720082860001020a1000280c300c8020a10043220084080a010c062008311070e0610380c043c70040140314001c043c40005010a0614202c1810400480a0f102428381840b060402010e18083821211000f01151c4418384140b11060e14003c043080f010c3c042120e060c18000920b15060b0601024804180c00b120095060b03100c080c002c1050017030e30082c30206000b0414080c2c104b303020c00140d1c1054700030b04142c100c30547030c200c2c1040047030c80011c0c40c28020d302c083010002050a140444140838502060004010a180818444004502118701100010040840b0604090e01180818102404386070206040b34011c1c042838c09340110002630380454709030e011400441038185000503010a142824100c3850a0907030e01184410043c401050a0f10000c38100850b09030e0114004438184052003010a1428240c380450a090e0703c7011c1814080440e03081c040c30703010c26300c380458c060e09470118240804284020087011018041c384010a0e0c081a1c0440203010410080c04284730203010414041020387010c1008042847301030410280c04104070e030c280c1004085020a040e03140804403070d0501101410044030d01100c1c34044040702060b0e1438340c04402010b051008002c3841701081c180830300020401471808011c0440247010c20185c044070b0e0c1004083050203014717301408051c5020e0b0c042c3c30001020c0c0428c47010f4c18391c0450a01470e134c0d1c044000d0502031420080034440c14288a8030410100c0440104010503000214082c040ca01060b03000410a00818040c2c1070802030c0024071c0c10609c70104031408240c104a8091204031444103c30002040c00103c30134030c2c04d00c4000308045c0c3054c0206101132a00c0854c0f060c2404171c800c601c72003128012d0080c54709122003140c04d13008a060c03020c2c10202874c0b102808180424a21c70607280410080d300024a0d070b090602014c87282034100440402060e0b1008041018a05c6470308085400191c2c60206000a2817180008281480242d1c8010a0620090b471c08a02830428020c240400080c191c7120134030b144804143cc40c191c8020a0b0c1008800c2850a01020c4818283040a0302100c04103090100120503471c10182040208443c1030100030602140c3418400850003010c400038184000502031000143c0c2850f03020a1020180830300060c0400140c8018087010320060214340c180840 else 0x90b0302103600140c40b01090300881a5024440414000c9c8010500030f1018159e00380c540050301104100140c40003050a103c0c20802060c000c10308a7020d00030e012008002d500d206480204a7030018240c083940604090e02881c5038080c48809030210200434082c50d060a050314181040301000a061040103c3060d050201143c00440c142860105020e100020400c4060002011034380c30d010a0c34080c30005020f0314440804300050302102824180840011056706011acd9c34240048380c149110127040f14443c6838473110f0e051447cc38103c5057311270f0e1824001448049c60619010c3800103c04406270f010c44003c044670905120103001c403c043b327060410343c04301110a0e109c0418144000e060c9c0c380448c02010c140c081841203050c040014283c503050e0206149c0c1438185100e060c9c180414412040f0127143810489c243c0470a1909001201271c24040830911000d0a05031c040016300850203041012a0441418240a300087302030004140dcc0800105048c000302140c1008002850304f3028c00180008a018105020300041032cc0c0840602030c10040c302400304103c10210003403102c0ca01040a00030c20380c34c28020d300ca00840628020c2448180848704190c040010086450d050402101408000c4004146100e040c1428103010d04021028142080705041008180004122040703040201103800403c4050208461c3c1440f05070410081420104100f1004140e20405050b030110174c2414181050d0b0410134c800c0810508090204100818042c145010402051028041030206010447881808040d1e20502000d060a1418000810051c604470305100014081040c0002041004001014084060004020c342c1031404870510081800061c146011104020b1408002c104020a050c083800102c14604020b0c4410083c021c1477307010410042814302050a0c140c1030847040510091c10144110a010c000818382d1c12508084700041150440409cc101c14409070f11020b04541c08121c044b304050212cc111c1440810470405151c4008101451102060c003c0410091c142e50902000f4704143c14090028106020f0a0413cc382d00100861101020c3c000bcc38111c70f110e05f3400204472444191c0440800020410140008102854802040c280c20702040a100402202841201020c051c1830601470510381820100480a100009202840648020c102c20b01040c0412200840417080408105c402010300101420001004085020617010b1408182c38402060a0b1020082c2840008150b02140c202c00105ac088800021410080430500061710300c5c1840800030c5c0c201000406881718040044103c2c6011502060014002408205c50880036c140b) else (if j<22 then 0x20387061428102cb4085030501040628101c0424102c085020601150428400b2028b41004082c0c4081005010210b042b414080e1c0480203052d0a1414380c242c5010409200b140c00041018a05c70115000b0905180804540ca02c1470901000b0214542c80084200001150203870b202c0004243852c03000b0901020e20088004282c185c74c080b03020a018720240ca21c244870906280215b00d30081804a21c86c4c03000628020a0187342c101824284020a20040b120301872d092c188008b40c0428740050a090104021d0004082c0dcc1072d8c020b1201200920b40818800428606040a400109021ca0241054281a1c040900a010409030a021a1c28042408503202d06870918161cb40c4482d0604022c870320242c100854428010406000203871524040c240840a030601ac68091c0c1900083c5064002031024000c18085060a020309141418080c40503060210000c08183c50106030210143c0c084870f030206140c18083c40603020c080e1c18402060010010518002440144090110041000401030100030612101804001320400860100048dc80218022008104020601098804182c0426340e50607020601171408182400105070e060c2400040e211c6c701040c00081804442412211c90005190a10081828644020600098c05183c0014263630281880003190c0844149c0c386020609000114001038343c5120f010005d30903670628040017200c0864c480f0d0e03271c080c6831a47030e300814302068c4705144824001630191c70200050e030a180028683020600040901471c0408143000a010c0d1e30144120005060a15500c4009cc4428048d40005f30a021804001753cc280870b01099403881a20080c31001040c3c24160230281870206090d0567011c081804102402207020600040901271c0818381004004071403010e00500c31418030e0b041848059c140c2600188cc010480c8021a5230482a20503190804106408409010002030518240008181050604010c400480101850d0e060110049c103c40f0208400004181450100040b0906051d9c0c381046709000103041828800c1040e03050c0c049c10145030010010f04881d20083810343c9c7a7020d03d30e182414100840301000d040f101c00041014085c703041a103c0408111c6861406000410051808180014442440108c7000a0f0105180400103c091c14747030104102400083c1050f032c4705041a1c38000c14509001102030e041c44103c0441000a80e040f183d1c5000105110d040f10103c14304031a0c4824040010191c71000010f1000081830106000502140014100840194030c200c000440002030c085020045c0c60601040c340424100a206040f0810083c30104100610240018105408047100f010610400c3c30 else 0x302731c0480b4181038c408810200a01050218400c8004140862c2d0215c7060120200c0581a0085030028c7602c06010224b039b40c0840111c0490401020e1081a0b1cc0852d0405032c20021c3816b1a0085030104002802151c80c6a0b2cc280c703400501310a1824041408b02c0ca080902090b060104284015241804081500a0547020901b30a032c1c1404242840920312da8c7031ecc081880c44804171c0cb4b2809040205c7032d202418801500391c0c82c0f400428030e472d2404242c14800c60b06030115020904284028040c18541008a100801a8090a040318b024071c0acc0c70212200b0d09470320b080b6d00c086800e872d031438b4d008b0161c0c809012c020ed3cc80b4141808288202d05060a013102201880b40a000c14042897310120620318004020301872d37ccd010c4085023400040301077331241804c4b4083c6014289b40301040a0218b038042808520ac340b0f281824800ab02cd03ca0806011534090b18c4b6a080b0280c70b00050e2d03180c001404c42861209012c0b020328202426800aa0280cb07000401090a14a2b0c4b71c4aa008809ac0c0206c70104a82024b4a0571c480408808ac0ca80209040120200800c42410040f1ca0b4a12092d04010b0203282028302c00a02408040c149000302280414d03810143c0428c4809341206312d020f010447202c083c30051c80147470f050220041826b0802c18d00838a0909acc70228201810d02c380ca0604010b0328201810041828a08060e0f01340447201c04b026a0281280080c909a0282cc701021c0818271c040c807ac12a80201c7201c28182c08051c80788122d8c0206010047092ab2a02418051c807342c060a281418a0283280104400602180410081840b03060910141810c43c085102d040f02142c0410801850b0115040602180454102ca1003c720310b0509c70e03200c04083b32c05c7010318400c103c085120300070434733102240c38b4103c181480089060e00123104020f204804b40c10083c70f03050e02144800140c0850e03020c48240ca0085120b0901340318082c04d00c51001000503020f1c045414180850a01150002061818040830203090b102c0014b40c50b030509102ca0140c4060e200402310f1c5c0454801024147200402050f14c71c2c2404800c70302010cb31c380c40b340306131c08800c44c0a6c0128021880b4b0241808601050a2d0615001418c428512010a20061418085430a0b28154006182ab01808406202d010302180500100c08500010203100c045410190008706090a0f1c3810b418502060409131ca21c1018501040f31021408283c1024502040f0f1c0454801850104020640091b1c06b0a00900187052d030211202cb4100cb080088042801001502182da0040c0850))) else (if j<27 then (if j<25 then (if j<24 then 0x31000281830b40060a10180480b4140c087100140030402180480080c40102030c0cb71c18409100604031404571c801850209010a0b06400f205408183052d030a1120b410080c8028701040b02400a18000c083c40301040605100f1e008012a00c4060b01040903020f062008041024185c601048706200f180c048008121cb43c8100547010f150014c4280c50906050b20031824040c2840f0640052d47031c2c19000c405872003101a0080040c286802068028731031c040014d01cc40c72d68050f0a1408045424185c6050a2003101804800c2850601020503201b1c08240c8018609310401c72d061c2c240c0880186100900040f14400c1018447010420310f1818b40804111cc43c802470420061404111c3c801460b000f0306142c0c8018447010a28200f1838051c10803c6020901c72006180818071c0c8060a002d02060147092008182831003020f11cc0c18084030100060215cc0008040c2c3c7090300010487061c1804540c08509068001030a1824180600161c0c70002010387061824180004280c6020a060c0c0410141840605400b03102c5418084020b0310104014061c1851005030102140814b61c0c5010406200b14080c0410185c6011509000b0f182c101808420011502060b171c2c0024043c50b00010210080480282c3c6061502030187201c0828061c1858703020620010a0f2080082e1cb40c6062001030a1500142804241060503020c2c54b4080418802480a0109400314102805000c0860107040903140a1c800c400060302103804131c1850c0100050a06182d000c30c01200a0614140c191c805002d0104c706182c18103010304c70e0618393004081850c480a20031400182830304052028021882a012cc08547032004a8b33102200c102c1880a060a04060120312d05c703b32e1c0c81cc11a0b4088682d043403052002203880b4180410087032005a802101acc0c80c412a040b40898704282d021410d2ccc4085340301040206052810241880b40a000c04104090300042d2802181054a0084002d6c062001021c4824800db02cd0183808a0b1003310406c72d28205410a0084000b06150402281cd2a010c48008615a8043420021854d2a0108008628312d09c701150220a829b080a00846c012802100cb42c18d050902340b0f281808d0242c04103ca0806010434090b180c102c18a08060604c72d2814542c1880a050320280210081804121ca0807a82d34030420021c480cb404c4180810a21c80ba83104340214a054d08008506200401732d021c15cc040c085152d0601200218000c180408510050201102814b40c4030502310a140848b4b01810282c0c80a0104681502140c19d00ab1a06060004280302151c280eb011a00860120310b05c703732d25a00dcc0842cc701050 else 0x80430301090e10180428244000e100502010a1c00042428401090a0c1810240c09cc3870209c70401140008042840102050e0a1408000c28045020600030a0118100428320010a0c38042430510060a1018042834005020310242880040c5020b05060940011c24140c084400109041028800500083d1c108014002060e47041c24102c188004605400901102d000430a09040103150004080c4092802031080281804111c2472080050a0104021c821c2a00043c08108000a040e11300c0428000819cc1c10a010402060587200e20082c3c103858005030212008014280410240c80403050e021400d01008404170901100824182804106021006090028030e20400c140440f020e04108010083060102051038140830109200310240c3831001050310081880381050a20090110191c80143850a090e03100480240c40a0e030c28800c0440a0604000103470920400408347090a0110240c28384100e02040a142428043731009030201041c40180410402010a0c381028301040903100424080c402030605011018401500240450b010a0c0c042c240850a010b870314180410242851005068703141428102440110020910044024084090b040c0818100c045c6000b090e102c0c04284020b03010a161c080c04285030102090b1404285c0c4060100090a14002c1828406010a020914280408244010b090e102c0410242850602010c2a1c2404409010a0c180408384010a090c340f1c0440287030e133004083730300020b0e180c08021c04510030e0d30000c08045c606004c030201870e200900051c105050b06200114082d0004440010302101810040840501020c0804811c0c50304010c0c2c103c703010c2b1c0c044020306000510041e0082a010085800602031004242c1040620020411a0400c08105090601680203041c18040da01050368020411d00810310470f041100a0100c401050b090620031c2c0ca100105122088010d0947032004161c3c088010706000504021440140c30e0a0502100018240840a4705031048062000251c0c709020e031004100c30a09010410080c18142c1060206400b0414102c24404a80302041024401810401040203100819300c2c1460402090b1011300c240850b00064c090f180c1808544cc0b020910100c0824428060902100d32a00840a0105060209180c042408402c701040f0b180804140c802c60206400b0a1414831c0c4020615400b14142c0c2840a09050b472018080c071cb42c6020103200b1404d00c2c40301200b102824042c191c8070b4006021004102c8018515400b0f101880071c0c50a47010310071c0c2c400c7030b1008040c2c3c50b0506021004540008185c72d0b03102c140c3060120c703142428380c403c7060c2b1c800c40302060c0c04082c4062d0a) else (if j<26 then 0x4143c100830180400b04021838002c04081060468050e40021808103830a0f040c240bcd1c1038673408006020b4704203d1c103841001020068734704211c0410403c15003884717040f10404404103c086050204400a14081806002c50115800b10080c181006004070115040b10800f1c2c04541222000872c0b801710b01a005c406001517102c00545c4020610050e0b1808545c0440600151701140d00142840b000201102c003c240450b0340050e145cb03c0d1c39001480bac010088090f1c2c02b006200860a0047090b140e006838401030580020e182c0018243850380010a10080c2c252200387030b000105142e00182840b010502800a18142c0e00b0386018009171005b04010082c60102090b100818041601b02c7016c02030680040b2038172009b05c6016c0ac80402171c541a002c4051003171014285c0c404400502102408002c3818605000602010b18b0081804280c210080b0904060214002c241440b0115040905191c2c1100143c60e0417470f40051c55001020243c60b1500c70903880e2008190014042c602010a0308401ab008242c3c5090b040206140454011c242c60b0115044880021c1200683c46c020901040b0648000528242e00043c50200c80f050e171c08243db00014604800602102c0454102522003c8048001021014040818385c6040205000f1408240c2c1a0020548010209030b150680202c5600083c50a2c0605103c142830906150f101ab0243c4000406090a142c0014083850b0006020105180824182c041060210030401142d0008044034002041100100830a000b2c0102030e202c0cb009000461700090f01142c00243c0450b0048090e142c002418105000b060401142d1c3d0014386000e0901102c000424145170001090e145d1c3c10400470f04102d00240440054090110b028005c183860802060a012c400e2024081830640020f102404083c40001090e100c142c00051c247480b09032c02051c0013202428502030a0b1008042811002c60a09020b1024082c3060a010eb0071c184040a480210041203202808680c80a0210180409202850603010a0287481c081810051c146150406c701142818091c0450a10010406021814182830a06020c401004084020a064701171c18140440b000601c705191c1840100450f47010c0428180840302050a100b1c243c0452cc70e0f011424191c0440200c703060e180c1b1c00045470600010a0e180018283c48c12470009010f1c0320242840b090088150f180e00040840b0088090e142c0a22002850b03020c0c18802c105400b040c040010283850203060105100e1e008014282404400c82011800a0ea80402200c04283040917011024280c384020600090a0e041c280c383090a0e0301140028242c4030a0e09011428 else 0xe0501270f1a9c9c18800450a09000e061400249c3c045a7730a040109180824169c0dcc047f30e01052709183c082413cc389c70e0903007302100f0401272c54280004245a712001527090f0121cc9c0130243c0474c730027090f011c00269c14180460927000f01142400389c10043c70a030201100c280430a00090e06149c082c480130269c0c3804b090e0503020f184804081840927020110080c04328100102060520042222004082a0081070102060b0928041c2c08a0802851004020110a00c081840b200604102408a100105098820470102031c148010084090b34031014180830502030c24048220011c080c8760f020311a00c2428400741002041411a0242840068090a11cc24040c09a0107060168041014000810468800102041424080c30b04100c4024181041002050a1018142c80045060b09200105182c801004402010419200b18083c14411c801071020058809031842b00412200860a4705090b14041040374040b0c042c244040e03051010280810144050103040b1000340c0838102c701040b0c280c401440c8700040e0f0b1cb21c08242c0c1470419020b11b038104014086091005010206180c1808382c5020b036c05142c241808405092003104024140c4060419200b14083810400d1c801481005c70103151c102c380c046470b0503131c10800c40b05020310051c10242c510054006041418802c24105030140200b04021c8120401008502200103100810401815000470602040c2404080c4401004090114644024181051910090104031b4c402404100c6051910470109031d00806408191c107102005020f47041c144024800c5100506400114181014080c50501020310801428074d1c247020906104820041c08400414192100108100301041017202428405060a011018811c044150448021004572010085c804020c0004080e1d206000102061008811c0c4470a0e0310131c800c42006040c282d00181050406020c1500040840a06040c08191c04406470401131c1880044100506c701151c141900045010406021031208008105050248400a14281038347020609041080052040381024171c3c7020f00870514180454101408610150105020f18045600104014247100f040605c70e1c5c001008143c68040681004021828103c3470e0409120101a0401024647040f0c2808103c4c70f040c003c281038502800b04100810042c00146100003040ec70f1c0a1d000c41005040211505410142d000870211040b100455035010086f31101400b04021c3c040814285730f03020587041c3c080429001060c0f548702010b044024401408104040b05021004101808142c61015000105020f1c12002c144010406000b0518403c0010140f1c388470604028001184056001004143c0880a0b400f)) else (if j<29 then (if j<28 then 0x20f052704143c5410001520247000b150409050f48234e9c180410246100115c80904031c080c3414069c274c109c82701150d480904032424389c140c509020a030527041c40240520100c60c270b030002090f0e04482c083c14281050f4705030414302c18041008a2001491004801a0f142c081810a0001470e0206ac0001090f0547942c103c083680f040c083c14284020f048705140428103c4020911100104400f20081424104100180040614271c12001850a0600020105470920240810003c50e04020c041410084541504060540021c05001810085090102050314140c20901024003161c041550080d007020b030001140818005c045000b06010e140c38242c40b0180061004540818410020680011424101418045620088000205100e0618380054184100e150610410064044020f05090a01184100380c42c100f0e400518081800259c140c71080030e100c1814380851080010510400818060014610020600010518182a001404086c7030e0610040c08184030506020f1414083c300056c06020f1824140a01b018603016c098004020620180015b0083c66c06020f10269c10380c5050f0203100454443410422200249670e030110042826000c51001190503142400341428040c7100e0503102844240c38509a7038001149c140c0441594050a0180091c5120249c140c6a70e030f1014002c0c40100a703100c5c1830b480503102c2414000c5a7270e0311202c2404000c6480109270003182c3c0c380050348091424169c0d20554c827030400091c3f20240c9c10015080f000901021005034827281806000c24501000a042709800321229c00049c26000c80a0104004809800320002404169d200c7010b0905800319202c2438000c6540901020a050003272520080c3000e0503020f18b0040832c02010c24183808045010b020c2824401480103c78020110da8100904202c2418104090b20040f142418083c40002100f0a0419cc242818105000a0604104818100c4098c0a0602144010081814a080388b309800d050320100104022c10082c240c38047032001020e142040080c103860a091006040e18080c042838515020b09030e011c0828240c3804606012003103c0c083480104020314806804103c0860304020e10100c0830402030c80080432002030c3c080c30e10050102031824001408040c60002010ed89c2418103860f27040e109c1038244b61009a706040e1c4024129c18386092706040e14269c1404803c6110403020f140a00804414400c10049c24b0009170f01145c34242c3c0460b110920060e1828261c18103861104010210084428042438609170f01111c0802503824047090627040f1404083c3091001040314141a9c0440006a70110669c19cc100460905a7010614189c1038409 else 0x103c7c74028200614280c0830131040a10a029000c800408248020b0301102d00048011a06021001040a09031c0840b6cc240c62d050b010314a0080480b50010242c9060b0928102404542c80080c7031520010b02091c280480542c54c87010580090b1ea0282404180c0872c870a09a8021a1cb41008240c60a0b01400902061e1c1804280824673060a0901040b1c1900b404102c606010a2c102804b4100c50b09010a121c09002404286282d0203100502b01809a0628011520020918282418040c5064020012d04681c2419021c080c6000504101054110120085011540c8040218110038140c086020601041014001006440a3440705060310100824541121004070203011540c809041024040903202428407d3c806110209101c0d004410140818244090109040b10080410603c2c61701040f180b182805d0104062005031080143a340c510200503108016340c4020e040c80140c32705030c269c140c42702060e04140c39a0104060e6804131c24283c1050f0502041014280c10473050a0c04081428405030a041004001644285000191030a140804241428502090105400a1808240c1428106d4f30602090a18050044081814242880a090e0b1514083c2c544050f0b1510042c0c0a20106020601098004180c0400281038610090a0180061844342c3c04100a220090210110d050901032788802f1c2c240c3c046020b06000d0e03012036202c380c502110f800a0118082c241a0044042838901800406119c2c241400180470b030e0c3008199c2414040e00967090510030f199c24283c045020b06804801041c142c1808000460b03000110081a9c24000c6ccc801050902038020041331200850e0310010448021c40380c302060004a70118185c0430c0a270201040b8020080c9e001850a030001a7142c1a0120041460b0609050001182c0c04384ccc8050902012780229c24049e00186020a27030100091f3018249c08040070b0180044809182c0410260120600c8052709173038172024009c70e020a06100901054827293024182d2038602030a01100b30041a00246c827020601a780092120080c04001a009c249c806004c0280480920182c283d3060403134c140c104d30906050204182c1404801850b02062001051818801404410042019061414280418240a2070205030c003424380810187670104061028402520801060b001504061720802804241060a110e05090418041408104060a05090414280024041050b0920010f144024801804106100920060416202c0c80045100104200f051840103c80145470a060120048809200824041018515200b0f100400129c1850501a703109c34103c40b0115044820051c140400269c10187d3a727030104182c2404100c54801150905270403209c3c14241050) else (if j<30 then 0x40540011c540c08301400203106004142d0050b10010405400e1c041461002c50a0b10480405401c18082d00448010b8040041a001100142c046804004050b09881c0900140c406400305131c54140410501154004051500101404400050e0f0414613018080454c06100504020e1d3008180440a00100503040e1c283c140c3850a05090b1200802810042c60340010510601408180c515020610050418101814082c5020680150b140414802c4802d03010b14080f1c24188060103c72010080d0014b42c187402005090203180414085418505028003061418b41008040c60a4002010314282c0c0500831c08249c701030610048015d0402063174051404801830220030c0414800c4103102062d05200f20c4082814803c610010906201418801408b42c0c70120150b100a00242c4020a09012d04031c18b404100c5020309010a140824040c28504060105201630180480447052db30214b4a0203042db31008a0b40c42028082c80b408a053410312d2028021c080c04a054806a80228152014811c18084100f2d05a8201808c416a0805312d2805b415cc04240da05090120032d6818a008b40c40a0131102d0402032004540c1808568032820021408040da040301152004681804088029a05020301152004741c2404b40dcc573012d0310b31cb4080dcc6310a0e0210c4280832c0e013104102d0220185480b008046ac06012011cc18045480086ac06202c02011ab080b0180852cc701152820021cb1cc0804b411a072c020104206818b0c4108009d062c040220741428080c34709030210243c04b40da0601152d200468181424283280b400906ac180900b480a2b06400120047416cc24b51c0c1062db34731040218082c19000cb4a024803402d0220281900100804c5d01470a012d0310b004b40c4313420ac02143811a0804870a73312d04021c28c4d00880506010420680518b004c408285012d0a050314b02804240ea060120022ca8142c14240c42802052d03143c14242840531020a100c00c4b440041072c280b09062018b00824a08052804012010b02c18b4088010a024920042d022814b0a0283cc41024140880a28043105022018d004c41008b4a0401480a2c0a28020320010920a08004b0085288780052d01031c001408c404286020901200316311c080c048068c060901472018a004b40d00100818840200b28131c4004b4b00c6020a100f01310409202c25008008040c7310f050620143cc41408285872d0e05031414c43c38285280e3104020f201c282438080c8062c02030c0c800454185012d0680050318b4142ca04020b0600312d100509271c2c04b00c517020a0331050e092010b5cc30206310a2d10040920a080081840201030d0018b410040c606020103110008040c4c706022d7314284004c408 else 0x6051080041408180400401060b05801004142c24040e00502036709068018141a00044054806800114042e0030b0902038015302d9c060054c0b09018014142e00044050b8048129c041a0040209062780169c2418049e0064c02060180140818140c045020a10062004011e32204080181004720040a20040c309050b20111c402404141880705100920041481202c144a7012704109c2c8024041060b09050002041854120040145060e001005141808401440a0f0502100410400c1450688050c2e00401440a03050c2c002814405480b06129c049c0c405100401100c4008104b3040e0c40140010385100f040c283c044010573a7042701140838109c402090127040e1a9c809c04402090b060520181a202c1480509050b20011410401404401200410051408031c040c58c020620040118082d000c1450b064003051500280c14415040140051620042c5500146180b4006102c3c40101419007400208602d00044030e100)))))
def g63H8 (j : Nat) : Nat := (if j<7 then (if j<3 then (if j<1 then 0x61468141c0000e5b00000000034dba0000000000001865d4270000069958000186413243000000001269b0000000024e8800000000000000001601400000000000000000439059375c5e80000000000000ca86000000000000000000000000030af80000000010a580001032c0000000020e3180b00000e0eb8000000000000000008b78000121f2000000000000000000000000020ba2000013b6800004ac40000b0cd8000000000000207900000000027d8000060690000000000000000000001281a000000b600001c16b0000000000000000000000000000010239340ad8ba80000000063e3c8b02024a000000000000000000000000019dc400000000000000000000000000000796a8000000000000000000000000000000000000000000000068cd0000000000000000000000000000005004b4cbc0000000000003c3640000000000002c37de52a3341800000000000000000000000000000000000000000165c0000000000000146d30000000000000000000000000301920000000061584000000008362800008bc600000000000000001c312000000000000000000000000000000834c0000000000000000052c70000000000000000059cb400000000000000000000000000000000010a61624b0000000030ae800000000000014be4421200000000000018002313cd1479ce4a0000000000000000040a2f1e480003c7c2000000000000000000000b3ce48a744a432356924b80000000000000000000000000000000000000000000000000000000000000000000000000d5c000000006873d8be7a19d000028f6e082400000000212e400000000000000000000023ae000000001834e00000000000030b03e1e13049495e4000e000000000000000000000d319000000bac0000721438b734f78c410000000000000005f1000078172876c67f90000083100001409552d2f83cf0f03e7ef420700ddd88d800000000000000000000050a880002040c00000000113c8cdee000000000000000000000d0d88000000000000000029498000032040c004000042218407208a01040328c20080001000038560080201040010043100e208183100000004018c010800408000080605802208021100200186008800400026006d380420042602420000050048028402308201083010c2110841000200002009041080600080000004084e0004200142400001194e00080020c20000000000608021118e10802009044204430080001c0100060000c00006118025000a508880305000800208001010030080000442080400102000c221802100826000420a42000020500e020023190010280500021100651002210009104210888040464010401000133020090822882008000000a940400000200100008c4000041284221302100042 else (if j<2 then 0x34e00000000000000000000000000252e402b000000000000081990000000000000000000003898400000000000020956000000000000000000000131580000000186b10000000000ce9015d000000002106c00000000002778edc0000000000000000142ccc16700000000000000000000000000022e405de9a20482d02f80000000000aca000000000108400000000e2b480000000122ad50550000000000000000029b500000a4bd0000000000000000073ea800008cec0000000000000000086e70000000028780a0f7a0e9d8948000000008352115000861c43d0000395fec37442bd000000000000000000066000000001e64a0000293d909a603d6410a09f6983ce00006316d9614000187c9d3f60029d8676441e621d619eac22a60a1e23530a2400000000f2900000383d887d7000000000026066b0d2648000001060000120bb8a32c1b80000000061a1c000000009101c80610a09e4e900000000045b4000000000000241dd6809000000000cd0aa0b20000000000000608b0000000010767410412418903c0001e24893ae80000000040440000000020ef40000000000000000000000000000000000000020af800024f72842000000000389380000000039d7c00000000000000002c5de0000c273800000000000000000000000000000000000000000142e9e0b180002883000001009800018236000083f03035803c4813a5375000000000000000000000000000000f007713494ab600000000620f800000000000000002c8bc0000000000000000040600000000000001a7eed0068000000000000b394000021028c1ca0000000000000000000005844b031627a600002177c000000004019489df40be000081a8800034bf483ed6097800000000000080d98000000000000000000000c8c600000000203d84168000000000000000000000000000002c4440000000068360000063f9000000001cdea0000d3ba48930000000000000000000000000000000000000000399236300000000000000000000010c8400005001800000000000000000000189d142000370800004e8a000003fe0000000000000000041bd383fa00000000007140000000000000000000000000221a000000000000000006845b05cc0000c3aa00002097f084110ed0000000000000000000001810e00000000000000001c65922cc8000000000000e37d2924900e7a4e6000000000000000000000000000001e254000000000000000000000000000000680283f169d8400000000000000001cf43e4f37135800034318000051ec71c50000000000000681300000000000000000343de00000000000000000000000000000000000000e0f459b9800000000000009b800001c21800000000000000000000000002908a0000000078e780000030b000000000 else 0x3987b80600000000061c680001c0420000000000001c7660000000010c0a000000000000000000000000000003495a0000000000000000001a90000000010e38046b0000000000000000000006a1380569e43c0000506980000c2a50000000000000000061100000000002162000000000000000000000198ddc4da00008039000000000201f000018304000000000000195580000000000000000000000000000000000000000000000000000fe9c2c4000000000000000f120bbc85a0848602820000208accd97046d42fc0000000000000b3e5000000000000000000849000000000b0140000000000000000000000000000000000397bc00000000000000003cc4b66cda097000020f0f46ce000000000000085ca0000000014c28000040fa000008396c6c8403d8000000000000941580000000000000000000000000000000000000000000000000000002ccbee53100000000000000000000060afc0000000000000000000000000000000000897c0000e09379e79c9bd41d872018000007f000003277800000000000083e1800000001e5d561d28000000000000a1ba80000c1cc00000000385340000000000000000347cc000000004046400000000c234a91fa106a0000b076c1f7889680000000000002c9f2e7020000000028ad60000000000002ccae00000000000028c8e00000000000024c7d276261e98000000000000000000000000103f1000000000000000006033800000000000000000000000000000337ca0ff4000000000000415bf4172000000000000288820000000000000000000000000000020f6e0000000068a8f836c005550a618478000000000000000008738000000000000000000000000000000000186eb0000000000000000000000000000000000000018e39c8980471e3c48946800000000000000000000000005165000000001c2350000715340001657044080000000000000000029704000183bd00003995786660000236600000072000000000000000000a5170000495d400000000000000001ca6c000000000000000000000d2ed000000000c6d8000000000c22800006169000020b96000000000000000000000000041fa1c4820000000000000000140ea00bff99cc0000676b00007952a08ed86b9c27ec879400000000000000000000167f5a17670fd38a0c00000000000000001056d000000000000000000000000000000000000000000000000000000000000879a00000000000000000000000000000000000000000000000000000000000000000001c4c10000000000000000053068000000000000000000000c1e00000b3e2800000001c3bb000000000000000000000000000001a66b0000000000000000000000000343fe00000000000000000000000000000000000000b)) else (if j<5 then (if j<4 then 0x306060000000079e4b45bbe4ae000000000000084260000000000000000000000000000000000427d000000000000000002011800000000210100003cb4e000082640000000000000b22c0000000000000438050f428da00000000000003072e27be00000000147cfe30f00002041c00dc00007172099e4000020de122d80001c9d80000c0b9b8ce80001e3110000086b0000000000000720bf435a0000639308f8800000000f36780000000022640000287f8000024d9000000000000126f600000000000000000000000000000000000000000000001a07000000000000000000000000000000000000000088d2cd2a879d0000000000000000000006889583b7671d000000000000000000000000000000000063acc95cc000000000000000000000000000000000000000000000000000000000000000000024ca4000032ca000000000000000000000000000000000000003c47600000000000000000000000000000000000000000000000000180892410800024d2e000091c28000000000000000000000000000009119800008795259740c6a9cbb4604800fd4138000000014366000000002c26f220f0000403e5063683c5d0dd8000000000000000008a2c00000000001d000000001882a00000000000000000000070b2c00000000000000000000000000000489f4000080e9000000000000043430055986dc000000001031000000001834700000000000000000000059efc00000000435080000064000000000000000001444d0000000000001477c0000000000000000000000000249e984df101f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a120000000000000000000000651f00000000000000000000000000000026ec00002913902840000000040c0000000000f1d8800020a3be5289071016bec3e6e3c60000000008023a11011f5800008822c09b0000000000000c11c00006036f0bb82402c34f49d5ec459428a0000286071096000073d7000000000000000000000305bf279700004202ecc5387b800000000000000000f1f480003885dc23a0000000028ed0000000000000088c200001027800000000000073e700000000023e3b0f480000000000007324000000000a0e3000000000000000000000000000000000083ac000024ca10831000041381c88b63af5068a8d00000000000000000000000000070ba00002ca760000700c8000044e20000018b30018000000000000000000000000000000000380380000000000000000062830000000010f6000005195000000000e612103f8000000000000000000000cee000000000114f000000000e2118000000000000000000000000000000026800000 else 0x80ad000048b8e4e56a7f1e0b83824400000000000000000000000000000115b8c0fd6727000000000000000000000000008dc400000000000000000c249804288220035400000000000018d440000000030ec8000000000000000000000000082178000000000000000000000000000000000000024cc0000073268000181ebc13bd28870c2284eba30d42a100000000000000254800028e9400001140800000001a4880000000000000000003dd800000000c67000000000000018716000009f5a492c0000c0410000000000000000038f6b02ad42230000706e0000000000000000034c2600000000000030eb60000d209e0234000181310000000000001a635000000000000000000000000000001801a000069c90000000000000000000000000083a10026400000000511300000cb58000011ef800000000000000000000000000000a30d8000000000000000071b00000008160000000000001c1c900000000000000000000000002ca8800000000000000001284c00000000000000000f1ee800028fa3c53e414bf0d4c000000000000000000000a4d700000000000000000c1a4e8f640000000000000000000010694539c8000000000000a06f800000001814f03f80000000000000c28c0000000002396000000000000000000000000000000000000000000000000000203200d38000000008198800000001e721938c00000000000000000412bc00008047f06a80001087c0000000000000000083b70000000018f88000000000000000000000000000003cbae0000e2bc180bbc06a000000007a0f50e9c0000000000000000001eb61b3800005010c3ba000000000000000000000000000000000000000000000000000000059eb4000000005219591240001e3f243b7c15c6823400000000000000000000000003102c000000000000000034bdc0000c1908000000000227000029a10000000000000000000000000040168000000000000000000003c5d60000000000000000000000000000000000000013dd000000000000022403810d498a65c85302001a682c0c69d000050a5400002059000000003ce8fe2fb000000003457460b1321bb8cf000000000000000000000047ff627680000000121d9e206000000001e2840000000000ffa000000000000000016511000038d940001e04e000000003494202f20000000000000000000005897c00000000b0dff9c3800000000032480001c7ca6352d069000000000c31a00000000000000000e37e800000000000000000000000000000000039ad80000672900000000000000000000071db041600000000021a80000000000000000000001e5e00000000000eee00000000000028b9c000000000000000000000000038ad40000000000000000000000000110e11df5841c000000) else (if j<6 then 0x681900000000000000000535ee90ed0e0a00000000000038b1884d400000000000000000000009b90000143e800000000000000000f3550000000010041029620977060361e4212c7153d80a365270000488040000c7af13cf800000001e67f826001fb400006217000059ca800000000000050f72c5900000009b00f4400018646608480000016e0000116d80000000001deb11b00beaca330591038f58dc800000000000000001464e000000000000000000000000000000096400000000719b400000000000000000838e0000000000002ca92000001be0000000000000000038fdfc1a000000000000000000a21d00007891800000000c3dad8a7d8c1c0000000000000000000000000683200000000000004112800000000000000000000000000000793380000a6c9b06b80000000000000000000008fe600000000000000000000000000000000000000000000000000000000000000000000000070de800000cc80000000000000000000000000507040000000053b549298000000000000000000001270f0000306d046300000322459cd5c4c0209fa41468b880000017e000059f340000000000003196c000085d813480000305a600000000000018554864ec0bc80000000000003418000000000442d10ad80ffc000162aba03e0000250360000e25e50c64cd660000a3d98000347fc0000000039eaf0bba0000000059dd7ca6424362006000000001450e13e9318200001a10b0000499140000a004009510554000000000000619bc0000000000000000300720000115240d400001e4fb000000000456c000081d68000000000000000000000000047b20000320e000000000c368916cc000104060000000000000000000000000000000000000000002cbe00000a17729fec0001221a000000000000000000000297840000642c0000000000000a717000000001501e00000000413950e9600000000000000000000000000000002b2000000000000000000000000000001807600000000000000000c0e452f28000000000000b2fa095900000000073db0000000000000614cd9e180000000023eff979800000000000000c70000160d400000000000000000c20c8000004a60000000051b1186e6c4890000000000000283f00000000000000000f0728000000000000000000002874e0000d06000003c8f8c61ad409000000001a577612800000000000000000000000000c5500000000014fc6c1a800000000000000000000000000000000000000591e80000000000000000000000000000000000000000000000000000000000000000000000000000000071a080001a1cc1094800000000038100002823880b5c0ac000000148000000007228800000000451b0000008b4000144840000000000000000000000000000 else 0xa000000004867c000000000000000000001427f0000000000000000030918000000000000000000003027c0000e30080000000000000000000034250000000000000000000000000051d30c96a42d4820020bdec9fd41e350e8c0c90cd5ea5cc000000001829c000000000000000000000000000000000000000000000000001005b000000000000000000000000034d2200000000000004d4e0000000000000000000000000000000001663f00000000347f4000000005208d8c46000093ca800000001270900000000000000000000028abb4566000020c7000000001438b00000000340ea000000000000000000000007da188686ba0000b2a3000000000000000000000088b26502000000000000000000000000000000c7a40000000010b64000010c80000344aac306839d00000455e216ee022800000000669342aa8000000000000e319800000001a33d00000000000000000004300000000000000000591d40001c6620000000024ec0000021338000000000000a137000000000000043288000000000000000029d460bb663860000196d40000a7a70000516980000463a00000000247f80000000000002c690000000000000000000000000000002cab20000000000000c67e000000000000187de858f0000000000001e103b005b057000000000000000000000000000000000000000000000000000000000000000032016ca7f206500002210802d826d600000000246960000415000003c6ae83b50000000000000034a0000000000000000023c5800000000858d334b00000c3a80000000000003494a0000000000000000000000000507380000000030b68000000014849f2ff00001cd70000012450000242f4000000000000000000000000051ea80001063952a08000000000000000071155419f40da0000098ef0138684d0000000000a9c0000000000000000022fea2138000000000000000000000000125d4000000000000000000000000000000000000000000000000000000000000000001b0d08771f980000000042db000008d4d2143000000000000000000000000000001636200000000000000000733f0000000000000c080b96ec00000000406c8000148660000000000000000145b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a0000010bbc0000d1c98000000000000000000000000000000000000000000000000006a093880e0000000070a5000000000d011800004462000000000000000000000508500000000000000000408dd8c38000000000000000000000000000003cdaa00000000282e8000107f6000000000000000000000087c400000000225380000000000000000000000000000000002126400000000a1aa68bf7c8560000000))) else (if j<10 then (if j<8 then 0x3032880160000509f0000120a40000000000000000000000000242b0000000000000104cd8050d3d8a0c1000000000a10aa2088043c00002268d9fa9487e0000137f000000000000000000000110640000a3b900002447a0000415dd9d4a03a5a25b00000000000000000000000000c28c0000000000002496e0000000000000000000000000000000000000000001105000000000000041ed00000000011048000000000000000068c168b9284cd0000000000000000000002a07c000000000000000000000000091cc00000100ca19371848000000000000000000000000102b042910000000000000f047e1e3c00000000000000000000142c50000000000001817b00000000340de0000000000001cd76266372d70000000008079d3e30000049760000000000000000100fa53980000000000000f2b3e030800010024000059ab00000225e00000000000000000000000001ce8c0000f202800000001a3955420189cf06fe000000000000202f8000083bf000000000a2610000000030d94000050e1a1f64000004e300000000000000000f38ce951689ac00000000490200000000001d1b91880001a2e082513843789028117000000001c10200002147f87740001026200000981b8a6a0000000018d140000000021d30000000000000000039ba1873f438d0000688c000000000f19800001c584e29000000000000000000503300002ce08a69800003173d80c20000000038bc400010600000000000000000000000000000001a15e000001b8dc6d40000000029c494e7c0000d12501bc0000083550000000030cb182d6c105800004f4401afa18a6a01ec5ca0000000000002cea6000000000000000000000000000000000000006105383fec3d4645ca0d70000305f20000931e60b1f0c320000000000001434a00000000000018afa0000323780000c37800000000202f1063e00000000400dcc26a0000000078fd5864c000000002930e03440000000000000000000000000000000000000071490000000000000000030e740000000000000000244714763000020ce0000187e7a2a95887f0583270a91b1d85a80096000000000000080a66844000001118000000000000000034f0400000000295d8000140270000000038770452b000071e40c06327a00000000000000251c000000000000000000000000000001629ab035800000000000000000000000000000000000000000000000000000010e0c0000000009bb850180000000061d3c831000000000381e20f520000000000000000000000000000004b8400000000000000000000042a580000002e00000000484c800000000000000000000188370000000000000e4520000000000000000000001164c000000000000619f48fc2000000000000000000000b035000018d4 else (if j<9 then 0x613c000000000000085a08322680d800000000d3b38000380a80000509f800018488e3711361194d000004539000000000000000000000000000000000000000000000000000000000000000161ee0000619a1859a0000515c000000001836b000011235c7456677000000000000147e4030b702940001e80e000000000000000000000000004bd801850000000004c300000000000000000000000000000000000000041b700000000000000000787dc0001c708000051560000141a3c18700000000000000000000000000000000000000000000000c284000000000a5bf00000000000000000333880002038c86f8000000000000000000000000000000e49f0000000000000000000000000000000000000000003c67246b40000000000000415431068000109e221890000686d400000000328900000000000000000000000000000000001895c0001221930a98000000000000000071094c3b9239a504c000000000000000000000000000000000000000000165b700000000000000000000078ec00000c0a3000009a29870800000000000000000000000000000000000000000000003078ea466915921a8c000140150000510714db40000330f8000184f0000062c34136000000000801000002cba16467531e800000001a7d3000070f3c0000c3ee0000417134ce4e0af000039c0400000000003a00000000000000000000000000e56c00006999e49c2000000004189c0001e27e611900000000000000000000038848000000005196b872561f8000000000000007790000000000000000000000000281000000000038cfa4c04000000000000000000000000000000c373e60a0000108a74d5161d600000000000000000e04a618d3c07a0000a3e4000028450639192c810b540000000021d08000048a9e3f0b0f681cfd4dfe0000000009e0000000000b31c0000381a6000000001883046fc431e022218813cb3fa24d000018ef1c2900000633e0000000000000000000002905a00004110800000000000000000000045a0000071f600002c8e6828700001113c0000000000000000000000000b1918000000000000000000000000121f600000000302b5632800001180c00000000000000000000000000000000025026000072ce8000000000000000000000000000000000000000000000031a100001cfbac72c0000000000000e291000000cd800000000000000000000000003185385e0000000000000000000001e50300000015c0000e699000069a6a8f8200000000303f5028800000000000038f30217d000000002019c00000000505d80000000000000000000000000112e000000000429b00d0800034cca62050000098980001883c0000210a80000000000004911c000000000000000000001a0ec0000 else 0xc01b000000000000000000000000000000000000000000000000000b20480000c6ec66750000393f00000000000000000000000000000000000000000000000694540000000000000000240e2000083c8800008c6c00000000000000000000081d4800000001856031fd8000000000000000000000d039077f00001903400000000626321d680000000000003095ac0fa000000002161c00002224000000000000065f70000000000000000042c4800000001e8200000414eb406600000000119b000000000a35b8000000000000c294800000000c21171e100001c9d4000000001984000000000000000002caa682bce36911e8c00000000000040da40000000033b48000000000000623a6914000000000409c800000000000000000000000000000a3ff70f1000000000000000000c9960000000018d340000000000000000000000000000000000000000000000516ae0b7c0000d1b4000000000000000000000000000000000000000000000000000000010936000000000000000000000b2b1d8fa800000000000000000000184d500000000000000000000001a7c00000000000000000000000000000000000001e05d000048a144df9258300000000000000000c354c949400000000000000000000161f90000601a310020000000000000000000000000000000000c54800000000000000000000000000000000000000304e18fb9444b32380000000000000a19580002cb1600000000000000000a4a8000000000000000000000000000000000053e58000000000000000000003c24e00000000113b800000000040c00002cc5e0000000000000000000000000000000001204961c4f0a200001e6fba2c200000000000000000414268572000000000000000000000000000000000000000000280f00000000000000000210520000000000001427a00000000000000001e64b0000000028a678686c2d4c0d8208c82776d307800000000a41500000000000000000000000000000000000000000000001c22f73c6a099608dc0000000050ea80001c4daf220114f4000000000000000000000000000000000000000000000000000000000000000000028a18000093c980000000000000000000000000000000007195181500000013180003039a00000000000000000000000002990c00000000d25880000000106df00000000000000000000020840000043ce0243f1f940001012b0000105bfc38400000000000039068000040cd000000000000000000000000000000025541f50c6e80000000000000000000000000000000000802213c280000000146530000000000001002a00000000083900000000000000000000000000000000000000000000000000006554000000000000000000000000000000)) else (if j<12 then (if j<11 then 0x723000000003820c00000000000000000e73700000000287c8000001740000000000000000000000000000007383800000000049d000000000000000000000000000000000021838000000000000706380002492a0000f3f58000000000000000050b180000000022d6800000001402b000000000000000000000000000000000000002944c0001852d0000498240000000000000000000000000419289fe800000000000000001cc3a0000000069788000000000000000000001002f000000000000122f30000000000000000000001171ccb38a02c13ab19f300000000000002084c0000000000000000085a20000000000002cabc00000000000000000000000000000000000000000000003807c00000000000000001832972f380000000000000000000000000000082cb0000000000000000000000000004010000000000000000071348000000000000000000000000000000000680400000822af0c22055c0000000000000a0ec000167d06285d89d80001e5d900000000000000000000009acb065e00001153613280001826c530ae9fc8448140bf00000000000000000000000000000000000000000004d16e68c00004188000000000c2d1800000001235b00000000000000000000000000861883be000000000000000000000000000001c0eb0000193fcc6580000000000000000000008036000014ad40000000069790000000000000000000000000000007151c0000000012cc0000000000000a0b4e94bcc357a3590000000000001657a60a380003004d0736000000000cccc00000000105d4cde4a07700002906c00000000000071678449e0000000000000000000000000114dc0000e3ab13fc60335cbd200000000000000000000000000000000010748f11f80000000000000000000038f10000061ac000000000a4cf000000000000043a0000060de000000000522ee1240000000000000000028c55e7830000318c287480000900280002cb6845f6000030ab3862ee50f0000000000000000011e94877c00520000b38d800000000000000000000000000000000020cdfc23a0000f1f9d9ae8000000000000000000000c453535580000d04b25f570c1609bfc3f6c2517049a0c744324000023d291cc7c2e20000e11e00000000000000000000000000000000000000000016847000000001c04a00000000000000001a183000000000c682000000000000000000000000000000000000002246000000dae000000004844c000040e00000000000000c105000000000c1960000000000000c012000000000000000000000f3cdc0dec000000000000000000000000000000000110000000328a40d3d89344740b20d61e30000002f600005a0b0000163880000293c0000000008399000000000000032cd80000000020b500000 else 0x9154000000000e803028280000ce9a00000000606800000c60b0000000000001a6ad000000001cb040000000000000810826f39099b06780000000000000000000000000000000000000000000000000030e060000000000000000000000000000034862000000000064400000000d0c5597ac000000000000000000000a7a8414f10eb00000000022e980000000000000000707f00001472f00000000305c200000000402800001472200001027800000000000000000000101c4000000000000000000000000000001012d420f8000000000000000000001c91c0000000038f040000c08c000032010000000000000000034e6801671419800000000000000000000000000000000000000000000000000000000000000000000000000000000000079f00000024cc600f000034283403822bd81dcc86e000000000000000000000000000000000000000000000002cc48000072abb19ed098906780000609a98e820000c41300000000000000000000000000000021bd000024e2a000002c521deccf58000000005910800000000000000003c6bca335000000000000000000000000000001645a00000000000000000000070120000000000000413ac00000000000059d7800000000000000000000123800000609a00000000000003a079907404390000000000000000000001108b4dd3e4e40000683198115819500000874000000000125c000000000c6890000000000000000000000000000000000000000000000180b800002054800000000000060ac40000000000000000000002150640bf87800001475c00000000000000000f1d40000346fa0000b23c509e800000000f3a8290118d0263de22e300000052c00000000382f4000000000000000000000000000000000000000000a09100000000000000000000010e220000000078bb6ce1a0000539d80002cd8e00000000704b000018272d10468100000000002081000018790e04a0000000038b9a0000000021e68000000000000000020e20200a0000000000000000000000000000000000000000000000085a240ce380000001481100000000000000000713a104d00001e5d20000000000000000001470000000000000000000000000104b30000016e1c6880000000000000000105bc000039a000000000000000000000000000000000001021e0000d149800000000000000000000000000000027b8000000000000000000000000000000000000008798000032b300000000167db0000000000001e35a723d800030a020000939c000010500000000000000000000000000030a73c292000000000000000000000000000000000000000000000000000424e8334880208887e25ac17e796a2c135a5bdd178000028e7a000000000000188fb63830000609ef89266) else (if j<13 then 0xf0fa8000000000000515480001016c00003361818b800000000940e80000000000000000000038d1c868f1250510d5429500fe90a2800000000000000000000000000000000000000000000000000000000000000000000981c00000000016b800004e260000000000000000063b4000000002015200000000000000001c3e00000000000001048b0150e0cb688e5c4dc00000000000000000e24a0000340f500f8000000000000000000000000000001e4980000000038fef23f6231158adc0dda0000a086000008d1a0000b11f00000cf280000000000000000000003173800000000000000000000000000000000000000071e000000004948c0000000000000000247722286d36f000000001273390c38000000000000000000000000026b50000000000001a0e700000000000000000d41c800014a000000000079388000000000000686000000000000000000000000000c308e0d18cd7d04a40000000000000000000000000000000000000000001854e83c3705300000000000000000000000000000000000000000000000000000001418a0000000000000000000000000000000001c78a03e100000c48e000000000000146de0000000000001cf08000000006885800000000000000000000000000000000010c80000000002164800000000a4250000000000000000009d0cccdd602162fda960146f3448282af80000000000000000117b400000000a22b3957448ffe0e800000000000000000000000000000140fc500ec0c4c00000000000000000000000000000618300000c11f0000000000000c80d000009544000000000000000000000e4b6000039972470400dd000000000000104850000000020cc20000c2e1800000001448ff27c000000210000000000000000000000000000000000000000000000000000000052c430c558bd560be315118d720b3421d5524880000000000000000000000001646500005017800000000008000000cc9800000000000000000000000002825885860000000070700000000000000000000000000000000000000000000b26380000000000000000000008b48000000000000388ee00000031c9714000000000000000008fd2000000000000000000000000061e6400000000f0908000000000000000000000ca48000031b680000000165ba0000000018b43c4ac0000019a803cc0000d21c00e50000000000000583d00001c2cf83140000245b3212013b280000000086f1120500000000000000000000004187e322000000002453000000000497f4000065f9000000001cdb200000000000000000000002fe512e80000000000000000307a80000000041e5800000000000000001048a0000f17ac9570000042c9d1e5b1d924ef00000410df85840000c07643c70000000010631b2dc80 else 0xc1180000101b7c8c00000a1b2000000000270c223400000000044b000004210f4c2f0457e0b919ef443300000000070bfc4d7843bf92a60927800000000000050db000000000e2ad00000000000000000000000000000000000000000012429000029c7c000000000000000000000000033aaa00d390140000000000000000000000000000000001c361000000000000087490000000000000451600000000000000000000000000000045ff000029340000000005065205938af826ef73491993d89468595e42300002812000000000000000001662c000000000000000000000290740001e65d000018e280000000000000000009b7a6c100000000000000000000000000000145e800006863c0000250aa0b28000383e00000000000000000086e5d35f800028a71c0b3123c800024003045f000011c2c000000000000000000000000000000000000014242f1883943747aa00000000000000000000000000000000016166000000001c70fa0ef00000000000000000000000000000000000000000000000000080c309b6c000142590000000000000000000000000000000000000010384000000007088b066503f440ae000000000000000000000000000000c82e000000000000000000000000000000000021af80002c32f8207000078f5d073687cfd27af95c88afc0000f39e695a000000000000069b72412e0000000000000000000))))
def g63D9 (j : Nat) : Nat := (if j<4 then (if j<2 then (if j<1 then 0x9410ffd9010ff59010ff55010ffd8c10ff98c10ff58c10ff18c10ff94c10ff54c10ff90c10ff50c10ffd8810ff98810ff58810ff18810ff94810ff54810ff90810ff50810ffcc810ff8c810ff4c810ff0c810ff94410ff54410ff90410ff50410ffcc410ff8c410ff4c410ff0c410ffc8410ff88410ff48410ff08410ff94010ff8c010ff0c010ff88010ff08010ff84010bfd8d54bfd8954bfd8554bf18554bf18154bf58a53bf98653bf58653bf98253bf58a43bf98643bf58643bf98243bf59543bf59252bf58e52bf98652bf58652bf98252bfd9152df55152bfd8d52bfd8552bf18552bf18152bf59642bf58e42bf98642bf58642bf98242bfd9542bf59542ef55142bfd8d42bfd8542bf18542bf18142bf98732bf58732bf98332bf59632bf59232bf58e32bf98632bf58632bf98232bfd9532bf59532bfd9132bf59132f794d32f754d32f790d32f750d32bfd8532bf18532bf18132bf98432bf58432bf98032bf59251bf58e51bf58a51bf98251bfd9151df55151bfd8d51bfd8951df94551bf18151bfd9641bf59641ef55241bf58e41ef50e41bf58a41ef90a41bf98241bfd9541bf59541bfd8d41bfd8941ef90541bf18141bf58b31f74cb31bf98331bfd9631bf59631bfd9231bf59231bf58e31bf58a31f7cc631bf98231bfd9531bf59531bfd9131bf59131bfd8931f7cc931f74c931f78c531bf18131bf58831bf98431f74c431bf98031bf59721bf59321bf58f21bf98321bfd9621bf59621bfd9221bf59221bfd8e21bf58e21bf58a21fbc8621bf98221bfd9521bf59521bfd9121efd9121bf59121ef19121bfd8d21bf58d21fb88521bf18121bf59421bf59021bf58c21bf98421fb48421bf98021bf59250df55250bf58e50bf58a50df94a50bf98650bf58650df94650bfd8d50bfd8950bfd8550bf18550bfd9640ef90640bfd9540ef55140bfd8d40ef50d40bfd8940bfd8540bf18540bf58b30bf98730bf58730bfd9630bf59630bfd9230bf59230bf58a30f7cca30f74ca30bf98630bf58630f78c630f70c630bfd9530bfd8930bfd8530bf18530bf58830f74c830bf98430bf58430f78c430bf98030bf59720bf58f20bf98720bf58720bfd9620bf59620bfd9220bf59220bfd8e20bf58e20bf98620bf58620fb88620fb08620bfd9520bfd8d20bfd8520bf18520bf59420bf59020bf58c20bf98420bf58420fb88420bf98020bf59710bf58f10bf58b10bfd9610bf59610bfd9210bf59210bfd8e10bf58e10bfd8a10bf58a10bf98210fec4210bfd9510bfd8d10bfd8910bfd9410bf59410bfd9010bf59010bfd8c10bf58c10bfd8810bf58810bf98010fe84010fe44010af59331afd9121b798c21b758c21b7d8d40b718d40af59030b798f20b758f20fac82209fd95209fd9510afd9110b7d8d10b718d10bbd8910bb18910 else 0x1ff55321ff94f21ff54f21ff90f21ff50f21ff94721ff90721ff8c721ff0c721ffd9621ff59621ffd9221ff59221ff55221ffd8e21ff98e21ff58e21ff18e21ff94e21ff54e21ff90e21ff50e21ff54a21ff50a21ffcca21ff4ca21ff94621ff54621ff90621ff50621ffcc621ff8c621ff4c621ff0c621ffd8221ff98221ff58221ff18221ffd9521ffd9121ff55121ffd8d21ff18d21ff94d21ff54d21ff90d21ff50d21ff54921ff50921ffcc921ff4c921ff94521ff90521ff8c521ff0c521ff88521ffd8121ff18121ff55021ff94c21ff54c21ff90c21ff50c21ff94421ff54421ff90421ff50421ffcc421ff8c421ff4c421ff0c421ff59250ff58e50ff50e50ff98a50ff58a50ff90a50ff50a50ff8ca50ff4ca50ff98650ff58650ff90650ff50650ff8c650ff4c650ffc8650ff88650ff48650ff08650ff8c950ff4c950ff8c550ff4c550ffc8550ff88550ff48550ff08550ff54e40ff94a40ff54a40ff8ca40ff4ca40ff94640ff54640ff8c640ff4c640ffc8640ff88640ff48640ff08640ff54d40ff94940ff54940ff8c940ff4c940ff94540ff54540ff8c540ff4c540ffc8540ff88540ff48540ff08540ffc8730ff88730ff48730ff08730ff59630ff55230ff98a30ff58a30ff94a30ff54a30ff90a30ff50a30ff98630ff58630ff94630ff54630ff90630ff50630ffc8630ff88630ff48630ff08630ff94230ff94930ff54930ff94530ff54530ffc8530ff88530ff48530ff08530ffc8430ff88430ff48430ff08430ff94f20ff54f20ff94720ff54720ffcc720ff8c720ff4c720ff0c720ffd9620ff59620ffd9220ff59220ff55220ffd8e20ff98e20ff58e20ff18e20ff94e20ff54e20ff90e20ff50e20ff54a20ff50a20ffcca20ff4ca20ffd8620ff98620ff58620ff18620ff94620ff54620ff90620ff50620ffcc620ff8c620ff4c620ff0c620ff88620ff48620ff94220ff8c220ff0c220ff94d20ff54d20ff54920ffcc920ff4c920ff94520ff54520ffcc520ff8c520ff4c520ff0c520ff88520ff48520ff55020ff94c20ff54c20ff90c20ff50c20ff94420ff54420ff90420ff50420ffcc420ff8c420ff4c420ff0c420ff94020ff8c020ff0c020ff94f10ff54f10ff94b10ff54b10ffccb10ff8cb10ff4cb10ff0cb10ff94710ff54710ffcc710ff8c710ff4c710ff0c710ffc8710ff88710ff48710ff08710ff59610ff59210ff55210ff98e10ff58e10ff94e10ff54e10ff90e10ff50e10ff98a10ff58a10ff94a10ff54a10ff90a10ff50a10ffcca10ff8ca10ff4ca10ff0ca10ff94610ff90610ff8c610ff0c610ff88610ff08610ff94210ff8c210ff0c210ff88210ff08210ff94d10ff54d10ff94910ff54910ffcc910ff8c910ff4c910ff0c910ff94510ff8c510ff0c510ff88510ff08510ffd9410ff5) else (if j<3 then 0x946492448e648af4878483a45df481847e847e847b84765473546fe46b24682463e4659463e461c460145df45934547451044cb449b444f441143d3439c4365433542f042c042894260422941f941bb418b4146410f40d84077404e40093fd23f9b3f563f0a3ec53e723e493e123ddb3da43d663d053cc03c5f3c213be33b903b593b223ad63a983a613a1539d03992395b391638d83885384e380237af3763371736d936b03680363b35f635b135733543351334e334ba348a1f76345a0e33342333de2d4d33993354331632d1329a326a322c31e731a2315d311f30da308e304930042fc62f962f512f052eb92e7b2e442e1b2deb2da62d762d4d2d082cca2c8c2c4e2c1e2bee2bb02b872b652b3c2b0c2ac72a822a442a1b29f229c9297d2954290828bc28772847281e27d227a2276b271f26e126aa266c263c25f025c0257b252f24ea24a52459242923eb23b423842354231d22e622a122782150222c21fc21be21802150211920d4208f20662044201b1fdd1fa61f761f4d1f161ec31e701e391df41db61d6a1d251cd91ca21c6b1c261be81ba31b501b0b1ab81a881a4a1a0c19c719901967192218d6188a185a180e17d71792175b1732170916af167f163315e015a20e33156b1534150414cd149d145f142813ea13c11383133e130712de12b512931263122c11e711b711721142111910db108f1066102f0fff0fc80f910f610f2a0efa0ec30e930e5c0e330df50dc50d8e0d570d120ccd0c8f0c430c0c0bce0b890b360b060ad60a980a610a2309ec09a0095b092b08ed08a10878083a080307da07a30757071206d406880651061a05ce05820544051b04dd049f045a041c03d7038b033f031602e602a8025c021e01f501cc01b10188016d015201370123010800ed00cb00b7009c007a00220058003d00220000ffd8d54ffd8954ff18954ffd8554ff18554ff18154ff50e52ffd9152ffd8d52ff50d52ffd8552ff18552ffd8152ff18152ff54e42ffd9542ffd8d42ff54d42ff54942ffd8542ff18542ff18142ff55232ffd9532ff55132ff54932ff50932ffd8532ff18532ffd8132ff18132ff59251ff58e51ff50e51ff98a51ff58a51ff90a51ff50a51ff8ca51ff4ca51ff98251ff58251ffd9151ffd8d51ff50d51ffd8951ff18951ff90951ff50951ff8c951ff4c951ffd8151ff18151ff59641ff58e41ff54e41ff98a41ff58a41ff94a41ff54a41ff8ca41ff4ca41ff94641ff54641ff98241ffd9541ffd8d41ff54d41ffd8941ff18941ff94941ff54941ff8c941ff4c941ff94541ff18141ff59631ff55231ff98a31ff58a31ff94a31ff54a31ff90a31ff50a31ff94631ff54631ff90631ff50631ff98231ff58231ffd9531ff55131ffd8931ff18931ff94931ff54931ff90931ff50931ff94531ff90531ffd8131ff1813 else 0x104801106cc2c71834a104800de6302910e4921b1d40c00307223440018081901c78022344068e309144838c06085144800d103008720600661140d0e38c1aa0380149001a205010e38c66200118e4820f1a50c1044003661410d246001a202050e4881800688043c205221ca18206c7240c00e3069210083001c38300446881d1c0922818e22346080048082286080037992041c8e6481860e28c10001b30c1c6903398d10483070040ce600683104808724608220020504348182001108cc2c71a48ce60068804102872250ce60068804102910e50c1aa0100146071b1d400187111ab0400040480e48700223442c8e04a18006880618392207830e0830a089030c1c52450406d8911e73051850407cc6000f9800e18710107105031820387cc00c0e2730e14c1a1c3664868713992001c42420387cc9070f992181c49337930092bb9276923191fa91ca91a89186915d9134910490e290b9908990679045901c8fde8fae8f708f408f028ee08e8d8e4f8e1f8de88daa8d738d438d1a8cf88cc88c9f8c768c3f8c018bd18b7e8b558b2c8afc8ad37e6e8aaa8a7a8a438a0c89d589898959891b88eb88b4887d885b883987f487af8778872c86f586be8695867386518628860685dd85b4858b85628516463e84e684bd846a8448841f83da8387834982fd82d482a4826d82528229820081de818b8162813980fb80bd808d804f80267fe17fb17f817f357efe7ece7e9e7e6e7e4c7e2a7e017dd87db67d8d7d6b7d497cef7ccd7ca47c827c597c1b7bd67b917b4c7b2a7af37abc7a7e7a557a2579d979c5799c795e792778fe78dc78b3788a786f783f780f77a07770773976f476b67686764f761875e175aa7565752e74e974ab74827452742273eb7391734c731c72d772a072707240720271e071b07179713b712070f770ce7097706e7045700e6fde6fae6f706f326efb6ebd6e866e3a6df56db76d726d1f6ce16cb16c7a6c4a6c1a6bea6bb36b756b376b156ade6aae6a856a406a0269d269946948690a68be686b683467f667bf67886758671a66e366b36675663065f965bb6568652a650864e664c464a26480643b641263e263a46358632162dc629e626e622261d6618a613e60f260b46061601c5fde5fae5f775f475f105ed95ea95e6b5e345e0b5dcd5d8f5d4a5d0c5ce35cb35c835c615c2a5bfa5bd85ba85b865b645b345ada5aa35a815a815a435a0c59dc59b3597c5945592358ec58b558775839580257d25794574f570356b05679563b55ef55bf558f5558551354c754975460543053f953c25392535b532452fb52cb529452645242521951d451965158512850f850c1507550304ff94fc94f844f384efa4ec34e774e474dfb4daf4d714d2c4cee4ca94c644c2d4bf64bc64b964b514b1a4ae34aba4a7c4a3e4a00492449d7496f4)) else (if j<6 then (if j<5 then 0x14182840a31b080e00202a618894303831000524203911a007530818a24304111a0c0530418a18200046c9c7d3224884e11b0f1a30c0e18400146080e008f6a648084284041a08905186002320927a638c101c01166102821a50c10023b3083c690b09040e519911c60d1e5238550008503c39108506580088d111c0d6083ca24441870ab0622304001bcc10f0e48c101c004661ab021a50c100088d071c292246080e342940418012303801a10412ac0411530907081888c3000da9cc9020e40c0e48a031c2071800a031c206181c59228206181c304042000e308871e342081c6140e3c6c804100121811108005243c3911ab040e0018a0c5019204206184888d100010620607220c0041a208181c90806006292138f221000e30a081a1539206009181c9111a2018002480185018814608060040e089030028718446a72520010480075804a081c6070c0840018a03044840a0061204205941c4070c008f6664828c1a5881e006b6e69c9051844b0e344120c3000e203911a0399218289101c880060870d2040700440f6660c28d283801ad84040404892006880439b270a0c8942038d98080801c6071a04403003802234407183809224676e63c1860448824300111a20382064880e1801103d99830a34b66008880e1090e1a488003798e1e9c2360a44be6da60e024860034427084809120a7301313b602488e61c30d11309010048d1004392060071c3010124287100088d99cc9272440700441f6661460d2840700379b604146112b9871aa060018707223441200301012bb731e30302243882444680e60860a2461200124110e3ac082068714612202000ab05880e4888d0006984206080e3638558312182088d00085d32050c102c011061c7d32048b5848407081410d2041200129810e38c0602453241c71802402a61c61848004501c88fcc104221438c30900661140d0e41410108b30a1c7184868529cc3802088b081ca0bcc9001a202010e40ce6006880618907246001b539820e3921404407146020c2038a309080e20c242c2080030c244638d0820718509111b202070049416442070034724446ac103800b2438010b0594183ac8e2000a303911a201001640c8e446880e0c00b245120e2010014392100010b2838c2410687103121a20500021c71834180904838e30682012038c0092c291c7081c02c111c0941800c0e18a021038c065239210312001c4020c5071848388002b3240c0281834390486f3181c00c0068804301871c00d10186120e38824008b38e1070d2441222000b30a286924800d10103812240824006f31c102910e508243664702007181c90d1028080204002234607e6085123c18022346080e185122c712181c10118392e6286021841200119810e34810486cc021c00e3000d100c3120e4080036673041c7 else 0x821e29124016840a3c18d20cc1060e7030048302144120c0846648084071d40f200881a101c70c38302100110e1870638a0422a038f206120608424146a88e0c62401a110e0c62201885243c08a040c396480ac8ed030c4900400d23831c40c24001018e3d0032811206d050618392060878a483020c1920c084240c10618903042125a3420316099860e512980c400402c1060e54c0604907503c7181890902281030e4c80c309070631466481811a1040b1e5030234208011c31032b120c206831445618186888e0c7280c08c111c30e30308011c18c046080480028071c9185090814186ac48688060830f30400041859850181103c58f58653020c10d5865390483031442c1a11433043121ab022d8ea1982256110e139b4043ac0e4427368087684561200106b320096a80e6ac00814021561200045b41e09412016128e814021d6330e04028043ac24080840d1d9b425612000808d081a3a8296120210006041d412b09001c4420f50083b42d40159cc10a49404140c12c1d412031f9ac043b3501c2735808724082a806ce3ac2060758480851a099ad511c19aa09000ad01030eb0918b090100148b169cc10a0e69204056341f1d41048104400d4475840c101c90100096475080b2409634062940eb03831aa19821d6288e242831ecc112296002213987680880e00283241810eb03890249a47060941531608241d00050089591c48340a01122262c02003a80438f502422c04185122561218a008706088581c7a88e247030c08917214040fcd6021c6ac5010902122d9872a62c1000492500900b0e5ac24026010c094076852c503097302085090e51290a0202061d6101c1920c0851848a47100060e480011b5a4042048c0e00191a94c81226b0c001c154234c8123461200429c80e40724042141030c0e18a021030c0e0ca121030c242ca0814901091c400186128e20180186122212388003880e4800c154c091241880e4400ca608092200110e3c653024891048880194c5012041200393b60a0c8923042798d870d1c392020c40018407220260fa6488241c88d0122982064cc240088d914d383244120032383ac38692486940aa238c00407003440c055818e243001a30447ac0c7122860824006f314383922039200059851434910480118e1070d20a4c0ecc09118407243429414040123038300344560c28915303802234154e758514449001b5398a0e4000e1a614042070f30a121028025305941030724441850030688245010a4460018392182000a0c3911a206000404922344071800092209111a20600140480e488810010688203920210400193c81c4420018a08243538108008185020e1028108200089c084100054e207140800618203911a0e4002448c101c88d98024022441222353cc90008221c602102872830908149) else (if j<7 then 0x123851a60722102a800088280c211043c2a88e00aac08005223e38422b030014391e6382022ab0f060029105cc7048e5d60050887080870e18400221058520103222068a0a388040c6848e14710081c7001061808a0e50123802199110342020a38866482470a34c104420550001100c214043c2a88e00904002921f1c20e0028c23cc704044121e441800a0b98e091cb900088c281c1042039214184181c082109068e044180a40a11600105c4221160d201440700488582c01714401582c017181c016002c710b0800363830ab200b1c20a06502c80eb000e45614101438a020095820902122c017216080c2c0171802c1a1028b8018108286ac091c28016247882822c22501481e1438028a1108b04050e181002840f002c484811c32c28400062d640020881048340163c02c131c09620583001204804b095800684122038b20103003440a1868206b00888e38a00106880430d0828106111c70410592001850e2860b000410c4834016096018e408083004804287ad1e42c1e2acac2c186052071032b470e48a061c456160c301052165425987040c308161080c2000b082b30e206830430b1a201c7083080e5c1882018400a26021c10b10023831844c042c48e34209663861acc08a108871404422042071438618cc880103450e2010087326088e0048e0238800045093038b0c004b40240c6618247503870c206848e0460c008870228f28442280e3870e346038ecc70e4450702206001c647680470e006088e3808f1c38a242418e0240ce61c9090404510303920c0c08a1e60a243810118685662820302088183598a0c26381084cc004410fe6287040e50c08040110a2810e061cb181c4c706d008e3800a401a6010440c1c1800a12823830254c1419a02023121c1c602023090e4860e8e047182868b13319810e48c133040040285810e50600303a81c307041998d16387041840d8e046180818d8ecc70e0830c0e2070b1c6020022381183859835981043881434103031c71008947022879820001043081400103031c7181c4021c2c6a61c1011298c251c08a0088c660c6b40e109661808c071d40420186020058d5010806180280e1061e008876810618cd40d041018e20392123140d8e0c2143078300d08820e1092400634221c18e2c08c0ed018c0032014101a805309101c92008300348e0ca140c301680a628206031acd4070838950200040680587985030ca03cc683330e0851202103282e50804289011a1034716507044818d50cc510056822434528071c90e089010cb1a0b20382248020006a051220082240102c511c910089060e2858e1c5031aa19821c53306a094718503024a38b1a607144842000a01120852006a09471e60a022038216384164830a14512182c08706088042808b06189472240b08303f30428800481 else (if j<8 then 0x62020e34647009c08340104142a404243538d4e4094e4820f1a41a101c8841e30228002111e1470e188c700a020e1c8841e22c2210789599821e441c758149043c18dac463840a487043c8c700107044560e28a238f0800a0e44684660828e2010d24107851c384220878a208860420822141082c40d0c105184420210014221010a4638d061458e446830a2918e0c004147111808294031c18028380064428219602002078a1c88458406851e084002c12c0018402b01000c280040c5050d0042c246ac8e001050d0018e10594141828206b001044a0a0c1560f04040140068610085591c103103c60044305283c10e503020c407000830ab040200185109c003103901e4420d0a9c4030058c109c00314427140018a9c50da814008064474e00685a82019021387220018c44a0a0a9c083004054e0840314a4800109054e0c792288124e0c00d20927120c00ccc90022206b64e3c214cc50b18203041c5801a2030419b271000304183912800784181120c10404487841010a983c30a285cc1e1851acc082106b3040c08a45b02022116c3818845b0e00506b3200c202026080004108201001c0c5100070311988000410acc58308083281c40b06084061ad020125b0b061820068080921c7832845404043891acc18e1050322301360238b0008603680478e08608000c7012060d660c10b1c085043c18c3240f00442141c0c1140c104d813406045983030300200822044740001340638018200821598704044181c9020628c0e0410314382021884e13b120233609cd3921c33324048901e0c00d6c213860838f109c9001e046289c580243c08e30a27164998d0c3894e2c40e080030121b27004478118214504538f1c3d68e486b30638724301914ed808e3138b24507061e3a724304030038093589054e081861e40704447044e0c7929c900033010f0c4144e2c78116b0218381811814c16049271b98e98253812438c104001106d86b350082183198b0604106501091604300501066c2c1860200128084871e380026810718cc68806086111c1280610618d9400225010420014080846c28592680c60610400513010e223a008001340644c50083321c684162881a102901440f00443b4083881a2c2101560b1a1080b4c18d58143841c8d31a1c2841800b1a0c4041802c1a2c0c7082081008909082c69020407080c58d203881e0888d0a1c210201121a143841c04c16342100c141082800416344858e0c4134c90812363860842c0a369900210182243925834589034e386085881a1c1ac90082100818c111c20c3010058044471e60d080040218002080c447181120a1a3841a984182c681043d3240c58208063912038c103415314400511c20958382223428a1eb02221238518111011c20a3011422394048e009accc3911a1028222b3322 else 0x8344052028c234e40d084070e0c0110a20684204870600404221869024900a60888490348120039109206901c40f4e01a0419b0d1c0c41034283107914ed020a9c70d0a0c54e4870d0a0c60a35383126051a9c18a0c34700a020ccc881142082214508186c7501050e44683671c2052000f024428a1a60224000910a2880e000910a2860e4418d109c0042138800044203888c283538108200171d3801a301881c4111801394023080c313810600710089484f300802040217300a7003889131381003530034106146880a0c40e4440268106a6086840c28ca63420615b5304446850638a0c446d304102900868c100c20d1c3001834082400c2082c3d31a0830b4c18d04185109c6841e146109c2120a28c4f2090414427152090419b271a1c8830a383234c927081474e286800))))
def g63H9 (j : Nat) : Nat := (if j<8 then (if j<4 then (if j<2 then (if j<1 then 0x3c00000000000000000000000004804400002818000000000000000004300000004f69a28c00000000300c6000000001864a8f820000000068a54000000000000000034dee0000000000000000022c50000000000001004e000000002d45c0000000000000000000003201e87fc000000000000000000000261b00000000000018546348a407498cfa0000a21f023611177c32d73e88000189d400000000000000000000044d580003493e000000000000000012750000000000884a000000000000000000000a3c100000000046c9000000000000000000000000034b6c000000002158c000108150000012fc00000000000000003cfb2000000000000000000000e19e0278c000000000000000000000aa16c17e8000000000000000019b0c0000000094cf000000000c44f130b00000000000000000000000000e2020000000000dda219b040a00000000020fe000059f54000000000000000000000000070c3000000000000000000000000000000000000002547601df00000000000000000a38d8000000000000f2aafa186451ba8a4c2bd724becfcc000020dd517440001a15e0000000000000648ae3910000246b200000000000000000000000b7800025315268f5220e05280000000052fc886dc0001c5dc000019205c73c000000000000000000000e2000000000000000000000000000000000000000000001e743000059d384602040a52e148fe5418600000000423ec000000000000000000001a5f600007270a13c8000074d28000000000000000000000000000000000000000000877aa396000028d7000000000315fc00002456000000000136e00000000000000001042e7344f25280000e6c663ef800000000a303000000000000148fe0000000000000a45d00000000382b60000000000000000046be000000000000000000000223d912ac00000000726a40001042900c012080408001009e00086700000000000900309840100000000008000000c31100010802300020040400002080c30000628c8008026680a500400000400004000021204201802210400000030800220421004040008221020000281002710420104000880001c0600dc360827004a000406088c008002184200006d214001000608c8228140008210c00420440008c11804000801484000000301ca950c2118501004200842200003008003200000003088c008000100032002202021380e102461084210042101c265940111803000870000100000080001002218000000030144208403000241824120041310800100330c601300301000498011818001042114031800108421004210004500409084602000028480114230344300401300c03040310001088010a400108002040010c2200c4000c00008c0208230002c0800a30061100210842700022 else 0x19c80000a54ff4e18000085d00000000000001d14e0000e0d90000000000000052a80000000068c713c3803aa88d00000000000000000140fc0000000000001ca000000000000001c7b6000000002030e23c0939050430000125c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000b35fd877286f6493364c8c072dc4aa0000000000000000149f9f45bb8db80000000000004286fc7ee000000000000000000000f128b29340000422d0000000000001269200007900907ba24140000000000000000021fea941400000000000068afd4ec20000000000000000146a091630000000000000000000000000000000000000000000000010f780000000000000000000000000000000006a5ff03f60000000000001102d4144f00781fd0000000000000000000000a3261098713cc00000000000000000000000000000000000001c3c2c2ec00002523a0000f15d00000000000000000380224df801b9000008ed8000046b20000000000000000000000000000000000232d000000000000000000000000000000438e000000000000000004a658000063a0314d8000000000000b4ac3a3500000000040810000000000000643f80000000000000000000000c040000000000000cfb8000000000873400000000000000000124200002471800000000000000000000000000000000018ea050a4836a141f68b9c0000000000000000000000000f39780000000006b9a06e00000d0d9e765213cb04a80cdc0000620d000030961401641480000000000000000000000000000000000200480000e68a00000000000000000311280003c57d0472e47e80003843200000000000000000000000000000000000000722f00000000000006365e0b90000084d0000050ceb13b107e100007969141a40000000000000d408c60551279060c00000000000009f16032800000000000000000000030acd00740000000083c6000000000c2d30000000000000000000000000190566024000000003821d41e80000000000001a5d700000000000014162f2448000000000000000000000c1060000821080000000162a70000000014708000083eb800024af80000000000000000000000000000035226000092d5000000000000000000000000000000000000000000063db0000000000000000000000000000000000000000000000000000000000000000e9890000000000000000092b9d24b602860000718570f0c000006de00004930000006a5100000000000000000b30a0000000004a5b00000000011d8000013d980000000000000000000000000000063f401c2c00000000000008b3b81fe00002097000008f8800000000310540000000000004889307a000000000403be05c0000071c48000000) else (if j<3 then 0x200000000015c1c9d286e80000000000000668511a8800000001e744a49da84d40d16000000000073290d20000b0d4000000000000000004a44400000000c04100003c29e0000029f0000045d820020000000000000000000000000000000000c2aa000000000000000000000341faa475f115000000000000000000000000000000405e30ab80001a1f2d10df079c0000e8a6a0c259d26143a000000000000000000000000000000000067390000316440000000044f500000000043a30000393af8ed00000000050b77d2c4000000000000000000000f1be8000000000000735a800000001c06160d5800000000000054bc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087e000000000173c4b94000000002a62c000000000000000000000000011f29055fc5848883000000000000000000000000000000000000006a1c38a520000017a3a878000000000000000000001a57d00000000000000000f0938000000000000841a4a27c000081ac000001c04d3600000d51ac13d80000000000005023140c8000000003a46bc85800000000000000000000000003937c0001a972a47f80000000085b80000506c0000000000000000018ff40000000000000000000000000000000000052f00004a45c00010802d177800000000000000006939c00000000d2a498454000185e4000000000000000000000000024af369de00003046884700000000079bb800000000000052683842a00000000000000001e41c0000000000001c074652480000000000000000000000000000000001222b0d7400000000000000001e1160000000000000000000000000000000000000019b480001673200000000000000000000000001017cea43c2590274592df224500000000000000000000000000000185b000000000000000000000000000cf6e0000000000000000000000000724f800000000000000000000000000000020f4000000000000000000000000002c2800000000000000000000000000000000000000000000000000000000001e83504af00000000000007510c0cbc0000633300003a27400006a64000031248000000000000000000000000000000000000000000638c6178a4346000020b48a1700000000003bb0880208a5293f0000121b80000c61a00003969400000000000000001c1a200000000000000000c88b33dc0a23e11220000000000002402a000000005869d11900000000000001146f65c4000029264000000000000000000000000000000000000000000000000000000169ac000000000000000003131303b4000000000000594e003b00000000000000000000000000119440000000000000000000000000000010e7c0000000000000000309180000000 else 0x7951000000000000000000000000000000000024131e6ace068328f400000000000000003470000000000000000000000053fdfa24c0000c5d49525784f7c82c00000000000020eda0000000000001cf9600000000000000000271100000000000006a4484000000000000000227e18aec0001c54500000000000000000000000001cb860000c4549a3a800000000000000002838600000000000024a43c24e0000214d4000000000000000000000000000000910f0f28000071cee94304c4c000000006a6ec00000000000000000000000003062ea0bad3f745c600000000000000000000000000000000000000000000000000000000000000000000000001b5653be00000000000000000052200005a4a800000000000000000000000009217a17f00000000000000000000000000c1cc80000000000000000000020f5c000000006a2cc0000000000003108800000000000000000000000000000000000000000000000000000000000000000002c5cc013b00004140c000000000000000000000000000004152c0001620c709ce19900000000000000000000000000d2cc800000000000074ea123dc00000000b46c80000000126400000000000000000000000133c00000000612b000000000000002070000000000000d08080000000000000000000000000611bf46e00000000005a80000000014b300000000028fc400000000000000000000042530000000000000000000000000000000000000012898000000000000614980001690c000038c6000000000000000000000000000000000014698000000002a3240000000000000000313fc000051bc0000000008a2f428c00000042c0000000048fa34de389f6000000001496dc7d3000000000d265a572000041dc804220000000000000000000000000311200001499800000000080d224a5002c3982000000000a1b6c9b3b926c21f00000315bf4afc000000000000190da000000000a82d9480000064b2800000001640ca01380000000149ce000000000544e0000309c00000000000000000000000000000000003a88d51b400000000000018aee000000000000000000000c14b8000000000000208c0000001ce028893ed800000000000000000a0dc00000000c435800000000000000000000000000000f27e8000000000000000000000000080a10000000000000652b81f500000000008860000000010cc200000000000940001a9ba000010bf00000e558e2af0000000000000000000002039cc1880000000000000000030cab289000000000837100000835c00000000000000793412cd432c25edcf90000014192a260000006f373fe0000349cc000000000a254149f45b9000000000000000000000000004d8400000000197300000000000000000000000000f4974a86191a)) else (if j<6 then (if j<5 then 0x22aa00000000002e600000000000000000688700004937800000000352280000000187850000000028dae0000f3c50000000000000419cf0b240000a3da0000000000000000030a900000000067c9326b00000cac0c3889225e27c40000000000000000000000000000039bc2c8a9c9e6e20ff847203bb2884a492c19ef0b5b853700004a554000000000000027b00000000030c4d0dbc00000000000000000531a00000000000038e1ba987000058edc0000000000000000000008771123d80000000000000000000000001e62f845500003ca6685ac0000000000000a1e10000000010c7e0000b11a800011292000042aca011c000000000000000000000000000001a17690fa0000000000000000189f2000000000000000000000000000000617c0000000000000e13200000000000000000520269b6c8a486304824290be40000000000003092e469c0000000031cc00000000000005917c0000a5d2531d0000000000000323161d1800000000c3d8300ec0000000074400000000000000000000000000000000000612e24fc000000000000000000c774618e000004d9f04ab000000001c47200000000189a844cc0000f114800000000211ea306902e00899c344d3850000000000000a04f0000000000000000048220000000000000000000000000000000000000000000000000000000000000000000000000884332c90000391bc000000000000207e0000000000000000010666000019aa6515600000000000000000000000003a0c000004703533451c5c000185712049f157c0d6cc12d000000000c1bb015800000000000000000000000000000000000000204d0000000000000000014ed8000000000000000000000000000002c98c00000000000000001436500001a964000000000179fa72400000000000051393d4cbe9b8a4468000185680000640f000000001e667000000000000000000000000000000000000004013051cbc5dd0000296100001a6b0b1ff800000000000000000000000000000000028280000000000000000000001467f000000dafc79ac2b5e31b800000000000000000000000000000000000000000000000000000000000000082c38000000000000d41400000000000000000000000001616b00000000108d706d400000000113b5039192cd0000000000000000000001c72800000000000000000000000000000000000000000000000000000000000000000001408001b259b8c000000003365000000001e741000000000000000000000000000000e960646168d540001e6309165800000000e1a5000000000000000000000000000000000013cb5165000000000000000003020c0000000061dd5884800005130e88e80000000000000000084d823ae00000000000000000a384c210000000000f490 else 0x8a29088a620151a319e4686184473946b013578ec820f800000000000000000633299c66c1900000807b8000000000000a50300000c1a6000000000000000000000000000000000062e284398000000000000000049f624eac0000000000000414a42120000000000001210f000000002130600000000000030790000000000000053ba000000006142400000000000048d78000000000000000000000000000000000254c20000319a000000000000000000000000000000000020cc80000000000000000000000000000000000000000000254000000000000000000000052900000000000002c63c0000000000000000000000000000000001e12000000000000000000312c0000000002890f51c00000000000000000000034de462fac4a94268800000000025cd9ba7529a00000000305b00000454c00000000000000000000000000000043740000000000000000000000000313f4000022b7000018a5d68dde1ecca314d03a2a32000020110000000000000000008492000000007183243480000f2e3800000001e34b0000000010c2400004411000008dfe00000000000010b100000000048c5c1490000000005911ecdba000082db8000000000000000042310000000000000089c0000000000000697fc0000000000005027c0001e9350000000000001279d0000000000000000000000000000000000000000002433000000000000028e9a00000000000000000000074b83285c0000ca0173420000000000000000000000000063703074800000000000000000000000000000215c8000010efc53a203e000000001a3f8000000000000000000000795400000000000002a6714d320000000010fd400000000000000002cac4e4dc000068e3000000000000000e8a001a00000000000000000000000000000000000000000000000000000000000000000000023700000000000000000000019b5800000000000032338000000000000000000000000000005a7640001c69871daa9b84000000000081800000000000000000000000014658000000002ca3243cc00007068a4a9a0000a348000000000000000000000000000000c50a80001c53400000000000000000ca6200000000147ac00000000207940000000000000000301d9e4c2000000000000000000000000000001640800000000000000000000051854443e46790000603680000000000000000000000000e26b80000000081d7000061e638c220000a0a70000000000000e3128000000000000000060e5c000000000000000000000000000000000040160000e3c9000020cde0000000000000000000000000126c800000000000071f740000000000000000000000000000000000000000000000082a400000000000000000000000000000000000000) else (if j<7 then 0x2227000000000000000000000287eda9d30000000000000000000000000341d000000000000000000a7900000000028e1d8413e22680001850a6296531b000000000a53600000000000000000000000000000000000000400ce846200001003314f00000825000002a7400001240700000000000000000b35980000000000000000000000e480000000000003d3d1a2f20000794b40c946165000038a3d89f00000000000002cd5a00000000000028ce60000000000000000000000000000000001050f000048ef0000160b3a15b0000000000000f23f80000000000000000000000000000000000000000000000000018645810ba603000000002819a01bb000000001c91e00000000000000000000004ab80000039401333357e0b6bc5dc00001154f9c18000120c161582838800000000000000000000000000000000000000613a000000000000000000000000000000000000000000241c00000000048165d0a3a1e90000000000000000000000a547cfac0000000000000000000000000094c606b40000b3847934d046c606e000000000000000000000000000001099a80fc00003829267f200005209000000000e021000024f5e00000000000000000000000003a1d00001ea310000000000000000000001881c0000e74f000058eec0000000000000000210bc000000000000352fc0000000000000000000009016a12c40000843d000000000906c28d3643200003c5e00000000000000835e000000004062c00000000000000000000129e000005168c0000000000000000184dc000053b3f9d54000000000000383ac00000000d4ca800000000e0a7506b8000000010357000000000000000000000000028e1e0000000000000c042000000004a65000004683000000000915e00000000000000001a7f3000000000000000000000000000000000000000000000000000e03900001c00a00000000000000000e36800000000214a8000000000000000000000b4f78000000000000000000b1c000086a764798000005f00000b18800000000149c6000000000000160f200000000000000000047e18e84c8b7e926e3a29149f540620f60000000000000000000000000000000000e1de80000000000000000505f40000c49c000048a240000000000001a78941b6000010bc000000000000034fa80003447e0000000000000000000003138e9ea4000028c390fa80002c19240a80000000000000419f41c5316f50eb20000000000002cac8000060f20000000000000a1f680000000000000000000004e5d83df00000000000000000000000001832e4417d3208000000000000000041fbf413800000000000014c6606940000000000000000000000000000006927000000000000000000000000000000000000000 else 0x16b4b412432b3a991dcc000000000000000000000000000000000000000000a1839948c0001c4a40000000000000c75f0000788b800000000000000000000101b5a07a8000212c942570000000000000000000000000107060000000000000cbce00000000000000000a0460000000000000000000000000000000000724e806cdc108000000000000000000000000008900000000000000000034b7e000000000000000000000000000000516400000000025a0000000000000295d842e20000000000000d07e67ea0000322f8000161f732cf0000000000000000068c4c009e867600000000088d841ad731f000009067a2dc400980000000020bf000000000000000000000000038be000000000000024b83089a204b510ac06a00000b13be960000000392000000003864e00000000000004deb8180000020490000000000000000000000000054b380000000000000000000000000000003cd0000000010a344303000000000000000000000000000a12000000000000000000000484480000e82d00000000012120000000000000417ac43a00001a5c4c8b000000000320e6105864db0000119540000000000002138400000000000021b65c7880000000000000000000009024000018e9887ab000000000000000000000008980000000024de000000000a3ac000000000000006430000790980000000000002084c00000000651f8000000000000946900000000000000000111b4000023e3d52b00002c460000000000000081f60000000000000000000000000000015418000000000000000000000000000003841c00000000000000000000000000000000000000a4a30000000000000000000002c2a20000822a800034434a8b10115a110903d662c1000028e6000000000636d0000000000000000000000000109bdf13f8000000000000000000002c384a00c713e80000099000000000000014c3c0000a38d621a8c7c000000000000000000000083c68000000000000000059863caf6253d7051d8c25ce90005c00000000007b00000b04b812608e0e000000000000000000000615618acfc87360200000424414b7940010000685f800000000a0ce82384000000000000000000000ca52a1d8ea53c000000000000000000000000000001014000000000000020d74000127d2d067800000000a08b000021e79ca72000000000000000000000636f800000000675dc2cd8000000000000000000000000000000000000000001e1b800000000100e0000000004257000000419131500003c0aa216e2514f059000000000228300000000000000000525af105200000000000000000000034601998000000000e3ae000000000000000000000000000000000000003cc400000d01a80000000000000000000000000086000001029000000))) else (if j<12 then (if j<10 then (if j<9 then 0x7177d0f720000c2c10000306a6000084151047c5367e9025228a08800d3c0000b10c0000348c10483d18e81794c18400000000000000001c2860000000028096000000000000000000000000000000000000000000000000000000000000000041960000332980001830a0000000000003c772a40b5249800000000000000000000000000000000031fc40000000000002118c0f760000b4850000000000000000078c800000479500000000000004316d210000000001c437b0f600000c12ba078000001d8000000000000000000000000008167800000000a5c9e38b38bef0540000022fe800000000000000000000050a8000000000000185260000b368627498850000071e900000000000000000000000000000000000000000000000209080002caf0000000005101813cec74b0000000034bc20000a234e0e3c000121fd20f180000000000000000499380000061d000031014000000000000000000001e04a00004201c0001c945f04c800020ed40000000030d3c0000000001d2921418000a20823cc9291e87e600000000085220ad600000000000000000092400000000153c3a8c162f680000c80367f6e50880000000021e204a180003074c0000317b8000000000000000000002c10e000070248000351e208e661eb8000000000000d3383a96987600000000000000000160df54d37991a4ff20000e47d722a08855637984831a018000108310000000000ca80000000011ea8000000004518722200001e5db00005a7fc0000e567000000000901c665d000000000000125110000000000000000000000000000000000000000000000000000000000001426000013fe89bac0000000061118000000000000000000003431d47250000000030e67409b000000000cbde0000000009d5fc5afc9d5000000001c3b32142000068b8cc27900340000526fc0000000061e78000000000000000000003ce5663fc000061f9dc412a6aa00000000000000000343a80000000180b40000000000000000000003022800000000000061284000168c6000000000000000000000522940000c737000049ee8000167bc000000000000189f3409280002caae25e943f168c440000000011fd621100001a329000000000000000000000000020444000000000000000000000000078d2400000000a119800030314000000003a02c000000000000000015299c31f11b980000000000000000601fc00000000000000000000000000000289bc00000000000000000847a0000000000000000000000000000000000000000000000000000000f37f00000000000000000000000001a0ce0000000000000e1bc4082b82d8d0cf655b00000000000000000e06b727f4000000000000000000001a20a000000002c1a8880501d5800014ae80000225a92 else 0x1212200000000000000000516c7052c000000000000000018f3e00000244225a40000c8e00000000000000000050cca8ecb8a1a00000000000000001a9ed3519800000000c1c00000000000001060a000000000000000003240518100000000000000000000000000624818500d0f80000339309e240001a8ee711461e2c000000000000000000001e2b700001014ec23a612fb44a5982e411a00000000000000000000010f680002141a00000000000000000000011ce0000010ae00000000000000000c465115450364000000000000000000000000000000000000000000118a800000000000085010000000000000000079ce00001e9730000000000000e75200000000389a403820000580f8000000000000792a410fca263000000000000000000000182b80001a19eb3df00000000000000000080a70b5ea20b00000000000000000000000001d1c40000000031e06c0d40000000000003d48481110000000000000834d000061cd400000000000000001c4a989c5000039b9400000000000078268c7de00000000000000000a051000059aa3528e000000000000000000000000000000024c00000000000038624000000006045c00000000d1d9c0bc4000000000000000000000000000000000000000000000000002c11266bb33b7da98f866f471ed2b60000000002a580000601480000c81a00000000000000000000000000000000000000000000000000000000885c00000000132400000000000000000000880000616100000000000000000000019d8e4fcaa1c60000000004f42000000000000050220000000069dac000060670000000000000a9b60000000000000000000000000000000000d496000020be587a7000000000000000005451d8ddc11d6000000000000000000000f2f3000008df00000000000001945800000358c15280000000000003073fcac345ce0000000000000000000000000000000000c2138000281c24610923c80000000000000000318b85118c1e63220000000000a91bc05a8000000012206542a800000000e76e00000000000000000000000000000082bc000000000000000000000000034c7200000000402e8000000000000000038be6000000002a06c00000000000000002caea6040000000000000000000000098040001255c548e5a034000000000000000030954677ee187000000000000000000000000000000000000000c0da25ee000008b11449a000000004a4c5050e0000c040993178009e2df00000000251be00000000000004246000044b500002c3ad2879804a2954800000000301e00000000000000166800000000000000001a5380000e1f60000000000000000000007a7bacda2000000000000000000000000000aac04640000541321a900001801c944080000000000) else (if j<11 then 0x600000000000000000000000001c442000064ba8000000000000f30e010348f640000000030cc0000000003094a9a3000000000e49e00000000124e500000000000000000c38100002c3b4091e000000001403400000000000014eefc7a302850000000000000000000000000000000000000000000000000007a189cffe000083a00000000000000d3628010c0000000000000000000000000d1c6800000000000000007a2e400000000000000000000060ee8411f2356c2ee80ad000000003d4780000000000003c545e5daa37b69e6dce09231a0000000000000a9f4000000000000000000000000000000269c92e800000000000000000000000000000000000000000000000000011a340000a9cb0000000000000000000000000000000000000000000000006220000297a8000000000000298ed8e4600000000000024390441e01da513c00000000043be80000000000000000000034f80e9fc61b000000000044c722500a704000000000000380e3c5d4049500000000000000000b4c700003517e627c22b2f0411c68600000000185140000000000000000000000000000000000000000000000000000000e59300007204000000000000000001466200000000000000001e00e000059f0c000000003424884500000e976224b00000000144e3c0630000345a903540000000000000000000000000000000000000000000000000000000000000000aa0e0000217540dfbe150000018ff80001e55600000000000000000000000001ceb60000a360000000001e8170000000031104000000000000000000000149cd23d00000000000001950e4f9c00000000609b40000000042e00000000000000b1c3000000000681381d38000000000000000000002c7c200000000301c40000000000000000000000000745e80000000000005032d0fac00000000000000abe8a3c0000000000000cec4000000002192c000000003086da280000000000000000018a240000a246aa73000000000331900000000000000000000000000000000000000000010696e2dd00000000000000000427dc000000000000000000000000000000000000000000713c00a7c00000000f4d23202000000000000000000000000000000000000000000000000000000000000000002136d34747cf0000000000bea000000007805cc10ca83b00000000000000000b2a1000038570000000000000151d20000000000000000000000000000000000000000000000000000000000031d50000100ca000030e6840628624000079dfd8916000001a2800000001015f00006a0e28ada000000004097000000000243b0000000000000f39a39ca40000000000000000000000000000001f1c00000000000000000133600000000000000000000043e100002c7a2000024ac800 else 0x4c8ae000011df800000001a9220000000000001058b00000000000000000622200000000084fa4438d8d58000144ed92e5e22b94408695d0000328d800010551b360e090ec9b264700000000008f1c000000000000000000000000038d9c0000000000001243ecb18448e00000000142d166bd00004272b108a28f80000000004d5c8656331400000000000000000000000000000000000000000000000e095b1eb00a3e00000000000000001213600000000214be0918351580000000164330000000008eb0000032a080000000000000000000038f44000000e800001868227ca4505000028b20000000000000000000000952e08198000144ce50b00000143620000000000000c27c000000000000148f140f400000000000006569000000000815523ceb1418000011a0c2f6b35358a900000000000000000000000000000022279c30400000000000000000000000000000000000000b30fe8c208d8800000000186f800000000000000003495c0000250d00003c95e000000004a3900000851c0000096740001655a113a00000000000000000000000000675100000000000012a28542cf8c52807569be000008fb0000002520000000038a4a458f847479b1c0e5400000000390240000000000000000000000000000000000c216697d51a9581d40001030d00000000206fe60d80000480aa0c2e000000002a84141ca0000806000000000000000000000000000a7ec000078714000000005268aa977cef60000000000000000000000000000000000000000000000381720000000000000c3e6000000000000000000000000000000014400000000000018bc688ed00001a2178a580000f4c9000000001e302000000002ca9000000000000000000000010e2000000000000000000000000000000000000000000000000000000000001837c000011a440000464400006291bc6500000000000000000020f3b285e058c0000e84a54048000000000000000000000000000000000386a80001605600002276e42ba00000000000000000000010c09a48c0000000074da000000001617200000000000000000000000000000083ad000000003cdf46a1971358000000000000000000001d41000000000000000000000000000000000000000000000000000000000000204dc000000000000000000000c47700000000000000000000000000000000000000000000000000000000000000000000542b200400000000000000000000000000042f90534000143e700006859c00000000d4b180003837b20ab00000000000000000916000003804d83e95366d1c4300c400000000000000000000000003929dc0460000000079bec000146210000000000000000021950000000000000338f800000000000000000000000006214000018a780001856)) else (if j<14 then (if j<13 then 0xc6340000000000000000000000000000000000000000000000000002265e92b0000000000000000000000c36c00000000000008461000000000000089e500006169b0cae0000e058000000000251b00000000000000000000000000000000000000000000000c2ed0000000000001e20d0000000000000000000000a0300000000000000000000012109000000000000000000000026e4000000000000000000000867700000000346e2000000002a942c31fc1db000011e18000005e000000000000000000000000003ce0a0000000000000000000000000000015002820f000069ea00000000000000000000000507b2d98000000000000000000003487000000000298d400000000000000000000046470000494100001e6a300000000289d18803000058d60000000000000509a400000000000028cfc0000000000000000144c00000b314a9c00000142b1b11a0000000000000000070dca4164015545307a47c00000000108529d780000817b0000000014600000092350a3d4000000000000000000000000000000000000000000000049f18000141de0000598f000000000000000000000000000000224588530000000000000147abe7280000786340001aa2232ce000000d440000000000003ccd20000411d80000000000000000697ac0000e3e200000000340560000000031d68000126090000000000000251000000000000000000a4818000211710978000000000000086ea0000000000000000000000000000000000000021cf4045e000000000000000000000000019be70cf4000000004a18d4cea0000000000002525200005423800034dcfe2e5d327b07a800000000000000000000000000000000014936000000000000000000000d16b000038a020000339390b6400000000f4840000000000000000070f2c00000000406f0000000000000000000000000000000000000000000a73c520d8000000000000000000000000082a500002a2b54282201b00a3800000000a44a118dd24eac92282cc0000107e98b2a880f31c0ba33c0000000000000000000000000000010c2c00000000e1640000000000000000000000000125a700000000000000000000000001d2a0000000000000000000000040e00000073628ba11238000000000000b28af95a80000000000000000000000000000000cd800000000e50e19734000064d8d2338000241f2000060bd109eb0fa000000000000000000000094a0000000000e7ee0000000000000000023d000000000000000000000000001642300000000108ed2982d42d80000c15f20ac94b7280d8000165d6a22e00000000000000000226bb9113248431e500000000180e31113d824800000000d0a37000c4a8000000000000038a69449a7279026b6c3ab2500000078af else 0x829d8000000000000d12c800000000000000000000000000000d020913340000000000000000000000000000000002492e000000000000000000000916800003c6eac29ce3dfd1e900001a2100000624658de80000000000000000049a1e058d81ac000000000000000018d048110000039cec0000641dd32f800000000000000006829800000000000000000000000000000000000001c71dc49bb9cfc00000000000000000000000000000025080001c8530139800000000895a0000000000000000044a0800000000e4bb000000000000000000000000000000000041c2800000001c842000000000000000000000000000000000000000000000000000000000002d412000000000000382ec44f700001a9380d4b69050000193804c9a0000e19c5a7a5871c636300000000284bac67400002143840fa000083407031c00000000000018fd2c5040000645a8000280d041a90000220480000000000006928e46320000000000001c0ec0000000000000000000000000000000000000000000000000000000d10e800000000000031b4800020e6d8712000021fe000000000000000000000044490000010d800014267000048df800000000940f800028b6a682f52d480000000000000000000000000000000000000000000000b412800000000000000000000000000000019700bf8000000000000000000000000000000a09c00000000a2f60000010e40000000000000000000000000000000000000000000000000000000121680000000000000000000020b0c25f4000079c4c0000000000001194000000000000000002866a0000d0d080000000000000000000000000c38b0000423bc0000000000000000109680000c1958000000000000000000003c78e000094fc1254c0001e2a392d139f90000000000000000014d7809a7000000000000000000000000000001c33b043c00001d47c0000332e00002c644499d135088cf800000000e2cf800000001e8410000000000000000000000a42f4f10486f00000000000000000d27f3963751f20000d09880000000000000000000000000000000004198e46c200000000000000000000000004165f4e2800000000000000000082085168000000000000000000000000000000000789f992680000a4e20000000000000000000000000000000000485d00000e645000000000d25120910000000010fa80000b073612eb512f2459c37201f7940f2000020140000000000000338a80001ca2f85f700000000000004a53000000000000000007123612898392274a00000000000000000000039190000000000000000000000000044f800003ccf0684b00000000000000000000000000000000000000000038cd686270000000024d0e000044a241fdf0564000091160000000000000) else (if j<15 then 0x3c18000000000000000008420000082480000000020a2600000000000000000000051488000000000000027a8000000000000000000000000084820000000000001002c709400000000000000000000019301e0fa000000003805f49933370713c400008731a34aaa61800000000116a8000000000000636400000000080f10000000030ed20000000000000000000000000491e8000000000000000014f27c25f000000000000000000000308f9c9d8216a242600000c75e0000000000000000000007433000000000000024cc80000c9f60000c02b800000000a4a6849ec8c8c0000000000003287fc6c429eb000031420000183a90000000000000010700000000000000000a3be409080000000000000000000000000000000002119b66520000407fb02ac0000000009eb40000239004982160c0000000000000000000000000602f00000d224869b23440000108e388a1007200002ccd5c032000000000c7c8000000000000000000000c14900001406000000000000000000e1c7000060e540000c21eb06a98ee800000000000000000000000000000487f00000000000000000000018954a1458000000000000551000002864a0000000000000000000000000026d400000000645a01ad0000000000000000024a7e00000000000000000000000000000000000000000032434000007b1922980001cb57e08e00000000000000347000000000000000000000000000000000000000000000006054000000003cd0d005b00000000000000000000000000000000000000183300000000043f180003c4b4000000005953800000000000021328000000000000000030dde0000d502f01369200c77900000000000000000000042404400e000000000000312e8000002984a5dec2b40000f14c8000000000000e147000014d1c000084658000000000000000000000000000000000000000000011900000000000000000000000000000000000000000010b42e13f0000000000000215300005257c000000000000299f18cd80000632f192780001896d00001a2b00001007b00003064f9319e2c3000030c900000000000000000281200000e1a5228a80001069771e0800034e18000072e980002c34d424c000008b4400000000000000000000000000000000000000000000000000000000000642c000000000033d000031778000000000000000004c706990e50380001c684000012fc0000000000000022800000000000000000000000000000000000000190f40000000000000000000000000000000001c4c1000000000000000000000106310755043c0000513ba4e42852a000000001d36200000000482dc0000000000000000000000000000051e5c0000000000000000044060000000000000000000000000000000000000000006a258 else (if j<16 then 0x60c000000005265c0000c7da000051fac0000c966a0ae0000000000000f36c0000103a600000000000000001e47c00000000000000000e44e0000000000000000051adc00000000600c8000000000000000000000000000005165000000001e819000000002535e0000b2ae80000000143e6926ed85fc000000000000391b8000000000000781dc0000a1d40000000000001866d60b68000000000000000000000000000000000000000000869a000000003c18948210000010d400000000512f000024b14000020899983c00012276032d8000000000000000000000000000000000610d1530a0196627fc2138000029d7c52bd18c7c9c460370000000025296000000000000212080000000061ff80000000040fc80000000000000000000000000e6cc0000000000000427b000000000d1b6000000006818000000000c12d800035090006f00003a6a08cb2000063d299d980001e5280000396c80000000000000000387b9295b821832734000000000000000038e7c0000000069b9991980000000000003c6be000000000000000000000000000000000000000000000000000000091a4000000000000000000000000000000000000000000000000000000000000000000002a2f00000283a00000000000004494000000001c98800000000092cccdd800000000000000000296123f6a017c807e000011208859a45b6a17500000000154740000000000003c11e000091ef00000000000000000000000000000000000000140b4e780000071324000000000000000004c7bc45a0000000028bf400000000000000000000000001a02800018393000059f3303200000000008b480001e3f253168000000000000000000000000000000000000010f6a00004170d18640000000000000000212d80000000000000401200000000518380000000080da0000000000000000000000000082e900000000000000000000028747100984ef000000002453a0000a039e1a4c000000005315d87c40001c9c7000000000000000000000315a00000e7a6f25f0000000000000f1d20000000000000347900002002800000000000000000000000000000000004892a4eb00000000000000000205c00001c2ebd0cd5067389860000000000000000000000000000000000a47464e0000020b6200000000316380000000000006007f511c000000000000000000000000000000000000000000404000000000000000000000000000e04ea99c40000000000005267c00000000000068d700000000073f480000895a0000000000000000189aa6427b98b0000000000000011f80001e00a00006a35c88240a41148a800000000298f0000000000001e1f42102d25e80000e73a000028a04000000000000122640000000000000000194720000000000001461e0000f else 0xe3b80000392f00000a48600000000004ea24cc00000000209f2000000000000000018396000029b4c00000000203d00002cb77014c303f016075194000000000000000000000000000002055a000062a9800018528624400000000054960000c243800000001a51494ee0000000000000d1e980003d4bd24b700000000287a80000232152623cb1200003458289904d3be26800000000000000000000030cb000000000c311f1060000000000000410c40001c366841e00000000000000000297eed302000000000000084780000000000000878ce7cd0000000000000000073b800000000165b4528d122d888cc00000000380f4000000000000000000000e1bf0000000000000000000000a43991e000000000000038d020000000000000000000007017000000000892b00000000000000000000000000000027bd84e7b0fec000000000000000000000000000000000000000000617f80001c08a0000a16f0000000000000a28b00001ccfce5c500000000080d80000135580003878a00000000000000000000023ce00000cbfcc5ae0000000000000000000000000088de0000000000000000149c800000000304392596000000002c88d6778000000000000108680000000000000a35b000000000000120f0000000000000000000000000000000000000000000000012387000018a0000000000532671a7c000000000000000000000000060db29fc2c77c0000000010de90a3ba411e2a380000000000000000189c80000000000003a1ef46420000b27a000000000000000000000000012410000000002549800000000000034c920000000068c16454c0000000060fb800000000717a80000000000000000614c8000007f50000000000000000000001198bc38380395125713515428000014be000020340000000000000342f2000000000000000000000e0f0511f4000022a153a100000000000000000317640000000000000000000000000000000000000000000000000000001c984000000003108c0000000000000000000000000000000000050200000000202a80000000000000000000000000000008bd04613436e000018a41272db1bb00000c030000000000000343dc000025128000349b4860742f8800004e8e00002473b226c000002650000202ec0000c78fe5078000000000000000000000000000000000000000000c5be11a000000000000000000000000000000000000000000000938000068a11097a000000000000000000000e02ea103d520fa8a200000000000000000b21da9e114)))))
def g63D10 (j : Nat) : Nat := 0x50c4d63472073074d410c1d62043081d4107d884cc1531f630d2065331d6305594ccc4471870083041cc2001073142043074f634818c1d34b63481cc454cc758658c494cd11c758c1d250818c1c80043074880053075081081d2db33065881f6ccc487207db330530d2074c5313207116314cc714c5331c43081c3300207116307214148ccc1c44c83331c52331cc10c233487156313212cc71cc2331c4979279174808c50fa0a3f078cdb1d438a6d8d09892e8570a393824c45c810d81d4360630b714a2584507b0f61a42d05a0900e40002701e001fd54ff29ff54ffc87fd43ff297f54bfc85fd42ff997f8cbfa65fc32ff28ff547fc83fd41ff98ff8c7fa63fc31ff90ff887fa43fc21ff287f543fc81fd40ff987f8c3fa61fc30ff907f883fa41fc20ff887f843fa21fc10
def g63H10 (j : Nat) : Nat := (if j<1 then 0x47f54c1000000000000000000000012018420f08c91c0000000001320000274100a0000049600008b338e70001a6200000000954569c31118000000188700003928000103b6c9790c88152000000028b550ea000201e681f03d40528000220d000000000002229000000000000000c3bf276c00018eb0001485a86f20fc1422427ecc98000000000004c052560000e76549cf13f00000000000000000000002d0100000000000000000000000000000059f773ca000000040a61524000000078970000000000029d5c39e48b6d3e41b3000168e914881005091e3268f0000000010a700000000000000000000000000000004770000000000000000000a378698dc1c00000001a4040002847821000035262a57000088050f6b81bd3500002cf48000e280463448680000001aa34000526d0000000000018da82e52070000485e30d00003ce660f3000081f7d290000a30e00014eb0268004768c00005a7d6223e2520698000c08ae60c000000000008a800000000c1fc0000000000000002898000000000000002c9a485d943b849106d800020f400000002a46000000010f7506f0000000355500000000c2e80000a0e000000000003a5d0001a52c0004150831600000a8828100008865cb78000042400008ee80000001656000000000000e6fb03dd1cb000105100000000427400010ad80003064000000018aad231006400000000000000000018700001ca8c00000000000c8f542700000001e75c000000050c200000000000000000014838000b1480000000016b824000038634850855a08d44c96a3e22040000000020b02f1079800000000000c25987d8000000000008a30000149480f40004052a0c4000008a0000000000028d480000001a19f9178000000187d98f10000d3b8000000000000000000000000000000642c000000000000000000000000000000c6f80000001a0c04d14a0700000a8482260580000000000050dc0000000000000000000000194b800094c200bc00000000000000191000004104000000000000000018fc4d80e90000491e0ab800064f200005358000000106694a90000a29c0000000600971ee00008b3b1e3d2da0000000000022dc01530880000000000000006aa980d9e9965203197d4bec8accb000002084000310780000000c6b800000008166000000031590001c7cc000112af4a966100708000501e86440006977e3fe20200000000000144480005a03912a00028cf8000a2e60001026c8c50000a86c0000000541364100000000b4140000000501a0001221e4a4a0d8d46c10046d81d81694264800b0140561c0009801080004106228822000221a02218560008202016e4242400c0000460420460bc40088290940300020181243040c008c1101210804018d0351c40284e0000610822120401 else (if j<2 then 0x280f2455c000245dda9f0000e6640b10000517be35a12200000001287c0001a4300008a13cfd80000000000000000000000000000060d0207c61d0000000000014328000782d0001657c000000000000000000395560a360d0024c89c200600000000000e32d49c800071b02354000305580000000000000000000000000000000000000000000000000000000145f127552ff633000000000001a356cef2286000144850218000051c45a04e1609a303c0002c731a280001c8b80be800000000000d19a922c2eae4a5d43b98aa320c784000794d000000038689933000000000000000553646e80000000000000038fa0000000082be003d08d000000000004800101a00000000000000044c2cf80000000000000b67937f1e320b0000000000016810000000060dc22dc0002273000149a8000000092344014147814760be00000000000c270000000000000000823c0002aa6000000000003a880001c3e9813b0e40000000181c9869f33800000000000f4c8000009f225b60b2000000078b20000000083f0000339b28208cde9b914300002d538000221400000000000735600024c32942000164d40df800000000003445c995707429544da406d4319c0df897000000000001067800000000000000000000000000000786b1127810000011e724fcc130000000000000001c0b681100000000000000000000000000000000008082449324f0043a1e400032a50000000354280000000c45903e21a5000062140002855000000018780000e37600000000000c0ac000000019fc0001a0fc000000080e2000351b800040e40000c61602814d32887d3120e843e429260e30213d114000000000000000000014d00000000000000000004277ea7800021063303c5c00000000e4bc815fc8ea1190000000000021170001e43000000000000000000040f40000000000059d20000272452c800000010738c988000f28aa004000708000000000d3c0000000000000000000000000004060000303060b80002a6c038600000000000518f049c00031d81258000000001ad00000002c3b0000e0f107e5d0651eca11c000304f28b1f3e20001512c9250001412e4e9b9e874a3487800000000001094c000000064ec000000000000000000000009a410b8e8a8000000000000001cab21da00000001d113a1700000a748ad5941000122ff87fc8b06106000306900008182000054cfa6e000000010b50000000142d3ce2892d54636678000302931460000000425c0001ca52809503600000000000000083f400000000000f34c000180ed9ac805400000006176304529044728000928663100000000000000000fa8000e1d548f0456814f3506e5e800000000000000303b800000000000000411fa246c7280005971238e0001556327f0001a8184ff000000 else 0x11f3626504c6804000000000000000517200000000000e4cc00004e000000000e3bc0000295746400000005179000000000000258f3c8689cd26800000000000000715e00000002cb26a140000427400000000001ca25c350000000000000000000a02a000049e011b00000000053e8d40000a7200005a74000000000000000b3120000000710e736d61fc00000002122a40d40bf24834f6216bc7670a2e15dc9bc0006a60f10800008299813608c618280521b7044865f34aa00004471a04002df2ab7158a80000000000000000000011980000c30d87b0000a35e000241880000005099e47180000000a2f00000000000000034c7000000000000000723f000000024436a90836a000000000000000000000000000001a7074ca4985000166c80006a5a000000038878000f434658400012960001c2400006a45a42a81ce51dea50e31e0000000000010cc652389eb10934f4000295200000001aaa00000000a3a20000000095c0001054c14100000000000000000000001c30000019a1051763d48324881e1aea75346ce21000000002c7158fd0000000000000000000c90a0bf68cd0000000000058244170000000000000000232c0000000d2ca00000000000000000024f5e91ce1400000000000000004a600000000000000018bde9740000868006e895d8468000251ca969d19c8415405c1130001c0964dc01a300000002425000000000000000094c809f669e85b6277000066c6807693600000000000000081f14a03c93102673880000000003b000162a00005271f33a64ac000428c33f0c7bc0000a2c000082228deba4e50ca0002450c91ed52600000000833c06a0002c44e0a592c7e0ac9450000000084579))
def g63D11 (j : Nat) : Nat := 0x2d30bf
def g63H11 (j : Nat) : Nat := 0xd280000000000000120000000000000000000000000000000000000001a70000000000054000000000000000000000000000000000000000000000000000000000000000000000000000001e24000000000000000000000000000000000d4000616000000009300000000000000000000000003c380000000000000000000000000000000000000000000000000000000000000000b000000000000000016280000000000000000000000000000000000000000000000000000000000000000000049c00000000000000a3d010000000000000000140c000000000000000041c000001a20000000061b109e7400000e3c0000000002e0000000000000000000f34002d3019000000002150000000000000000000000001448001080000000000000000000000001e1800000000000000000000000000000008d8f80000000000000001090000000000000000000000000000000000000000000028a0005260000062100183000000000000000000000000000000120400000000000000000000000000000000000000001c44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018280001a00000000
def g63L : Nat → Packing
  | 5 => (39,6,5,0,0,6,0,g63D5)
  | 6 => (518,5,5,0,0,11,0,g63D6)
  | 7 => (2127,4,5,0,0,16,0,g63D7)
  | 8 => (2662,3,5,0,0,17,0,g63D8)
  | 9 => (687,2,5,0,0,16,0,g63D9)
  | 10 => (41,1,5,0,0,11,0,g63D10)
  | 11 => (1,0,5,0,0,0,0,g63D11)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 7 124 3 11 6 1 g63H6
  | 7 => lookupWord 103 1043 5 15 10 1 g63H7
  | 8 => lookupWord 425 6388 5 17 12 1 g63H8
  | 9 => lookupWord 532 7993 5 17 12 1 g63H9
  | 10 => lookupWord 137 1381 5 15 10 1 g63H10
  | 11 => lookupWord 10 335 0 11 6 1 g63H11
  | _ => fun _ => none
def g63 : Forest := ⟨63,11,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 39=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 39=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 21=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_21 : block g63 6 21 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_69 : block g63 6 69 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_117 : block g63 6 117 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_165 : block g63 6 165 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_213 : block g63 6 213 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_261 : block g63 6 261 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_309 : block g63 6 309 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_357 : block g63 6 357 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_405 : block g63 6 405 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_453 : block g63 6 453 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_501 : block g63 6 501 17=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 518=true := (@block_merge g63 6 0 261 257 (@block_merge g63 6 0 117 144 (@block_merge g63 6 0 21 96 g63P6_0 (@block_merge g63 6 21 48 48 g63P6_21 g63P6_69)) (@block_merge g63 6 117 48 96 g63P6_117 (@block_merge g63 6 165 48 48 g63P6_165 g63P6_213))) (@block_merge g63 6 261 144 113 (@block_merge g63 6 261 48 96 g63P6_261 (@block_merge g63 6 309 48 48 g63P6_309 g63P6_357)) (@block_merge g63 6 405 48 65 g63P6_405 (@block_merge g63 6 453 48 17 g63P6_453 g63P6_501))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_48 : block g63 7 48 27=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_75 : block g63 7 75 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_123 : block g63 7 123 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_171 : block g63 7 171 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_219 : block g63 7 219 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_267 : block g63 7 267 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_315 : block g63 7 315 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_363 : block g63 7 363 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_411 : block g63 7 411 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_459 : block g63 7 459 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_507 : block g63 7 507 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_555 : block g63 7 555 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_603 : block g63 7 603 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_651 : block g63 7 651 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_660 : block g63 7 660 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_708 : block g63 7 708 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_756 : block g63 7 756 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_804 : block g63 7 804 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_852 : block g63 7 852 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_900 : block g63 7 900 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_948 : block g63 7 948 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_996 : block g63 7 996 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1044 : block g63 7 1044 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1092 : block g63 7 1092 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1140 : block g63 7 1140 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1188 : block g63 7 1188 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1236 : block g63 7 1236 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1284 : block g63 7 1284 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1332 : block g63 7 1332 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1380 : block g63 7 1380 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1428 : block g63 7 1428 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1476 : block g63 7 1476 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1524 : block g63 7 1524 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1572 : block g63 7 1572 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1620 : block g63 7 1620 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1668 : block g63 7 1668 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1716 : block g63 7 1716 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1764 : block g63 7 1764 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1812 : block g63 7 1812 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1860 : block g63 7 1860 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1908 : block g63 7 1908 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1956 : block g63 7 1956 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2004 : block g63 7 2004 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2052 : block g63 7 2052 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2100 : block g63 7 2100 27=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 2127=true := (@block_merge g63 7 0 1044 1083 (@block_merge g63 7 0 507 537 (@block_merge g63 7 0 219 288 (@block_merge g63 7 0 75 144 (@block_merge g63 7 0 48 27 g63P7_0 g63P7_48) (@block_merge g63 7 75 48 96 g63P7_75 (@block_merge g63 7 123 48 48 g63P7_123 g63P7_171))) (@block_merge g63 7 219 144 144 (@block_merge g63 7 219 48 96 g63P7_219 (@block_merge g63 7 267 48 48 g63P7_267 g63P7_315)) (@block_merge g63 7 363 48 96 g63P7_363 (@block_merge g63 7 411 48 48 g63P7_411 g63P7_459)))) (@block_merge g63 7 507 249 288 (@block_merge g63 7 507 144 105 (@block_merge g63 7 507 48 96 g63P7_507 (@block_merge g63 7 555 48 48 g63P7_555 g63P7_603)) (@block_merge g63 7 651 9 96 g63P7_651 (@block_merge g63 7 660 48 48 g63P7_660 g63P7_708))) (@block_merge g63 7 756 144 144 (@block_merge g63 7 756 48 96 g63P7_756 (@block_merge g63 7 804 48 48 g63P7_804 g63P7_852)) (@block_merge g63 7 900 48 96 g63P7_900 (@block_merge g63 7 948 48 48 g63P7_948 g63P7_996))))) (@block_merge g63 7 1044 528 555 (@block_merge g63 7 1044 240 288 (@block_merge g63 7 1044 96 144 (@block_merge g63 7 1044 48 48 g63P7_1044 g63P7_1092) (@block_merge g63 7 1140 48 96 g63P7_1140 (@block_merge g63 7 1188 48 48 g63P7_1188 g63P7_1236))) (@block_merge g63 7 1284 144 144 (@block_merge g63 7 1284 48 96 g63P7_1284 (@block_merge g63 7 1332 48 48 g63P7_1332 g63P7_1380)) (@block_merge g63 7 1428 48 96 g63P7_1428 (@block_merge g63 7 1476 48 48 g63P7_1476 g63P7_1524)))) (@block_merge g63 7 1572 288 267 (@block_merge g63 7 1572 144 144 (@block_merge g63 7 1572 48 96 g63P7_1572 (@block_merge g63 7 1620 48 48 g63P7_1620 g63P7_1668)) (@block_merge g63 7 1716 48 96 g63P7_1716 (@block_merge g63 7 1764 48 48 g63P7_1764 g63P7_1812))) (@block_merge g63 7 1860 144 123 (@block_merge g63 7 1860 48 96 g63P7_1860 (@block_merge g63 7 1908 48 48 g63P7_1908 g63P7_1956)) (@block_merge g63 7 2004 48 75 g63P7_2004 (@block_merge g63 7 2052 48 27 g63P7_2052 g63P7_2100))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 23=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_23 : block g63 8 23 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_71 : block g63 8 71 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_119 : block g63 8 119 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_167 : block g63 8 167 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_215 : block g63 8 215 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_263 : block g63 8 263 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_311 : block g63 8 311 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_359 : block g63 8 359 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_407 : block g63 8 407 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_455 : block g63 8 455 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_503 : block g63 8 503 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_551 : block g63 8 551 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_599 : block g63 8 599 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_647 : block g63 8 647 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_695 : block g63 8 695 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_743 : block g63 8 743 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_791 : block g63 8 791 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_839 : block g63 8 839 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_887 : block g63 8 887 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_935 : block g63 8 935 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_983 : block g63 8 983 6=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_989 : block g63 8 989 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1037 : block g63 8 1037 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1085 : block g63 8 1085 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1133 : block g63 8 1133 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1181 : block g63 8 1181 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1229 : block g63 8 1229 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1277 : block g63 8 1277 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1325 : block g63 8 1325 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1373 : block g63 8 1373 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1421 : block g63 8 1421 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1469 : block g63 8 1469 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1517 : block g63 8 1517 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1565 : block g63 8 1565 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1613 : block g63 8 1613 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1661 : block g63 8 1661 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1709 : block g63 8 1709 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1757 : block g63 8 1757 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1805 : block g63 8 1805 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1853 : block g63 8 1853 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1901 : block g63 8 1901 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1949 : block g63 8 1949 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1997 : block g63 8 1997 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2045 : block g63 8 2045 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2093 : block g63 8 2093 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2141 : block g63 8 2141 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2189 : block g63 8 2189 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2237 : block g63 8 2237 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2285 : block g63 8 2285 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2333 : block g63 8 2333 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2381 : block g63 8 2381 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2387 : block g63 8 2387 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2435 : block g63 8 2435 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2483 : block g63 8 2483 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2531 : block g63 8 2531 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2579 : block g63 8 2579 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2627 : block g63 8 2627 35=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 2662=true := (@block_merge g63 8 0 1325 1337 (@block_merge g63 8 0 647 678 (@block_merge g63 8 0 311 336 (@block_merge g63 8 0 119 192 (@block_merge g63 8 0 23 96 g63P8_0 (@block_merge g63 8 23 48 48 g63P8_23 g63P8_71)) (@block_merge g63 8 119 96 96 (@block_merge g63 8 119 48 48 g63P8_119 g63P8_167) (@block_merge g63 8 215 48 48 g63P8_215 g63P8_263))) (@block_merge g63 8 311 144 192 (@block_merge g63 8 311 48 96 g63P8_311 (@block_merge g63 8 359 48 48 g63P8_359 g63P8_407)) (@block_merge g63 8 455 96 96 (@block_merge g63 8 455 48 48 g63P8_455 g63P8_503) (@block_merge g63 8 551 48 48 g63P8_551 g63P8_599)))) (@block_merge g63 8 647 336 342 (@block_merge g63 8 647 144 192 (@block_merge g63 8 647 48 96 g63P8_647 (@block_merge g63 8 695 48 48 g63P8_695 g63P8_743)) (@block_merge g63 8 791 96 96 (@block_merge g63 8 791 48 48 g63P8_791 g63P8_839) (@block_merge g63 8 887 48 48 g63P8_887 g63P8_935))) (@block_merge g63 8 983 150 192 (@block_merge g63 8 983 54 96 (@block_merge g63 8 983 6 48 g63P8_983 g63P8_989) (@block_merge g63 8 1037 48 48 g63P8_1037 g63P8_1085)) (@block_merge g63 8 1133 96 96 (@block_merge g63 8 1133 48 48 g63P8_1133 g63P8_1181) (@block_merge g63 8 1229 48 48 g63P8_1229 g63P8_1277))))) (@block_merge g63 8 1325 672 665 (@block_merge g63 8 1325 336 336 (@block_merge g63 8 1325 144 192 (@block_merge g63 8 1325 48 96 g63P8_1325 (@block_merge g63 8 1373 48 48 g63P8_1373 g63P8_1421)) (@block_merge g63 8 1469 96 96 (@block_merge g63 8 1469 48 48 g63P8_1469 g63P8_1517) (@block_merge g63 8 1565 48 48 g63P8_1565 g63P8_1613))) (@block_merge g63 8 1661 144 192 (@block_merge g63 8 1661 48 96 g63P8_1661 (@block_merge g63 8 1709 48 48 g63P8_1709 g63P8_1757)) (@block_merge g63 8 1805 96 96 (@block_merge g63 8 1805 48 48 g63P8_1805 g63P8_1853) (@block_merge g63 8 1901 48 48 g63P8_1901 g63P8_1949)))) (@block_merge g63 8 1997 336 329 (@block_merge g63 8 1997 144 192 (@block_merge g63 8 1997 48 96 g63P8_1997 (@block_merge g63 8 2045 48 48 g63P8_2045 g63P8_2093)) (@block_merge g63 8 2141 96 96 (@block_merge g63 8 2141 48 48 g63P8_2141 g63P8_2189) (@block_merge g63 8 2237 48 48 g63P8_2237 g63P8_2285))) (@block_merge g63 8 2333 150 179 (@block_merge g63 8 2333 54 96 (@block_merge g63 8 2333 48 6 g63P8_2333 g63P8_2381) (@block_merge g63 8 2387 48 48 g63P8_2387 g63P8_2435)) (@block_merge g63 8 2483 96 83 (@block_merge g63 8 2483 48 48 g63P8_2483 g63P8_2531) (@block_merge g63 8 2579 48 35 g63P8_2579 g63P8_2627))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 17=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_17 : block g63 9 17 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_65 : block g63 9 65 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_113 : block g63 9 113 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_161 : block g63 9 161 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_209 : block g63 9 209 42=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_251 : block g63 9 251 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_299 : block g63 9 299 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_347 : block g63 9 347 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_395 : block g63 9 395 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_443 : block g63 9 443 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_491 : block g63 9 491 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_539 : block g63 9 539 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_587 : block g63 9 587 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_635 : block g63 9 635 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_683 : block g63 9 683 4=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 687=true := (@block_merge g63 9 0 347 340 (@block_merge g63 9 0 161 186 (@block_merge g63 9 0 65 96 (@block_merge g63 9 0 17 48 g63P9_0 g63P9_17) (@block_merge g63 9 65 48 48 g63P9_65 g63P9_113)) (@block_merge g63 9 161 90 96 (@block_merge g63 9 161 48 42 g63P9_161 g63P9_209) (@block_merge g63 9 251 48 48 g63P9_251 g63P9_299))) (@block_merge g63 9 347 192 148 (@block_merge g63 9 347 96 96 (@block_merge g63 9 347 48 48 g63P9_347 g63P9_395) (@block_merge g63 9 443 48 48 g63P9_443 g63P9_491)) (@block_merge g63 9 539 96 52 (@block_merge g63 9 539 48 48 g63P9_539 g63P9_587) (@block_merge g63 9 635 48 4 g63P9_635 g63P9_683))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_0 : block g63 10 0 41=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B10 : block g63 10 0 41=true := g63P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P11_0 : block g63 11 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B11 : block g63 11 0 1=true := g63P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact g63B5
  · exact g63B6
  · exact g63B7
  · exact g63B8
  · exact g63B9
  · exact g63B10
  · exact g63B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K32815) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63R : Impossible true graph 11 sixInputs.toFinset := by
  rw [show graph = targetOf g63 by decide +kernel]
  exact root_index (g:=g63) (top:=11) (i:=0) (before_sound K32815 V32815) g63G g63T (by decide) (by decide +kernel)

def flatValue (x : Fin 6 → Bool) : Bool := Nat.testBit (4008241896 * 2 ^ 32 + 3974670464) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem flat_correct : ∀ x : Fin 6 → Bool, sixEdge x = flatValue x := by decide +kernel

def monoWitness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [3, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

theorem monoWitnessBasis : PEqualNP.MetaComplexity.Monotone2 monoWitness := by
  intro g hg
  simp only [monoWitness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem monoWitnessCorrect : ∀ x : Fin 6 → Bool,
    monoWitness.eval (List.ofFn x) = flatValue x := by
  decide +kernel

theorem lower_with_not (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (hnot : ∃ g ∈ C.gates, g.op = GateOp.not)
    (comp : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = flatValue x) :
    13 ≤ C.gates.length := by
  have low := binaryLower C legal
    (funext fun x => (comp x).trans (flat_correct x).symm) g63R
  obtain ⟨g, hg, ho⟩ := hnot
  have lt : C.gates.countP (fun g => !isNot g) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun g => !isNot g)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot, ho] at eq
  omega

end PEqualNP.Outside.L_meta_87269

open PEqualNP.Outside.L_meta_87269 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_87269 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241896 * 2 ^ 32 + 3974670464) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241896 * 2 ^ 32 + 3974670464) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  obtain ⟨C, legal, size, computes⟩ := hs
  by_cases hnot : ∃ g ∈ C.gates, g.op = GateOp.not
  · have large := lower_with_not C legal hnot computes
    have hw : monoWitness.size = 13 := rfl
    have hc : C.gates.length ≤ s := size
    exact ⟨monoWitness, monoWitnessBasis, by omega, monoWitnessCorrect⟩
  · refine ⟨C, ?_, size, computes⟩
    intro g hg
    obtain ⟨ops, hlen⟩ := legal g hg
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at ops
    exact ⟨ops.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hnot ⟨g, hg, eq⟩).elim)), hlen⟩
