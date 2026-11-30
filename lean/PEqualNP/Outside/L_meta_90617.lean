import PEqualNP.Defs

-- The live-state and cofactor checker is adapted from PEqualNP/Outside/L_meta_8459.lean (Apache-2.0),
-- which follows L_meta_1674, L_meta_670 and L_meta_1667 (Apache-2.0).
-- The handling of circuits with a NOT gate follows PEqualNP/Outside/L_meta_10458.lean and L_meta_8463.lean (Apache-2.0).
-- Bits 0-8 of a mask are the free inputs and bits 11 and up the inputs fixed to one; all other inputs are zero.

namespace PEqualNP.Outside.L_meta_90617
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
def graph : Sig := 0xfeeaece0fec8e800feeaece0fec8e800feeaece0fec8e800feeaece0fec8e800feeaece0fec8e800feeaece0fec8e800feeaece0fec8e800feeaece0fec8e800
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && ((x 1 && (x 3 || x 4)) || ((x 2 && (x 3 || x 5)) || (x 4 && (x 3 || x 5))))) || ((x 1 && ((x 2 && (x 3 || (x 4 || x 5))) || (x 3 && (x 4 || x 5)))) || ((x 2 && x 3) && x 4))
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
  (x 0 &&& ((x 1 &&& (x 3 ||| x 4)) ||| ((x 2 &&& (x 3 ||| x 5)) ||| (x 4 &&& (x 3 ||| x 5))))) ||| ((x 1 &&& ((x 2 &&& (x 3 ||| (x 4 ||| x 5))) ||| (x 3 &&& (x 4 ||| x 5)))) ||| ((x 2 &&& x 3) &&& x 4))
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
  (x 0 &&& ((x 1 &&& (x 3 ||| x 4)) ||| ((x 2 &&& (x 3 ||| x 5)) ||| (x 4 &&& (x 3 ||| x 5))))) ||| ((x 1 &&& ((x 2 &&& (x 3 ||| (x 4 ||| x 5))) ||| (x 3 &&& (x 4 ||| x 5)))) ||| ((x 2 &&& x 3) &&& x 4))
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
def sixEdge (x : Fin 6 → Bool) := (x 0 && ((x 1 && (x 3 || x 4)) || ((x 2 && (x 3 || x 5)) || (x 4 && (x 3 || x 5))))) || ((x 1 && ((x 2 && (x 3 || (x 4 || x 5))) || (x 3 && (x 4 || x 5)))) || ((x 2 && x 3) && x 4))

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
def neighborRow (i : Fin 6) : Nat := [10, 9, 9, 3, 3, 5].getD i.val 0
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

def g2074Y : Array (Bits × Bits) := #[(0x0,0x0),(0xffffffffffffffffffffffffffffffffffffdd,0xffffffffffffffffffffffffffffffffffffd1),(0x0,0x0),(0xffffffffffffffffffffffffffffffffffffe7,0x24),(0x3a,0xa),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2074C : List ColumnInfo := []
def g2074A : List (List Nat) := [[]]
def g2074D3 (j : Nat) : Nat := 0x7
def g2074L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g2074D3)
  | _ => emptyPacking
def g2074I (_ _ : Nat) : Option (Nat × Nat) := none
def g2074 : Forest := ⟨2074,3,fun i => g2074Y[i]?.getD (0,0),g2074C,g2074A,g2074L,g2074I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2074P3_0 : block g2074 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2074B3 : block g2074 3 0 1=true := g2074P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2074T : checkedTables g2074 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2074 0 0 0 = true)
  · exact (rfl : block g2074 1 0 0 = true)
  · exact (rfl : block g2074 2 0 0 = true)
  · exact g2074B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2074G : graphValid g2074 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2074 : Lower true (varsX 2074) (graphGoal 2074) 4 := lower_forest (g:=g2074) (i:=0) (hints:=137707393024) (before_sound [] baseKnown) g2074G g2074T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2074 := extendKnown [] 4 [(2074,[]),(4121,[16]),(4124,[33]),(4140,[84,33]),(8218,[]),(16391,[66,48,16]),(16403,[48,16]),(16405,[50,16]),(16406,[50]),(32779,[64,48,16]),(32782,[66,50]),(81941,[50,16]),(98318,[66,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2074 : Known true K2074 := extend_ok (m:=2074) baseKnown low2074 (by decide +kernel)
def g27Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffffee7,0xffffffffffffffffffffffffffffffffffc6c5),(0xfffffffffffffffffffffffffffffffffffdf9,0xffffffffffffffffffffffffffffffffffc969),(0x0,0x0),(0xf5e,0x3d16),(0xfffffffffffffffffffffffffffffffffff3bf,0x22ba),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g27C : List ColumnInfo := [(0,8,16403,0,4),(0,2,4121,0,4),(0,16,32779,0,4),(0,1,2074,0,4)]
def g27A : List (List Nat) := [[],[67],[49],[65],[16],[48],[64],[16,67],[48,65]]
def g27D3 (j : Nat) : Nat := 0x8028023ca621021e02108010
def g27D4 (j : Nat) : Nat := 0x4088058702f90810bc42043e08010
def g27H4 (j : Nat) : Nat := 0x141000008000
def g27D5 (j : Nat) : Nat := 0x83227c10
def g27H5 (j : Nat) : Nat := 0x1401080000000f07c400000a14000000000000470009400000000000000024600000
def g27D6 (j : Nat) : Nat := 0x3904f
def g27H6 (j : Nat) : Nat := 0x9a880000000000000000000086600000000001a10a000000000
def g27L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g27D3)
  | 4 => (3,2,2,0,0,5,0,g27D4)
  | 5 => (1,1,2,0,0,0,0,g27D5)
  | 6 => (1,0,2,0,0,0,0,g27D6)
  | _ => emptyPacking
def g27I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g27H4
  | 5 => lookupWord 1 31 0 10 2 4 g27H5
  | 6 => lookupWord 1 25 0 9 1 4 g27H6
  | _ => fun _ => none
def g27 : Forest := ⟨27,6,fun i => g27Y[i]?.getD (0,0),g27C,g27A,g27L,g27I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P3_0 : block g27 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g27B3 : block g27 3 0 2=true := g27P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P4_0 : block g27 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g27B4 : block g27 4 0 3=true := g27P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P5_0 : block g27 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g27B5 : block g27 5 0 1=true := g27P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P6_0 : block g27 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g27B6 : block g27 6 0 1=true := g27P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27T : checkedTables g27 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g27 0 0 0 = true)
  · exact (rfl : block g27 1 0 0 = true)
  · exact (rfl : block g27 2 0 0 = true)
  · exact g27B3
  · exact g27B4
  · exact g27B5
  · exact g27B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27G : graphValid g27 (boundsBefore K2074) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low27 : Lower true (varsX 27) (graphGoal 27) 7 := lower_forest (g:=g27) (i:=0) (hints:=206561088010) (before_sound K2074 V2074) g27G g27T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K27 := extendKnown K2074 7 [(27,[]),(30,[16,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V27 : Known true K27 := extend_ok (m:=27) V2074 low27 (by decide +kernel)
def g2094Y : Array (Bits × Bits) := #[(0x0,0x0),(0xfffffffffffffffffffffffffffffffffdc46b,0xfffffffffffffffffffffffffffffffffcd529),(0x27f9c,0x4590),(0xffffffffffffffffffffffffffffffffff87e7,0x32246),(0x0,0x0),(0x3f818,0x3ba68),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2094C : List ColumnInfo := []
def g2094A : List (List Nat) := [[]]
def g2094D3 (j : Nat) : Nat := 0xf
def g2094L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g2094D3)
  | _ => emptyPacking
def g2094I (_ _ : Nat) : Option (Nat × Nat) := none
def g2094 : Forest := ⟨2094,3,fun i => g2094Y[i]?.getD (0,0),g2094C,g2094A,g2094L,g2094I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094P3_0 : block g2094 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2094B3 : block g2094 3 0 1=true := g2094P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094T : checkedTables g2094 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2094 0 0 0 = true)
  · exact (rfl : block g2094 1 0 0 = true)
  · exact (rfl : block g2094 2 0 0 = true)
  · exact g2094B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094G : graphValid g2094 (boundsBefore K27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2094 : Lower true (varsX 2094) (graphGoal 2094) 4 := lower_forest (g:=g2094) (i:=0) (hints:=140737758892032) (before_sound K27 V27) g2094G g2094T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2094 := extendKnown K27 4 [(2094,[]),(2102,[67,82]),(4149,[67,16]),(8243,[83,67,32,16]),(8249,[65,16,32]),(32807,[16,49,32]),(32813,[16,32]),(65551,[80,48,32,16]),(65559,[84,48,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2094 : Known true K2094 := extend_ok (m:=2094) V27 low2094 (by decide +kernel)
def g16407Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffffffffff7437,0xffffffffffffffffffffffffffffffffff0013),(0xbb86,0x304),(0xc2f8,0x30a8),(0x0,0x0),(0xffffffffffffffffffffffffffffffffffed49,0xcc40),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g16407C : List ColumnInfo := [(4,0,16403,0,4),(2,0,16405,0,4),(16,0,16391,0,4),(1,0,16406,0,4)]
def g16407A : List (List Nat) := [[],[66],[33],[65],[16],[32],[64],[16,66],[32,65]]
def g16407D3 (j : Nat) : Nat := 0x8028023ea6a1221e12148110
def g16407D4 (j : Nat) : Nat := 0x4088058702fd0910bd42443e48110
def g16407H4 (j : Nat) : Nat := 0x5000101000000000
def g16407D5 (j : Nat) : Nat := 0x83227d10
def g16407H5 (j : Nat) : Nat := 0x38400000000000028500000000000000000000d0000000000000000000000000000000000000000000000000000005180000000000000000000000d4000000009040000000000000000000000000000001c0000000002
def g16407D6 (j : Nat) : Nat := 0x3904f
def g16407H6 (j : Nat) : Nat := 0x150000000000f60000000004280104000000000100000000004180000
def g16407L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g16407D3)
  | 4 => (3,2,2,0,0,5,0,g16407D4)
  | 5 => (1,1,2,0,0,0,0,g16407D5)
  | 6 => (1,0,2,0,0,0,0,g16407D6)
  | _ => emptyPacking
def g16407I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g16407H4
  | 5 => lookupWord 1 71 0 10 2 4 g16407H5
  | 6 => lookupWord 1 25 0 9 1 4 g16407H6
  | _ => fun _ => none
def g16407 : Forest := ⟨16407,6,fun i => g16407Y[i]?.getD (0,0),g16407C,g16407A,g16407L,g16407I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16407P3_0 : block g16407 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16407B3 : block g16407 3 0 2=true := g16407P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16407P4_0 : block g16407 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16407B4 : block g16407 4 0 3=true := g16407P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16407P5_0 : block g16407 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16407B5 : block g16407 5 0 1=true := g16407P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16407P6_0 : block g16407 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16407B6 : block g16407 6 0 1=true := g16407P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16407T : checkedTables g16407 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g16407 0 0 0 = true)
  · exact (rfl : block g16407 1 0 0 = true)
  · exact (rfl : block g16407 2 0 0 = true)
  · exact g16407B3
  · exact g16407B4
  · exact g16407B5
  · exact g16407B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16407G : graphValid g16407 (boundsBefore K2094) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low16407 : Lower true (varsX 16407) (graphGoal 16407) 7 := lower_forest (g:=g16407) (i:=0) (hints:=68719739394) (before_sound K2094 V2094) g16407G g16407T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K16407 := extendKnown K2094 7 [(16407,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V16407 : Known true K16407 := extend_ok (m:=16407) V2094 low16407 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffddc70fb759ca8aaf,0xffffffffffffffffffffffcb0f51339dc88287),(0x263ff3ff67b59f9a,0x49107a0a149998),(0xfffffffffffffffffffffff83bfc4bfe356077,0x99f75b3fe312066),(0xffffffffffffffffffffffffc3ffd9facfff65,0xfffffffffffffffffffffff6f08ac4608f5e61),(0x3ffc006fa5fa75da,0x3d26ef0d9562651a),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(1,16,32782,0,4),(4,2,4121,0,4),(16,8,16391,0,4),(2,8,16405,0,4),(1,4,8218,0,4),(4,1,2074,0,4),(0,8,16407,0,7),(1,0,30,0,7),(4,0,27,0,7),(4,16,32779,0,4),(1,2,4124,0,4),(1,8,16406,0,4),(4,8,16403,0,4)]
def g31A : List (List Nat) := [[],[65],[32],[32,65]]
def g31D3 (j : Nat) : Nat := 0x40d25d8614d4110520
def g31D4 (j : Nat) : Nat := 0x2080000402000a79e79e79e79e79e79e79e7b679e7b679e79e79e7600e1683d946350441877875846114d20a34845846114d20c35745846114d2093685dd94110520936831d54110520934879954110520c37769954110520934875954110520b14835954110520936851cd41105209368794d41105209348714d4110520a358614d4110520d147314d4110520b30855056010520b14845c4530c5209558714c410c520e4853589600c520b308550441cc12083f875906414d10c2d645c86414d10c1f749d06354910876869c44354910c54639c44354910c5a7614c434811096a831d542481109688714d4248110d487314d4248110
def g31H4 (j : Nat) : Nat := 0x0
def g31D5 (j : Nat) : Nat := (if j<1 then 0x2020610181040a02173820a02086c25b020a020818102060400180020818084060800202041008004000810842114c53084211044110441104411043a104281044130441104211044114c210a041104411040b304531044120c412544144c2108421105043d4db02c2136ce6084db3301610441104211044120c5320c21104c11044130441104c12c8411044114c21084412aca01040b254161043a104411045314c41104210e88a104280e84120c4114c531044110470168531a45a14c53104411100b104410e8280e82f0a0210580b001addc36550441d6ae1b2a8220f3673d95411079a39ecaa0883addc06350441d6ae031a8220eb762505501071fb24a8a80635d5d74154031cbcc6a9083987355250441cc33bb0cc229a414fdd16114d20a78e8b08a69053e74184534829eba0c229a419d5846114d20aece3aa6a29065e6314f51482bb388a7a8a418f9935414520cbcc6298a29047e73996414823ebb4a720a411fdd853905208faec29c829065e6314e414823f398caa0a411f9d463505208fced29a829047e7614d414823e3b0a6a0a419718c53505208fce7328829055c73594414823f3a8ca20a41379cc65105208faed298829065e6394c414823fbb0a620a411f5d85310520e6ea9a88829057576d4441482bb39ea220a419d98f5110520e6ea828882907345414441482dbbb28220a416d1d54110520e6ccaa0882907356550441482da39a8220a41cd94d4110520e68a6a0882906e96258041483d8a0ac020a411f9d664cc520c7cc9aa6629057675107314839baa08398a414fdd1650c5208fcea32862904be74194314823f3acc818a411f9d4640c5208faedaa0629065e6414c314832e320a618a41d59c4530c520eaae2298629075453d4431482babb6a218a419d993510c520ce8c9a8862907545314431482bb3ae8218a419d997410c520ea8a7a08629057675104314833b3288218a41cdd50410c520ea8a62086290758535803148374b12c018a415e9d641cc120af0eaa0e60905da7310730483d8a0883982418f9935414d10abce7b20a68863f6499053442b7b92c829a218f5906414d10abce6320a68856d7219053442b7b92ca21a211f9d46510d10a7aedaa0868871f5414c434438e2a0a621a21c79d05310d10e3ae8298868875453984434427b3acc221a21d514d6110d10eb0a6b0086886f2615804344378b0ac021a215d9c443d4910cbee831aa48865e7418d524432eba0c6a9221971d06354910cb8c721aa48847e7610d524432e31886a92215d9c44354910cbcc629e848847e73195424423f3b0a6a12211f1d85350910cb8c629a848847e75993324431f326a818a21dadc853481109f4ec21a408857a7510d20443ac29886902217c9c44348110ed0a6a1240886376518d411069a3aa8220a415a1d54248110 else 0x20001060a08001f380020602040018100040600041828205ce0a081828)
def g31H5 (j : Nat) : Nat := 0xc3000000000000003268000000038e000000a2181d8d000607c7e1a001e080060900000000705001a5d4800053665105000d1da2de4a8000001d55d92000001cac13000a4782000e180000000000000000000000000000003320000300062c0000b01a22
def g31D6 (j : Nat) : Nat := (if j<1 then 0x205b000610290240020c1010018100083040020a0820008200042020020808202102020c2f15f15e6ce4aef3edfec4ea9e80e6ce4a7b2e36e36e1bdf2000dd0da7761d8503cd5cd41d18cefcb8c8fc5f03cc44c1bbf9bc2b9203cb69b55b2cb11af62d5ae2936ab2a89a67a3ea1c0509f39d86459bd9a298797395f93693690d8eb8c289987e85583a8117ef7bf7b279e78376174d7397177036e86cd6cd08c6ab68265964564563808c61d6025ee5d35b134f59657b37106456054552a5014e64bd49b47945e43c41a3f83dd2d52d52d50a03bb3a038c3710a034f32d30b0bb0bb2f02d52a527525a23f1f40502161f41d21b718e17300014a12f0f10640d60a00bb0a008c07806405003c03c028014000dfd80535077d6014d41bfd89501077d5254041bf582540c6ff6055031bfd91500c77e5454031df551500c6ff6254031df549500c7f74154031df54a41cc37d5250730df54841cc2fe6114d20dfd84534837e6114d20df584534837c6114d20bf993514837f54d4520bf98f514837c53d4520bf990514837f5414520df15051482fe6314520df14c51482fe6590520ef15241482fe6390520df94e414837c5390520bf98641482fc6550520bf18d414837e5350520df14d41482fe6510520df994414837d6510520bf19441482fe6310520df94c414837c5310520fdd4441483f45110520fe58041482fe65cc520bf993314837f54cc520fd14731483f441cc520bf994314837e650c520df59431482fc650c520bf99031482fc640c520dfd5031483dc530c520fdd4431483f4510c520fdd0431483f4410c520fe58031483fa41cc120fe50730483f841cc120df59443c43f56110f10df90d52c437c4354b10df94f42c42fe64ccb10bf98f54442fe6315110bf990534437f5414d10df150534437f6414d10df990534437d6414d10df190534437f6214d10df58853442fe6590d10ef15243442fe6510d10df994434437d6510d10bf19443443bf5410d10ef15043443dc5310d10fd98443443f56110d10fe580434437e43d4910df10f524437e4354910df10d52442fe63d0910df14f424437c5350910bf99332442fe640c510dfd5031443fa4348110fe10d204427c63552419fd9541107b76550441ed18d41107b541540419f18d501067d65d0431bd597410c6de6310730ed50441cc27e63d45209f996414833c54905209f195414827e6510520ddd4441483b541105209f994314835c530c520ddd44314827c63553109f98f544427c63551109f994434433f5410d10d714c43442f66110d109f18d524427c65509109f99641443785348110fa50920443eb3248110ad59241106776550441add9541107376550441ad18d411073754107319e580540c73554104319718d544426f62551108fd91524423c64549109718d52442f06148110 else 0x1400429b85062056e100055c30416b8614003055c508e020a100d7102840a305081e7020c256140842c0c40a041842c28502080081418108d85020db079c282020050814083002e7020c2020a007ce142016c2e706042846c305080030a0c109082820a0020804b0304142001c084060828018282000420a1000404b0304005020b386100800c667080842c0c00218096060010a14181082670a0400414180d00840a0c10108281060030608086041e70c084ac18104168001670614202140840a0c00b9c28208205035818417385020c20a041820f396060010a034030c581081410a0420200201080c585043030418208182001810614208241042828408536062006c103000830402b060418200205040008315382000418a10084001060b386040560c1090808308185ac08088141810f381041b6021030a04206d80020c280021010a104820c084060848a101821220108241082c0020c5810400490d8180101841204400041060c1570a20a020c3040c2ce0c1061410002268080800804200042000a0430208007a0202139eb0da33960a0420c141010c483001e702101801408200244ce001811338206182000423614101081836c00281140010818c1)
def g31H6 (j : Nat) : Nat := 0xc091033000267c0000000000000075cc00000000000000000000000000000000001c0900030440002937000347100000000000000e0c800000000000003037000000000008210001c431184000000000000000000000000f074000402a013000000000007040000000d41fc12000000000000000000c23000000078ca83941d8000000000000000000001c0b000087c00024590003e8020b0000000000000000000000000000344ee0340000000000000000000000000000000115000080140000000000401ca834020000c1244300003034000382811de11a51d4069152662f609e47f0000000000000000000000000000a1c1000f14c00000000000000000000000000000000000000000285d000000000000000000c48000000050040000000000417800034d80000000000000000000000000000000008000000000003198000000140e80d400000000000002873509a41c0000000000302ba1bbc2e00000000000000000006c0000000503c000000000050795390001c149934000000185200e301b0000000000000050f0000000000000000000000000000347b00000000000a7f10f8000a1540000001c42000303d000006420a8c1100000000000000000000000000000000d0408c0000000000091b40000000000f194000919c00000000000000000a040000d1340000000000000000000000000000284000000030ec00000000000000000e140000d012040007c000a18301551e000020e8000510400000000000003c160162836d1bc80290c4882912c000c4d284a90a40000002519055c05b217ec6b000000090b400000020720000000e4cc0000000000e8b800000000000000000cc1c00000000000000000000000080fc0000000000000000000000000001c7a000000000000000000000000000000000000000c0c00000000000000000000000000000001c510000000411941900000000000883000045711590794440406f11400000000000000000d16841a713000000000000000000000387400000002c0c0000000000000353b000000000000000002447e200000000107e0000000000000021a000000000000000000d0940000000803a560000000000000000000003084000206a82040000000000605c000c13c0009528c220000000b0bf85c000000088b706300028180000c620000000000347d0000000000000000060104311142600002014c0000200000100400
def g31D7 (j : Nat) : Nat := 0x6102009c2e184201c6e1062f1b84188114086200114086285c2e18820258a18034c20458a08601020258b38610f38202c28830606c28220d381b02288314b0b40620201026c08021448ab074080040ce588004194b0239428400808744eb14205c0018b44e50810a00640248610a20c51228400818e16c00226c00a088b0018a08a25012c08600e2d022d38408019218448220bb00088212b040180883800861ce00218858a1001823040801f020a10018c28808018430628018a20610202c38c0061942801f020bb8610c480186300106004100184289302007b8a20210630c480188302107b8210621428619218018a201c6e1843861133002f040e20bb86111b86084271b8c10628c502188b840141cc28e29610810028658c30400258a086100b0830808610144eb10101b4e08a10144e18a49008612c28e08811420449418028418a19418400628810020620629418430a189b040ce48a28210640c00220804e08428402c2822881001ac0ce3ec08818c101b0220c491b0a08a38219420210018005fd0005ee5dc5cd5be5ac59d58856d55554052b5164fb4ec4c84b048f47d46244d4354264174053ed3cf3bd3ae39638a37b36635a3453302be32430c3002f42df2d32c72be2af2a328e27f27326425824c2342222071f81e61d71bf1b61a118f17a15f14d13b1231141080fc0f00e10d20c60b70a509908a07806604e04202d01b00c0007fd0641fe29a83fd41107faa020ff95031feaa063ff410c7fa8218ff54031ff20e61fd41cc3f883987f14d20ffa8a41fc51483fc82907f50520fe20a41ff31483f862907f90f10fe21e21ff42c43fe65887fd5110fe2a221fc53443fc86887f10d10ffa1221fd42443fe64887f90510fe20a21fc31442faa920df94e41bf28c83f741906faa120df14d41df20a837f50506fca620df94441fb20883f541106faa020dfd5331bf2a6637d54cc7ee8398fd10731bea86637f540c6fca818df55031be2a063f7410c7e88218f7cc431bea80637d52cc2fca3985f54730bf29a417c53482fea2905f14520fd982417e54c42faa9885f15310bf29e217c53c42fea5885f54b10fd986217f54442fca8885f55110be2a2217e53442f8a6885fd4910bea9221f920443f620886d50441
def g31H7 (j : Nat) : Nat := 0x9203c2eb12326dd030c65f06001200000000000000000000020d2864412e29500018770003c9b000248f000246d0000000f0500000002c32000000000000000000000c2740000003e59000003a781d34230432960002d6010960980488000910196f209e632b068433000000000000008800000000000031c6050d12bc20000b0470000000b14c000000000064f308a000000080f00000000000000289c0000000000000030abc5ad20400000000000000000000000084de889000000010dc0000000000000293d063a736f22f98dd218353a1e403f0000811d60400025f105c000049134c0000b2540000000000b1440000002f14000181660a0000000000000034070000000000347e51040000000000c1c8000807573000018380003c96957162500024570000000221002c0002d7f51140000003c9761a40002630c850000000023ac7d000380da1d800000010592220000000000000000000000000a084000000000000000000000000211843b0000000000207b21a9c2f8064000e5a0c420000000000000000020030000c630000000000201ff02c0004559890000000010d80000000000000005b0001008b0f8000000175222300006a4907500000007093e9d0000000000000000000000000894000000000000000003030319c55d0001c040000000413e870000000050ac15a0000078300581c14ec04325908543ccf02600a4000396220ea08bc44d5b95610000c0090785149138334d06de9c00000008054c6e0000000264547a0000000596fd423d58c99000106be1cc0000000000da6400000000000000c6ff8ab70e00000004025d380000000f08dc55612400054bdd860000000000296ac04ec2d00000004629093e62cc680000000000000000024920134000318873c221c0000000000c5f5f2f00000000000000c05c0000000000000311fe038000701451c40f487cd03c0000000460000205e000008d000173d000147451fc0000002e5a1148000000000008980009018000219a483f26a05f000000081580000000000000345d50d50610000000000000000020580000000320a58400000000003298c02b0390000000a1b3831d13000010a446011301001602117630e12e113000200002b3106
def g31D8 (j : Nat) : Nat := 0x24c7c0c0329283d8201cc3c5c42a2e33045c5cc3110b314e292c83886c28e315163844f3caab8c7253391a00fe41fd41fc41ff31fc31ff30fd20ff10fd10
def g31H8 (j : Nat) : Nat := 0xb0981040000000000000000c54489800000108300000000000000000000001a22000000000062600000000000000000000000000b1400000000000000000000000000000000000030a00000003890001958000000000000000000000000000000000000000000000000000000000000000000000007178001008000000000000100100010ec00000000012b00000000000000000000000000000000030b0a97d7a0000000000007c3c1a800020a00000000000000000000000000000000000000000005dbf85548f5380002cc604e000a010002cb168e00000000000000001af0000000b22204a0320000004a88001e180000000c9e00000000000000000000003c540000000003420000324000000000000000000000000000000000000000000000000000000020407bb78800000000000006b19f04c060005254000e0f0000000001706e6502a8000000069000000000000000000000000000000000000a87000000123f0000000000000f620001c7c0001065290000000000000000000000038c8000000000000000000000000000004210000000e6e000000000000000000000000000006288000d860000000000a520000000209a1000000000028384070006134870000859000000a000000000000000000000900009bd61800000000004230000e460000000000000000000000000000000000030000000000000000000a270000000000d4c2c09080000000000237881d00050c6072a4a0000002c59045000000000000000000000000005046c6c00081b0000000000000000000353c000000000000000000000000000000468000000000d068001da2000464800000164200000034140000000000000a4c0000000000000cdcc8b8000e1f0000000001341000390c000000e578002c6e00000000024520001258aac000000000000000000000000000000000000000000000000000225c000000000000154f000000000000000000012aa00004c8000000000000000258a000000000000000000000000000000000001066a0969b0000000000000000000000072918f400000000000000000000000000001c89c658000000c9dce200000000000000000000000000000000000001a00018af02321a800000000000000000000000000000000000b1d0002a72000000000000000000000000001c3b67800000000064300000000000000000000000d4a78940000000000000000000000000000160e74580000002b700000010220000000000e9a0000000000000000000694c0000000000000000000000000281600040b98780009c100018680016550000000000000000000000000000000000000000000d380000000000000000000000000000000000000000000000000002457c36e1680000000000006924d0010400050806d1001041
def g31D9 (j : Nat) : Nat := 0x43387f
def g31H9 (j : Nat) : Nat := 0x1d00000000000000000000070400000000000000000d08005840000000000000000000000000000000000000f8c00003460000000000f11c5000000000078000000000027000080000000000000000c0c0000298000d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000002880000000000000000000000000ac4000000095000000000000000000000000000000000000000000091c00000000000000000a4400000000000000000000000000000000
def g31L : Nat → Packing
  | 3 => (1,6,4,0,0,0,0,g31D3)
  | 4 => (29,5,4,0,0,6,0,g31D4)
  | 5 => (133,4,4,0,0,10,0,g31D5)
  | 6 => (158,3,4,0,0,12,0,g31D6)
  | 7 => (89,2,4,0,0,12,0,g31D7)
  | 8 => (9,1,4,0,0,8,0,g31D8)
  | 9 => (1,0,4,0,0,0,0,g31D9)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 8 0 7 1 2 g31H4
  | 5 => lookupWord 6 71 5 11 5 2 g31H5
  | 6 => lookupWord 32 496 5 14 8 2 g31H6
  | 7 => lookupWord 45 457 4 14 8 2 g31H7
  | 8 => lookupWord 30 623 3 13 7 2 g31H8
  | 9 => lookupWord 3 159 0 10 4 2 g31H9
  | _ => fun _ => none
def g31 : Forest := ⟨31,9,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P3_0 : block g31 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B3 : block g31 3 0 1=true := g31P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P4_0 : block g31 4 0 29=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B4 : block g31 4 0 29=true := g31P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_3 : block g31 5 3 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_51 : block g31 5 51 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_99 : block g31 5 99 34=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : block g31 5 0 133=true := (@block_merge g31 5 0 51 82 (@block_merge g31 5 0 3 48 g31P5_0 g31P5_3) (@block_merge g31 5 51 48 34 g31P5_51 g31P5_99))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_0 : block g31 6 0 14=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_14 : block g31 6 14 33=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_47 : block g31 6 47 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_95 : block g31 6 95 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_143 : block g31 6 143 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B6 : block g31 6 0 158=true := (@block_merge g31 6 0 47 111 (@block_merge g31 6 0 14 33 g31P6_0 g31P6_14) (@block_merge g31 6 47 48 63 g31P6_47 (@block_merge g31 6 95 48 15 g31P6_95 g31P6_143)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P7_0 : block g31 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P7_1 : block g31 7 1 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P7_49 : block g31 7 49 5=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P7_54 : block g31 7 54 35=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B7 : block g31 7 0 89=true := (@block_merge g31 7 0 49 40 (@block_merge g31 7 0 1 48 g31P7_0 g31P7_1) (@block_merge g31 7 49 5 35 g31P7_49 g31P7_54))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P8_0 : block g31 8 0 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B8 : block g31 8 0 9=true := g31P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P9_0 : block g31 9 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B9 : block g31 9 0 1=true := g31P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : checkedTables g31 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g31 0 0 0 = true)
  · exact (rfl : block g31 1 0 0 = true)
  · exact (rfl : block g31 2 0 0 = true)
  · exact g31B3
  · exact g31B4
  · exact g31B5
  · exact g31B6
  · exact g31B7
  · exact g31B8
  · exact g31B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K16407) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 10 := lower_forest (g:=g31) (i:=0) (hints:=206563447306) (before_sound K16407 V16407) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K16407 10 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V16407 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffce0f9efdb82ed,0xfffffffffffffffffffffffffcb97be3728269),(0x73f0ef36e7fb2,0x50b3a727a2f82),(0xffffffffffffffffffffffffffc7ff1df9be5d,0xfffffffffffffffffffffffffa059e0ed5381d),(0x7f80fff9f5dea,0x2f4c5958d54e2),(0x0,0x0),(0xfffffffffffffffffffffffffffff019e6e317,0x7fee5cda6c314),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(32,8,16391,0,4),(1,2,4140,0,4),(0,32,65551,0,4),(0,1,2094,0,4)]
def g47A : List (List Nat) := [[],[80,49]]
def g47D4 (j : Nat) : Nat := 0xdc0c550087722154021
def g47D5 (j : Nat) : Nat := 0x3210100110080200841636298636b2c01e618298280bf290637d520c6fca710df14e21bf298437c53087e86210fd88421fca80437f52502f8a4a05f94b30bea96617e53c82f8a6905e54021
def g47H5 (j : Nat) : Nat := 0x64000000000000c
def g47D6 (j : Nat) : Nat := 0x101204360a10161a0589099b34248000fc31fe21fc21fd40ff30ff20fd20
def g47H6 (j : Nat) : Nat := 0x4340108000000061750000043d28000087000000000003891e4c00018000000002c000020025cc98ccac0100
def g47D7 (j : Nat) : Nat := 0x205f
def g47H7 (j : Nat) : Nat := 0x560000000000001d000000000000000000000000001c00000000000000a800008a000000000000000000000000000000000000006500000000000000010000000000000000820000000000d9000000000000000000740000000000000060000000e3000000
def g47L : Nat → Packing
  | 4 => (2,3,2,0,0,0,0,g47D4)
  | 5 => (16,2,2,0,0,6,0,g47D5)
  | 6 => (7,1,2,0,0,7,0,g47D6)
  | 7 => (1,0,2,0,0,0,0,g47D7)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 11 0 6 1 1 g47H5
  | 6 => lookupWord 3 41 3 9 4 1 g47H6
  | 7 => lookupWord 2 103 0 8 3 1 g47H7
  | _ => fun _ => none
def g47 : Forest := ⟨47,7,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4_0 : block g47 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B4 : block g47 4 0 2=true := g47P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_0 : block g47 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_1 : block g47 5 1 15=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 16=true := (@block_merge g47 5 0 1 15 g47P5_0 g47P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 7=true := g47P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P7_0 : block g47 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B7 : block g47 7 0 1=true := g47P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g47 0 0 0 = true)
  · exact (rfl : block g47 1 0 0 = true)
  · exact (rfl : block g47 2 0 0 = true)
  · exact (rfl : block g47 3 0 0 = true)
  · exact g47B4
  · exact g47B5
  · exact g47B6
  · exact g47B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 8 := lower_forest (g:=g47) (i:=0) (hints:=175922265461258) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 8 [(47,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[(0xfe1cff6e6,0x523c67626),(0xfffffffffffffffffffffffffffff31efe7b99,0xffffffffffffffffffffffffffffd30f5d7189),(0xfffffffffffffffffffffffffffffc1ff0e95f,0x2cb2e2a95a),(0x0,0x0),(0xffffffffffffffffffffffffffffffe0ff16b9,0xfffffffffffffffffffffffffffffef8bb8691),(0x3fff01ed66,0x3bdd3dc864),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(0,4,8243,0,4),(0,32,65559,0,4),(0,16,32807,0,4),(0,2,4149,0,4),(0,1,2102,0,4)]
def g55A : List (List Nat) := [[],[33,84],[16,82],[32,65],[64,81],[80,66]]
def g55D4 (j : Nat) : Nat := 0x5b94830
def g55D5 (j : Nat) : Nat := 0x1030fc30fc10
def g55H5 (j : Nat) : Nat := 0xe000
def g55D6 (j : Nat) : Nat := 0x23440bf
def g55H6 (j : Nat) : Nat := 0xc40000015c000001a80000000318c001a00000004c02d40000000000002c000000000209
def g55L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g55D4)
  | 5 => (2,1,3,0,0,3,0,g55D5)
  | 6 => (1,0,3,0,0,0,0,g55D6)
  | _ => emptyPacking
def g55I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 8 0 8 1 3 g55H5
  | 6 => lookupWord 2 37 1 8 1 3 g55H6
  | _ => fun _ => none
def g55 : Forest := ⟨55,6,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P4_0 : block g55 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B4 : block g55 4 0 1=true := g55P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P5_0 : block g55 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B5 : block g55 5 0 2=true := g55P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_0 : block g55 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B6 : block g55 6 0 1=true := g55P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact g55B4
  · exact g55B5
  · exact g55B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 7 := lower_forest (g:=g55) (i:=0) (hints:=176128023601682) (before_sound K47 V47) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K47 7 [(55,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V47 low55 (by decide +kernel)
def g61Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffffffe07ffdaf,0xffffffffffffffffffffffffffffd560385d27),(0x0,0x0),(0xffffffffffffffffffffffffffffc3ff9ecaf3,0xffffffffffffffffffffffffffffc2ad8dc0d3),(0xfffffffffffffffffffffffffffff33ffe067d,0x3f56f6026c),(0x3c3fe3f75c,0x28bb4be718),(0x3fc003fbd2,0x3fdc73bad0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g61C : List ColumnInfo := [(0,16,32813,0,4),(0,40,81941,0,4),(32,8,16405,0,4),(0,4,8249,0,4)]
def g61A : List (List Nat) := [[],[66]]
def g61D4 (j : Nat) : Nat := 0x5794c10
def g61D5 (j : Nat) : Nat := 0x88401090fc31ff10fc10
def g61H5 (j : Nat) : Nat := 0x10000
def g61D6 (j : Nat) : Nat := 0x5889f
def g61H6 (j : Nat) : Nat := 0x384a0000000000000000000000003880009004d
def g61L : Nat → Packing
  | 4 => (1,2,2,0,0,0,0,g61D4)
  | 5 => (3,1,2,0,0,4,0,g61D5)
  | 6 => (1,0,2,0,0,0,0,g61D6)
  | _ => emptyPacking
def g61I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 8 0 6 1 1 g61H5
  | 6 => lookupWord 1 22 0 7 2 1 g61H6
  | _ => fun _ => none
def g61 : Forest := ⟨61,6,fun i => g61Y[i]?.getD (0,0),g61C,g61A,g61L,g61I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P4_0 : block g61 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B4 : block g61 4 0 1=true := g61P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5_0 : block g61 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B5 : block g61 5 0 3=true := g61P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P6_0 : block g61 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B6 : block g61 6 0 1=true := g61P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61T : checkedTables g61 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g61 0 0 0 = true)
  · exact (rfl : block g61 1 0 0 = true)
  · exact (rfl : block g61 2 0 0 = true)
  · exact (rfl : block g61 3 0 0 = true)
  · exact g61B4
  · exact g61B5
  · exact g61B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61G : graphValid g61 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low61 : Lower true (varsX 61) (graphGoal 61) 7 := lower_forest (g:=g61) (i:=0) (hints:=176541009182732) (before_sound K55 V55) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K55 7 [(61,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V55 low61 (by decide +kernel)
def g4157Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffffffa017c46b,0xffffffffffffffffffffffffffffffa912c429),(0x0,0x0),(0x4398d934,0x10c910),(0xffffffffffffffffffffffffffffffbc60aa87,0x2206),(0x407f35c8,0x526d10c0),(0x7f8046f0,0x7fce04e0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4157C : List ColumnInfo := [(36,0,4121,0,4),(17,0,4140,0,4)]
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
theorem g4157G : graphValid g4157 (boundsBefore K61) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4157 : Lower true (varsX 4157) (graphGoal 4157) 7 := lower_forest (g:=g4157) (i:=0) (hints:=140806344146952) (before_sound K61 V61) g4157G g4157T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4157 := extendKnown K61 7 [(4157,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4157 : Known true K4157 := extend_ok (m:=4157) V61 low4157 (by decide +kernel)
def g32815Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffffff2f839ca5,0x19884),(0xffffffffffffffffffffffffffffff5804eb1b,0xffffffffffffffffffffffffffffff1904020b),(0x9078d1e2,0x8228d1a0),(0xe07f26d8,0x64522450),(0x0,0x0),(0xff801364,0xffe62360),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g32815C : List ColumnInfo := [(1,32,98318,0,4),(36,0,32779,0,4),(8,0,32807,0,4),(2,0,32813,0,4)]
def g32815A : List (List Nat) := [[]]
def g32815D4 (j : Nat) : Nat := 0x5bd4931
def g32815D5 (j : Nat) : Nat := 0x2043fd31
def g32815H5 (j : Nat) : Nat := 0xa00
def g32815D6 (j : Nat) : Nat := 0x7209f
def g32815H6 (j : Nat) : Nat := 0x700
def g32815L : Nat → Packing
  | 4 => (1,2,2,0,0,0,0,g32815D4)
  | 5 => (1,1,2,0,0,0,0,g32815D5)
  | 6 => (1,0,2,0,0,0,0,g32815D6)
  | _ => emptyPacking
def g32815I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 8 0 6 1 1 g32815H5
  | 6 => lookupWord 1 8 0 6 1 1 g32815H6
  | _ => fun _ => none
def g32815 : Forest := ⟨32815,6,fun i => g32815Y[i]?.getD (0,0),g32815C,g32815A,g32815L,g32815I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P4_0 : block g32815 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B4 : block g32815 4 0 1=true := g32815P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P5_0 : block g32815 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B5 : block g32815 5 0 1=true := g32815P5_0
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
theorem low32815 : Lower true (varsX 32815) (graphGoal 32815) 7 := lower_forest (g:=g32815) (i:=0) (hints:=35184506831362) (before_sound K4157 V4157) g32815G g32815T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K32815 := extendKnown K4157 7 [(32815,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V32815 : Known true K32815 := extend_ok (m:=32815) V4157 low32815 (by decide +kernel)
def g65567Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffefd81fccae59c7,0xffffffffffffffffffffffffe0c1014a2a0847),(0x182fe03359aa8e,0x2414521498a84),(0x1030ffccdb4778,0xaa90944138),(0x183f00f772b536,0x1cbe125e323512),(0xffffffffffffffffffffffffffc000c464feb9,0x1f3cdca444f6a8),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g65567C : List ColumnInfo := [(1,16,98318,0,4),(2,8,81941,0,4),(8,0,65559,0,4),(16,0,65551,0,4)]
def g65567A : List (List Nat) := [[],[16,67]]
def g65567D4 (j : Nat) : Nat := 0xce15320482b86448110
def g65567D5 (j : Nat) : Nat := 0x402300884200c84041040198a953e7ca9800540152a2850500bf290877d5210efaa1995f54032bf296617d52cc2faa3906f15120bfa8a41fb20482fea4885f94910bea92217c52443f240884f15120
def g65567H5 (j : Nat) : Nat := 0x20003d000
def g65567D6 (j : Nat) : Nat := 0x6421182840506880c80bcaaa6cc300fc43ff32fc32ff30ff20fd20fd10
def g65567H6 (j : Nat) : Nat := 0x8f03000010041032896e000940000003240000005b400000008400000000001f100000006865801860000228014780
def g65567D7 (j : Nat) : Nat := 0x205f
def g65567H7 (j : Nat) : Nat := 0x306a4008b5800000001b29402d00000f4000000000028000003ec00010f0
def g65567L : Nat → Packing
  | 4 => (2,3,2,0,0,0,0,g65567D4)
  | 5 => (16,2,2,0,0,7,0,g65567D5)
  | 6 => (7,1,2,0,0,6,0,g65567D6)
  | 7 => (1,0,2,0,0,0,0,g65567D7)
  | _ => emptyPacking
def g65567I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 9 0 6 1 1 g65567H5
  | 6 => lookupWord 4 41 2 9 4 1 g65567H6
  | 7 => lookupWord 2 31 3 8 3 1 g65567H7
  | _ => fun _ => none
def g65567 : Forest := ⟨65567,7,fun i => g65567Y[i]?.getD (0,0),g65567C,g65567A,g65567L,g65567I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P4_0 : block g65567 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B4 : block g65567 4 0 2=true := g65567P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P5_0 : block g65567 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P5_1 : block g65567 5 1 15=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B5 : block g65567 5 0 16=true := (@block_merge g65567 5 0 1 15 g65567P5_0 g65567P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P6_0 : block g65567 6 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B6 : block g65567 6 0 7=true := g65567P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P7_0 : block g65567 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B7 : block g65567 7 0 1=true := g65567P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567T : checkedTables g65567 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g65567 0 0 0 = true)
  · exact (rfl : block g65567 1 0 0 = true)
  · exact (rfl : block g65567 2 0 0 = true)
  · exact (rfl : block g65567 3 0 0 = true)
  · exact g65567B4
  · exact g65567B5
  · exact g65567B6
  · exact g65567B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567G : graphValid g65567 (boundsBefore K32815) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low65567 : Lower true (varsX 65567) (graphGoal 65567) 8 := lower_forest (g:=g65567) (i:=0) (hints:=68988176388) (before_sound K32815 V32815) g65567G g65567T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K65567 := extendKnown K32815 8 [(65567,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V65567 : Known true K65567 := extend_ok (m:=65567) V32815 low65567 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[(0xffffffff7f6381e73ff4c897f3647d1f56c17d,0xffffffff0a0200ab5741c9930960b51754806d),(0x2e1bc061fcf8bf3b89cdbf2f2f31f26,0x8021f430052908db4f262621706),(0xfffffffc81c7f818f0573ccf74bb8bc66964fd,0xfffffffca3e6b828e87fc0d9701b0bc04940bd),(0x301f9ffe0ff982f7f285815adf87b8a,0x35db155c0bc9c2d66004a048cb07982),(0x3fe01ffff00e3f66eb30d66398eb4bc,0xf65fef7400e3b62d760540398e2438),(0xfffffffffffe000000fc3b8effeeb84a8faad3,0x3f9fdf796bebe3b0effeeb80a8baad0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(17,2,4140,0,4),(2,40,81941,0,4),(33,4,8218,0,4),(1,48,98318,0,4),(36,1,2074,0,4),(36,2,4121,0,4),(36,16,32779,0,4),(32,8,16407,0,7),(48,8,16391,0,4),(36,0,27,0,7),(8,0,55,0,7),(16,0,47,0,8),(2,4,8249,0,4),(8,4,8243,0,4),(36,8,16403,0,4),(8,16,32807,0,4),(33,0,30,0,7),(2,0,61,0,7),(33,8,16406,0,4),(8,1,2102,0,4),(0,16,32815,0,7),(8,2,4149,0,4),(0,2,4157,0,7),(2,16,32813,0,4),(16,1,2094,0,4),(32,0,31,0,10),(0,32,65567,0,8),(33,2,4124,0,4),(8,32,65559,0,4),(34,8,16405,0,4),(16,32,65551,0,4),(33,16,32782,0,4)]
def g63A : List (List Nat) := [[]]
def g63D5 (j : Nat) : Nat := 0x83eea580200764c941e1361d65a03328c84183eea580201760c84183dea581205760c840d3865d9020562cc440d1365d9520d628c44083bea582209760c440837ea58320d7608440b1a694935897008440b1a69483589700844083dea581204765093083bea582208765053083dea5812047650d20837ea58320c7650520a0fea175d906310520d3165c63908610c52083bea5822087650d10837ea58320c765091082fea584210764c910a3aa9c932194248110a3a29c861cd424811082fea584211760c810
def g63D6 (j : Nat) : Nat := (if j<1 then 0x414828fb2a41cec20a41c3d75d9363105208bfcbb0a318829061f9d98518c414822ff30ba8c620a418bd87d906310520e1ebaec8318829061f6558718c414823db31214e318a414f896505708c520c7c3b700a12629072be507650931483958edb228498a41ce876e01424c520a6ecb8c8318629066be12745c8314829d92cba2e418a414ee961da420c520ce6c3ec7210629067361c6390831482bcb2f216c218a41ec76390b610c520c7ac3ae9b08629053d65c6418431482bcb2f210c218a41ec463908610c520c76432e4a08629063725b874c431482bd32f214e018a414f8965d1700c520af5ca2e4b80629057a65e425c0314829f12ca0ae018a414f89650d7088520a7c4b287b82429061fa19758c74048387aebb2463a0241c5d7518e31d012087ecc0c638a809063b21972507304831b90e31a82982418ec86dc9414c120c7cbb700ba06210733e5987cca32c42d9f2cc2665196215f291211700ca10c3ec32eb990830853e65a435c0218425f32d41ee8904215da93dd37348210c7d43eed21a410872edd87490d20843d36eda1c86904218f887dd9434821097dcc6ec21a410869edd98510d208435730dba08690421a9c9661f4390d10dca48b0fa1c868861f21b655ca434431df05410eca1a214fb906087650d10c76c11043b2868861fa1b65dc9434431f320432e421a2187d87d964318910d37b2b05218c48861fe1f6550c624434decbc128631221a77652054318910c6fc1d063b2848863760c831d9424431e8ed408e6a122187e87d946350910c3ec3eca326648853b65c64d8b324439992cc3e6519221e4f65a13328c910b664b3099946488793d9584cca3244317f09420ec992218bd84210764c910c3f43eca322648861fa1975cc8414429f720c24ed18a210fe989d9428c510c3fc3ecaa10628847e261435ca204423ed2e40a86902214ec9750f6248110cbcc28e839a408866e610741cd204423f12ec20c6902219f39121d4348110cf84890ea1a408865e21f6550d204436e6ca40a86902215e89750f6248110af44ba8631240885ba2594318920442fc122a18c490221ae8972194248110d75c990ca1240886baa4c86509204435d3264328490221ae8932194248110d7443706a1240886ba21883509204435d10db9a8490221ae8861cd4248110d74436c6a1240886ba2186350920442be12ea1ee2902213f39850c7148110af84ba8638a408847e25d840c52044317f09422ec190218bd84211760c810c7dcc6ed992200871361d65cca3210789b0eb2e65196818e96260271cc840c2fcaf0eb18c690617e1d7558c634834aaea40ac631a4183d851d06358520e26c3ecb994648863a1d982191204425d52d43284902212e8972194248110d34436caa1240886aa21b74509204435510c3a284902218e8875894244010 else (if j<2 then 0xca429803187e4bb05322c018dab64874591600c6dd324402c8b00638ee8758a4258031c5e43cc8a12c018e2f21d64509600c71d90eb1284b00632f596e054258031c5ec36e8212c018e3b64887509600c753f2cc3e8721c43a9c9661f4390d21c77cc6ed21a4210e9e616841cd600874f30ac20e6b0043a7985dd07358021d3cc28e839ac010cbea6273505600865f53039a82b0043a7985dd3315802197c4c2e898ac010f33e5987cca32d02af32a41ae010c81ccc9661f328c940d36c2d0239ac42069b615811cd62102d5f28c08e6b108166d951cf7158840b57ca30638ac42059b654731c5621035d506c00e2b1081ae9836007158840c7bc0d02bb0642051f654815d8321031eb0240aec19081c6d75e05620c840e36ba902b10642073965c8158b31103dc32040ac598881ccd9720d628c440f26ca906b14622063be0a825d8311028ff2ac12ec188818ed82209760c440c5ebb708b90622063e5db805c831102cdb2a41ac5908818df83a0d7608440a3eca906bb0422063760c835d821102cdb2a41ac4108815799520d7008440e75c9ac4b80422073a24d625c0211039d706b12e010881ce8835897008440a7ccb0e3b82859863be5b8748421cc29f72ca0ae010e618f781a047650930c7ac09023b2849863be0a821d9414c29f720c10eca0a618ed822087650530a7cc81043b2829853b648761c9414c31f0ecc00e4a0a61c7965e117008430ce741ee7b8a8590579a4773dc542c8335f093a2e418e411ee9821d420c720e56bb4e8a10639072b5d97450831c8378f07c0a8418e418dc8798d414c320c6e43cc6992831062fe4f87590644821fb2f40ec831a418df94e1d6318d20c6fc8f0eb18c690637e1d7458c634834baea40ac631a41ad5972056318d20d6aca102b18c6906b55d08158c634825b930b1ae231a414df9758d7118d20b6a48ac6b88c6906a725987d0e434831ef03408eca1a414f990a047650d20c7ac09023b2869047b6627390b6148399ce7b1c85b0a416e691d8e42d852087ecb90ca1cc29053de5d43d86614831b90c39a86b0a410fd97a0f6418520d3ac2b02318c29063721a7350c6148317b0fb208630a41a3d85d904318520c6ecb906b08c29063de5387584614831ef27c3ac230a418f7875d16118520d6acb906b08c2906b565083584614835aae841ac230a412f4985cd6118520c7bc3ae6b08c2906b520d73584614825e930a1ac230a418f78750d6118520d6a41a86b08c29061f9d98518f414831bf0e31a65a0a41ad46320532d0520c6fc1d063b2829063760c831d9414831d8ecc10e6a0a418f8766007350520c6f43ec731a829043fa627658d414831e8ec40ac6a0a412df9858c6350520a6e4bac631a82905b52456318d414831e8ed408c6a0a418f8766033250520c6e438c6992829063e1db804c9 else 0xa0826090402818102408100184098202002102e080404006180003018181a03024181a00840682410260704060361000030453820702078200806101a081008180c4e0b120184008203020300610000100a018800018010062018010061804018400006100608180084020041000100c100808000806060401024f0c8320c8322f9d60c8320c83213c3278cc6759c90c9c10c9b40c8320c8320c8323cdac0c8323cc320c81d3ccf367c320c8f30c8320c8320c8324e8320c83265ceb0c8be0c9852c4322c5470c9730c84f0c832584320c8eb0c8320c8f30c8320c832550c651d3a0012d0c9200c8320c8320c8320c8320c84f0c8320c8320c8320c8320c8320c832420320c8320c8320c832441100c8320c8320c8320c832000320c8c6000320c8be460320c8320c8320c80000032000320c8320c8000c8320c8320c8c60c832440320c832420320c8320c8323ac4f13cbe0c8320c8320c832000323ec320c8320c8320c8f30c81d0c8320c8f30c8320c8320c8320c8320c8320c8320c8c60c8320c8320c8320c8320c8320c8150c8db3ac320c8320c8c6000320c8320c8c60c83238c320c83236c000c8320c8320c84f0c8320c8320c832338322f8320c832318322f8322c4150c832268830c871000640c8570c8320c84f0c8320c842074320d4350d4320740000025074150200069d6158118c6150b99f2cc3e65196839cd87a03328cb41e67cb30f9946520e7361e80cca329079992cc3e65192839cd87a03328c941c7dc05003b264a0d3be49801d9325069db24400ec992838f980200764c94197cc810c990c0a0e3b219724c8605074eacac0ce199083ccf9661f328c841ce6c3d019946420f9359680cca32107c9acac06651908387d85e01760c841c7dc0500bb06420e1f615805d8321071f300402ec190838bf98ddb3250441c5fbb3019928220d1fe55805da420c755ac9c02c4a10638dd861cc7050831c7ac30e23828418d3764382dd9310c71b931bb284988638ed865))
def g63H6 (j : Nat) : Nat := 0x207314000024452d8100000a0c0000195000000000000000000000000000000c2400003530000000006002910004c0000000000003d0001d400000000000028a00000034c0000002200013c00000000000000000c0800148000010e430
def g63D7 (j : Nat) : Nat := (if j<8 then (if j<4 then (if j<2 then (if j<1 then 0xc76d95424423fa187350910c7f651cd424423fa1e63509108fe8718d424431fd967310910cbf649cc424423f61c6310910cee73d88424431f9db65cc910c7c76d97324423fa1b74cc9108fc865d3324439bd9762cc910e6f6518b324437361f328c910c7c76d95324423f21d644c9108fc865d0324431fd96730c910c7d7518c414431fd957210510c7d75d88414431fd95728c510c7f655c8314431f5d463d01108fc865d3304423f21974c8110c7f659cf20442bb21942c8110bf08150e20442be2194288110af8864ca20442bea1a31881108fe86dd1204431fd947348110cec73d8920442bb2194248110cf4631c5204433e1d86448110be98219120442de6147348110cf87618d20442fa60b4348110f9b4390d204427e21d4348110bf08150d204427ea1c4348110afa8610d20442de6144348110be98210d20442fca044348110be98418920443ba1906248110be98490920442be2194248110eeb8650920442faa194248110be88650920443ba2194248110f6b6550920443eadd14248110fa87450920442be2193248110fe142dc520443f85087148110afa8690520442bea184148110b798510520442fa6084148110afa868c520442bea183148110be9820c520442be21942c4110a7d851cd620423fa1f4358810e9f4390d620423f21d43588108fe8710d620429f61443588108fd861cd420433e98f7050810cef8758a320431f5d562cc410cf883dd9100433ee0b7644010cfb7690d100427e21d4244010cfb7650910043ba5894244010cfb76cc910043335da70cca32c3d655d23210793597328c841c7565dc5321061fe1d650c841e9b4390e600869e6144398021a7985cc6600869e6167458021a7b855cd60086aee117358021ab8845cd600869e6147358021ae982d0d60087a6d0e4358021af38150d600869e6144358021a7985cc56008793597328cb4087f8759432d021fe1975cc74087f8759731d030f595740c740c79655c021d033ad897008540ccf739cd621029be157358840ae7815cd62102b92057358840a6d851cd621029be157158840acf835c562102b320d7158840caf74589321033a58b704c840c6d75588321031b5d662cc440c6d7558b311033a589708c440caf74589311032bdd16248440ce962dc1211033a5897008440c7575584418c30f5d76410530ceb625c0214c33cd857008530c3d75d93404c31e5977050830c79655c2410c21fe197510430c79655c0210c30f5d764991208bf875906448237e1d6318d20ad48158c634830f5d76410d208f78758461482b520d6118520c3d75d90414830f5d764d0120c3d75590410831d5d56110420c3d7559340c4387d974390d1087c865d4434421f61f6510d10e4f65cca324421f61f650c91087c865d7404421f61f65d0110c7876d9520442ba2194248110 else 0x458f61482bd20563d8520a7d8518f61482bda0463d85208ff8750f61482bd20543d85208ff8750b614823fe1d32d8520af4814cb614833d61f6198520cf673d86614823fa1f6458520cdf64dcd6148337d9073585208fe87d8d614832fdd36358520cdc73d8d614829f6146358520c7f7518d614832fdd06358520cbc7418d61482bd60764185208fd87990614832f5d06418520af581190614823f61e6318520af58118c61483ab19142185208ff8758461482afe116118520abc8458461482b720d6118520af78758461482bd20d61185208fd8710c61482bee0142185208fd8798f414823f61c63d0520cec635cb41482afa1b4190520cf8635c2414823fa1a76505208fe861cd414823fa1e63505208fe8718d414832f1da4150520d3d75d90414832fd9273105208fd8798c414831f5d663105208fd8718c414831f5d463105209bf8750441482af21941105208fe86dd3314823f61f648c5208ff87592314837a509708c5208fe87d91314823f21d644c520cec76909314833b1d9424c520abf845d8314823fa18760c5209bd841d8314823fa1b740c5208fc865d0314823f61f640c5208ff87590314833bd91720c5209ed87908314833b9da420c5209ef87508314833b9d9420c520ed763d8431483b518f610c520af587d8431483b518c610c5209df874c431482b7219310c520dea729c0314837a5c9700c520cfb645c0314837a509700c5208fe87d91214833d1cc6148520c7d7518f404823f21971d01208fe86dc5404823f21974cc1208fc865c7304823fa1f644c1209ec87509304833718c714c1208fe87d85304833d1c7614c1208fd869c6430823f6187150c20af68190d610823f21d4358420af48150d61082bee0143584208fd861cd410831f5d663104208fd869c631082e761f4390f108fd8710f62c42bd60443d8b108fe8718d42c433e98f7050b10dcd87cca32c423f21d644cb108fc8759130c423f21d6448310e9f4390d628429f6144358a10af98010d628423f6187350a109f9801cd428433ee19700ca108fc8750d618423f21d3258610c7d7598c418431f5d56210610cfa635c0218433edd87448210b79851cd20843e6d0e43482109f88750d208427ea1c4348210af98610d20842de6144348210eeb7690920842de6144148210afb8650b108431fd967319110c7f655c8644431fd9572d8d10cbd74190634431fd957218d10c7f655cb434431f9db6590d10e3f6519243442e761f4390d10c7f655ca434431f1db6550d10c7f65dc9434435dd947150d108fc865c8434431fd957210d10e9f4390f624429f61443d8910af68110f624423f21d4358910cbd7419062442bb6086418910c7f659cc62442bb6086318910c7f659cf424433b9cf62d0910c7f659ce424423f61c6390910aed8218e424423fa1a7650910c7) else (if j<3 then 0xc8615036e9d1700c540db9745c0315023f61c6308540cf8635c0215029f6147358840aee81dcd62102bba0e7358840aee819cd62102bb2057358840e6d851cd62102bba047358840aee83dc562102bba0e7158840aee819c562102bb20d7158840aee831c562103ba60071588408fd869c7321033b58a71cc8409f9809c7321033be1d628c840ced629c6321023f618714c840ced621c5321033b58a710c840af681cc9611023f21d3258440c7d7558b311033be1d62cc440ee48158b311023fe1d628c440cef8758a31103b320d628c4408fd869c6311033b98a718c440ced629c6311033e589708c4408fc87589311032fdd1624c440cec87589311023fe1d620c440cef87588311033b21d620c440ecf8358831103b320d620c440ee78158831103b9205620c440cef8758b211033b9cd62c8440cee7358a211023f6187348440cec73589211033b9cd6208440cfa635c0211023f61e42987308ff8750a61cc2bee0142987308fd8710a61cc2bd60442987308fc8750961cc31f5d562107309bf8750441cc23fa1f64487308fc8759121cc27be1d2108730c7d75588418c33e5897010630cfb865c0218c23f21971d09308fc865d2424c23f21971909308fe86dc5424c23f2197110930af581d08614c23f61e4218530ced72908614c23fe1d4218530af781508614c23f61c42185308fc865d2414c23f2197210530c7d75d88414c3379cf62105308fc865d2214c23f21972885308fc865d1214c23f21974085308fc865c7404c23fa1b71501308fd861c5420c2bee0142984308fc87509610c23fe1d62d0430cf9625c2410c23f21d6250430c7d7598c410c23fe1d6210430c7d75588410c33be1d62c84308fc8750d61c82bee014358720c7d7598c41c823fe1d648c7208fc8759131c823fe1d640c7209ef8750831c831f5d663d03208fc8759130c827b21d424c3208fc8758530c823fa1f4358a20e9e43d0d628823f21d4358a208fe8710d628829f6144358a208fc8750d61882bd20543586208fc87509618823f21d32586208ff8758b418831f5d663106208ff87588418831f5d56210620c7d625d7318823fe1d628c6208fc87589318832f61f6499120cbf649ce644832fd927199120abc8359064482af2056419120ade83d93634823fa1f6458d20cf764dc5634833dd907158d208fd87990634829f6166418d20c7d75990634831f5d46418d20cbd7419063482b7e1d6318d20e5d7558c63482b72056318d20b9d87d0e434823fa1a7190d208fc865c6434823fa187150d20d3d75d90434832fd927110d208fc865c4434823f21971d09208fe86dc5424833e18f7050920be9801c542482fa6047050920de8711c1424823f21971cc9208fe87d91324833718c714c920af681d9361483379cf63d8520af681d8f614829fe1563d8520abf8 else 0x4390f67e0576d0e43d9c815db4390f67e0176d0e43d9f435c26290f67d0d7298643d9f435c26190f67d0f7258643d9f435ca6090ebe6007158843cde73d8f6150abda0763d8542a7d8518f6150abda0463d8542af58118c6150abe6006318142cf5711846050abe60061181428fc8750961ccbb3e1176cca32ecc845db328cbb3e0576cca32ecc815db328cbb3e0176cca328fc865c7424ca3fa1b7150932adc83508614cabde054218532dcd87cca32d063fe19700cb41ced625c032d077361f328ca418fc8759132906bb6086318941dcd87cca325063f219700c941af98018c605073b5c86218141af980188605069f6147358841c7d655c3321073be1d628c841dcd87cca321071f595708c841ced625c2321071f597704c841cde63dc1321071f615760c841c7d659cc321063fe19700c841c7d655c0321072f20f7650441cbf82dd9411072fddb3250441c7d655ca64cc71f5957098b31c7d655c841cc71f59572983318ff865d2428c63f61e4298631ced7290a618c63f61c42986318fc865d2424c71f5d76210531cbd74992620c6bb60a6498831cbf74991620c73be1d6290831ced625c2420c67ee0176508318fe871d9420c6be6007650831eae64989420c7ab9916250831ead64589420c775dcf7150831dd473dc5420c67d61b7150831dd4731c5420c737e13764c431cdf82dd9310c737e03764c4319dc87509310c737dd9424c431ced7298a600c6be6026298031cbf74991600c6bb60874580318fc87509600c73be197210f21c7d7598c41c86bd2054358321b9d87d0e438863f21d4358a218fc8759132887a7d0e4358221a7d8510d608872f5d06418d21b9d87d0e434873d18c71509218fc865d3324871f5d46310521af98018c604873be137648421cec83dd9210873be037648421cef7690d21086bea0f4198021af883506600869f61473580218fe87d0d60086bb60b4358021e9f4390d600863f21d4358021af78150d600863fa1c4358021a7d8510d600869f6173158021afa83dd160086bea0e7458021af8835d160086bea0c7458021afa839cd600879e6147358021afa87d0d60086bea1e4358021eb87490d60086be21d4358021afa8710d60087aedd04358021afa87d0560086bea0f4158021af88750560086be20d4158021af8874c5600877361f328cb40c7d659cc32d023f21d3258740af4814c961d031f595728c740c7d65dc931d031f595720c740c7d659cf21d031f5947348740cfa635c021d023f61a71cca408fd861c5329027e600714ca40cfb865c0329023f21d3258640af4814c9619031f5d562cc6408fd869c6319027e602718c640cfb865c0319033e589700c6408fd861cd219027e6007348640cf473985219033ee197008640cfa635c0219037361f328c9408ff874cb61502bd20532d85408fd870)) else (if j<6 then (if j<5 then 0x4439fd957218d10cff645c8634433f1917218d10f9f439ca43443e7d0d7290d109fc865ca434435fd957290d10cff821d9434433fa087650d10cfd821d9434433f2087650d109fe86dc9434435fd977250d10afd84d8f62442bf61063d8910afe8690f624439fd9643d8910ebf6490f62443af19243d8910afc8650f624439fd9543d8910bf48150f62442bfa0c6418910cfc649cc62443bb60863189109fd8790c62442bfa1a4318910e7f6590c62443af1924318910bed8290c624427fe1d4318910afc8650c624433f9d94318910e7f6550c62442fbe094318910bf48150c624433fe0c7650910cfe831d9424433f60c7650910cfc831d9424433fddb7350910cfc76dcd42442bfa187350910cfc761cd42442fda047350910cfe76d8d424433f1db6350910e7f65d8d424427fa1c6350910cfc7618d424439fd946350910cfc761c5424439fd9674cc910afc865d3324439fd9574cc910bf4815d3324427f21974cc910cfe76d93324439fd9764cc9109fd87193324433f9d864cc910cfc76193324439fd9464cc910dbd7419332443bbd9362cc910eec64d8b32443bb19062cc910fce84cca32443f3613328c910cff841d9324433fa10764c910cfd841d9324433f210764c9109fe86dd1324433f1db644c910e7f65d91324427fa1c644c910cfc76191324439fd94644c910dbf7419132442bfa1b3290510cfe76cca414427f61f3210510afe86cc8414433f9db3210510d7d75cc8414433f612768c510cfd829da314433fd91728c510cfd74d8a31442bf219428c510cfe7650a314439fd95428c510cff645c8314433f5d3620c5109ff8750831442bf219420c510cfe76508314439fd95420c510afe8690e214433f9da43885109fd8790c21442bfa1a4308510cfe7690c21442bf21943c8110bf48150f20443bb50f62c8110eec6350b204437e50d7288110bf88350a204427f21d4348110afc8650d20442fd2054348110eed43d8920442bfa1a3148110e7f658c5204437edd37348110bf9841cd204437e1d07348110efb64d8d20442fe6106348110bf88750d20442fe2194348110f7b6550d20443fa50f6248110fe94318920443fa2194248110feb8350920443fa20d4248110feb7350920443fa1cd4248110feb6350920443fa18d4248110bf984cc920442fee113248110ff143dc520442fe6107148110df8731c520443fc6107148110ff1831c520443fc50c7148110bf9848c520442fe6103148110cff74dcd620433f1d07358810afe87d0d62042bf21d4358810eef8358a42043bb20d6290810eef8458a32043bb211628c810cff845d8320433fa11760c810cfd845d8320433f211760c810afd86ccb410433f5db32d04109fe87cc941042bf61b3250410cff76cc941043bee116244010ef88358910043be90d6244010d9f825db else 0x35f5d76310520ebf64d8c414827f61c6310520cfe7618c41482df6146310520d7d7518c41483afd906310520cfe76d93314837b9da42cc520d7d75187314837d61c61cc520ef76418731483f990861cc5209fc865d2314833f9db648c520aff80592314827f61c648c520cfe76192314836f5d0648c520bf581192314837761c638c520f5d8518e31483b7d90638c520edc6418e314837b9da428c520fcc6390a314837b90a718c520afc86506314837e505708c520cff841d9314833f610764c520cfc76d91314827f21d644c520cfc76591314837b1da424c5209fc87509314833f1d9424c520bfb80509314837b21d424c520dec7650931483ebd91424c520feb80509314827fa1e614c520cfc76985314833f1d8614c520cff849d8314833f212760c520cfe769d031482bf219740c520cfe765d0314833f5d9740c5209fc865d0314833f9db640c5209fd87190314833f9d8640c520cfc7619031483b7d93630c520edc6418c314837b9d2720c520bef845c8314837b9d1720c520ded745c831482fb61e420c520dee7690831483bb9da420c520eed76908314837b1da420c520fcf6390831483f318e420c520ef764d8431483f990b610c520ef574d8431483bd190610c520fe642184314827f61f410c520cfe76d04314837b5cb410c5209ff8750431482bf219410c520cfe76504314833f5d9410c520ded7250431483fa90a700c520df9745c031483fa909700c520df9415c031482bfa1b4388520afc8650e21483bd50f6188520df9435c2214827f21d4348520afc8650d214837e50f7048520cfc639c7404833f9cc61d0120afe868c7404835f5d631d0120ebf648c740483b718e31d0120cfc631c540482bfa1a3150120edc638c540482bf21941cc120ded7250730483b718e414c1209fc8750530482bf219414c120edc63505304837bdc9414c120cff845d8310833f611760c420aff865d0310833f5d9740c420bfb805d031083e7d0e7290f10f9f435ca43c433fddb7350b10cff761cd42c437edcf7050b10df8731c142c42bfe1974ccb10bf7815d332c43f3a13328cb10fcd84cca32c427fa1f32507109fc8750d20c437ee11700ca10df8845c032842bf61b32906109fd87cc841842bf61b3210610d7d75cc841842bfe19428c6109ff8750831842bfe19420c610afd8690e218427f61e4308610afd8690c218437ee117008610df8835c0218437e90d7008610bfa83dd120842fea0c7448210dfb74dcd20843de6147348210df8741cd20842fea1f4348210efb76d0d20842fea1e4348210efb7690d20843ee1d24348210bf88750d20843bedd94348210bfa8710d20843bedd84348210fbb7410d20843fadce4248210fe87390920842fea0c7148210df8731c520842fea0c4148210cff645cb634439fd957418d10ebd7419063) else (if j<7 then 0xfe0564d8d20afe86193634833f1927398d20cfc649c6634837d6107158d20f6c825d463483de2017518d20d7d759d063482bfa076418d20afe8199063482bf2056418d20d7d75190634836f5d06418d20e7d7519063483af5d06418d20afe8119063483b75d16318d20d7d759c4634833f1927118d20d7d755c463483b758d7118d209fc865c743483e7d0e7190d209fc865c6434833fe047650d20cfe811d9434833f6047650d20cfc811d9434827fa1b7150d20cfc819d8434827f2197110d20cfc639c742482fba076390920f6d8518e42482fba046390920cfc631c5424837bdcf7150920afd84d8f614833f5d363d8520afd8498f61482bfe1163d8520b7d8518f61482bf61063d8520afe8690f61483afd9243d8520afc8650f614837b9ce42d8520eef6390b61483bbd8d42d8520afd84ccb61482bfe1132d8520cfc649ce614827fe1d4398520afc8650e61483bd50f6198520ddd841cd614833fdd36358520afd8418d614827f21d4358520afc8650d61483771cd4358520afe83d9061482bfa0e6418520afc83590614836f5d06418520bf58119061483af5d06418520afe83190614833f1927318520cfe765cc614833f9db6318520afe8398c61482df6146318520bf58118c614839f6146318520ede7318c61483b75cc6318520ef68118c61483bd60463185209fd87d0c61482bfa1b4318520dbd74d0c61482fd60743185209fd8790c61482bfa1a4318520ebc6490c61483e7d0e43185209ff8750c61482bf2194318520dde7350c61482fde0543185209fd8710c61482bfa184318520b7d8510c61483afd904318520dee7390861483bb18e4218520eec6350861482bf20d6118520ef57458461483bd5cd6118520ef54358461483be1917018520ef8635c061482bfa0f4218520afc83508614833f9db63d0520afd8298f414827f61c63d0520cfe7618f41482df61463d0520bbd8418f414833f9db32d05209ff874cb414833f9d932d0520edc634cb41482fd20532d0520cfe76d8e41483afd936390520afd8098e414833f9d86390520ebc6418e414827fa1a7650520cfe871d9414833fe0c7650520cfe831d9414833f60c7650520cfc831d9414833f6087650520cfd801d9414833fddb7350520cfc76dcd41482bfa187350520afd861cd414833f1d87350520bed821cd41482fe6007350520cfe76d8d414833f1db63505209fe8798d414833f1da6350520edf6398d41482bf60a6350520afd8098d414827f21d6350520cfe7658d414833f1d96350520bf48158d414827fa1c6350520cfc7618d41483b758c6350520bf68118d414833f1db3250520bf980cc9414827f21d3250520cfc764c941483b718d3250520bfb804c9414827fa1e6150520cfc76985414833f1d86150520cff839d8414833f20e7610520cfe76d8c4148 else 0xcc7158840eee811cd62103bb6047358840eef73dc562103bb1cf7158840eee831c562103bb60c7158840eef731c562103bb1cc7158840eef8158a32103bb205628c840cff815d8321033fa05760c840cfd815d8321033f205760c840eef8158832103bb205620c840cfc87589311033fe09760c440cfe825d8311033f609760c440cfc825d8311033f5da720c440aff865c8311033f5d9720c440bbf845c831102fee01720c440eef8358b21103bb20d62c8440cff835d8211033fa0d7608440cfd835d8211033f20d7608440eef8358821103bb20d6208440dfb835c0211037e20d7008440cff76dc542cc2bf6187150b30cff761c542cc33f1d87150b30dfb71dc142cc37e1c77050b30df8711c142cc27f21d4258730cfc8750961cc2bf6087650730cff76dc941cc2bf6187250730cff761c941cc2bfa1d6250730afc8758941cc3bbdc96250730eec7258941cc35f5d66210730bbd8498841cc35f5d56210730aff865d221cc2bfe1941887309fd87d0421cc33f5db41087309ff8750421cc2bfe194108730cfd7650421cc37e5057008730dfb845c0218c33fe047650930cfe811d9424c33f6047650930cfc811d9424c33f1db7150930afe861c5424c33f1d87150930cff8750b614c3bd20542d8530cfd74d8a414c2bf6087650530cff821d9414c33fa087650530cfd821d9414c33f2087650530cff801d9414c33f6007650530cfc76dc9414c2bfa187250530cfc761c9414c2fe6007250530afe87d89414c2bf21f6250530eef72d89414c3bb1cb6250530cff841d9214c33f6107648530eec8158a420c33fe1d62d0430cfc87589410c33fe117608430cfd845d8210c37ee117008430bee81dcd42c82fba047350b20bee83dc542c837bdcf7150b20bee831c542c837be1d42cc720fe48150b31c837be1d428c720fcc8350a31c837b50a718c720dec8750931c833f5da740c720bed829d031c82bfe19740c720cfd765d031c83bbe19720c720bef845c831c837b9d1720c720ded745c831c82fbe1d420c720def8750831c82fb61d420c720dec8750831c83bb5d9420c720fae7450831c83eb5d1420c720fcf8350831c83f320d420c720fe78150831c83f9205420c720cfe639c740c833f9ce61d0320d7d758c740c83af59231d0320ded728c740c833f98c7150320ded429c730c837b5ca41cc320ded7250730c837b508714c320ede6390530c837bdca414c3209fc8750530c83b798d414c320def7250530c82bf21d4358a20cfe631c542882bf20d4298620bf980ccb418827fe1d32d0620ede634cb41882fd20532d0620bfb804cb41882fe60332506209fc874c941883b798d3250620bfb804c9418833f21d624c620aff865d0318833f5d9740c620efb865c0318837e5d1700c620ef543586218837e50d7088620afd81d9363482b))) else (if j<12 then (if j<10 then (if j<9 then 0x70cc841e7d655c332107f3a03328c841fcd80cca321073fe01760c841cfe805d8321073f601760c841cfc805d832106ef6033250441afd861c542cc7bd6187150b31cff76dc142cc77d1c77050b31edd861cd428c7d76147350a31cff76dc1428c7771cf7050a31afd861c1428c73fdd87050a31ddc731c1428c6fd6047050a31cfd625c3418c6bfe016250631cfd62dc1418c73f21d4258231ef880509608c6bf60b4158231cff72d05608c6bfe094158231cff72505608c73fe007650931cfd801d9424c73f1d87150931cfc76dc1424c6fba087059031bed821c1640c7afdd26458831afd80991620c7afdd16458831ebc74591620c7bbe096458831eec82591620c6bfe016458831cfd64dc1620c76fe1d64d0831cfe805da420c73f6017690831def8758a420c6fbe016290831cff80dd9420c73f2037650831bef80589420c73fddb7050831ddf73dc1420c77ddc77050831df471dc1420c6bf6187050831cff761c1420c73f1d87050831ddc731c1420c77d1c47050831cff805d8420c73f6017610831cfd625c3410c6bfe016250431cfd62dc1410c6bf61a4298031ded7290a600c6bfe194298031eee6250a600c6fba087458031bed821d1600c6bf60a6458031ebf74591600c7af1d16458031aff82591600c7bee016458031ef880591600c73f9937258031cfd64dc9600c6bfe116258031cff74589600c7bbdc96258031eec72589600c7bee016258031ef880589600c67fa1f4258031afd86d09600c7af59342580319fe87909600c6bf61a4258031eed62909600c67f21d4258031aff86509600c6bf6194258031ebe64509600c7af5914258031eed62509600c6fde0542580319fe87109600c6bf6184258031dbf74109600c73f21d4258031afd82d05600c73fdcb4158031aff82505600c73fdc94158031f9f435c2438867f61e4398221ebd74190634873fe007650d21cfd801d943487be6006318121cff805d8430873f6017610c21cff74dcd600873f1d07358021afc8750d60087bedd37358021ef874dcd60087bea107358021ef9841cd60087bedd07358021ef8741cd60087be6047358021ef873d0560087be9cd4158021ef87350560087bedd33158021efb744c560087be5d13158021e7d655c732d03f3a07328cb40fcd81cca32d03afe19740c740cfd769c831d02bfe19720c740cfd765c831d036f5d1720c740b7d859ce21d037ee05700ca40df8815c0329033f5da720c640aff865c8319033f5d9720c640ef57258431903bee19700c640df9725c0319037ee0d7008640df8835c021903f3a07328c940fcd81cca325027f61f32185409ff874c8615033f9da720c540dbe749c8315033f9d9720c540cfd765c8315036f9d1720c540dbd745c8315037e9ca700c540df9725c031502df6167388540cff73dc5621033f1 else 0x46e046da46d206c9c6c3c6bdc6b586ab06a08698469006810678c66e4666065dc655864d4645063cc6348630c626461bc1f5c611460485fe85f885ee05e385d6c5cc45c1c5b745af05a485a0c59ac2ca02f34594c586858c8586858085808010857845724126c126c412856a0561c3810559855382e2c20c454b4545453d053705310526851c0511850704fa40db04efc4d944e544e183c184d9420c419c821844cec4c444b9c4af42ff434684a4c49c848d8485447ac03544728468045b4453044ac3bb84428438042d83b10423041884128010840a440443f9c3ef43e4c3da43d203c7802f43c1802f43bb83b102ff43a8c39e4396038dc3810376836c03618357034c8346833e4333c327031a43144309c2ff42f942f3419c82ed421842e2c2d842d002ca02c402b9821242acc2a2429a0291c287427cc276c26e82664260425a424fc245422c81f5c22c822c823ac232822c8226821c021842124212419c820c420401fbc1f5c1f5c1eb41e540c84126c0c840c841dd00c841d281cc81c440c841b781ad01a2819c81920189c17f4179403541710126c166803540354035400a800a8150000a815e4156015001500145813b0132c12cc0108126c035400a811e810a4110410a4118810200e1010a40db0110410a4102001080f9c0f180e940e100db00ce40c84035400a800a803540bdc03540b7c0ad40a080918084c084c07a406fc0630058804e0043803b403540354016802f4027001c80168010800a800035f5d67118d42d7d755c46350abf60363d8542afd8018f6150b3fd8d70d8542cfe765cc6150b9f6146318542ede7318c6150bb75cc6318542ef68118c6150bbd6046318542afd8018c6150abfa0763d8142afe8118f6050bbe60061d8142afe8118c6050bbe6006318142cfc639c46050abfa0c6118142cfe731846050bbe6006118142afe811d1600cb3fdd37158032cfc741c5600cafda0670ccb41fce80cca32d07f3603328cb41fce80cca32907f3603328ca41cfd64dc1329073fe19700ca41dbc845c032906ef60332d06419fd87cca609067fe0172d8d419ff825c3635067fe017218d419ff825c063506bf60363d8941afd8018f625067f6027318941eed8218c625067f60076cc9419fc865c332507f3a03328c941fcd80cca325067f600764c941cff821d9325073f608764c941cff801d9325073fa00764c941cfd801d9325073f200764c9419fe86dc1325073f219700c941bbd80cca41506bf60b63d8141afd8218f605067fa1f32d8141afe86ccb60506fe60332d81419fc874cb60506bf21932d8141bfb804cb605067f60a7318141ef98018c60506bfa0c6218141cfe73188605067f61f3218141afe86cc860506fe60332181419ff874c860506bf2193218141ded724c860506fee013218141e7d659c332106fd606) else (if j<11 then 0x138015468ee5cee5d537952ad5228ee5d26e5515d50fd3f693f693f694d79500d4f1c1cc94ebd4e5c0db14dfd4d794bed4cf54c4d4bed26e54b454a9d4a3d49b94935488d479d26e526e546ad460526e5413d413d45a544fd445526e5413d257143d1434d42c9422020c5419d413c2ed540953fc93f693ee53e853ddd3ced3c693b793b193a953a953a11398d390938613801377d36f9365135a93501347d341d337532cc5a0d322531c5316530bd30392fb52f301f5d2e892e0527a52d812d452c9d2a752c192b9403541f5d2b352a8d2a742184218528e929f12745292528e927a5288927e127a5274526e526e526e525f517f1257124ed246923e523612301227d21b1210920191f291e5d1db51cc51c4001691b751b14f8d11a6cbbc854b519c5191d185117f116dd15c914d913c512b1125111cd114910c50ff89cf10f750ea90e010d590c8d0be50b3d0ab90a3509b108c1083d074d06c9064505c1053d0494de7903ed02fcb9286e650278346901f434680355017100c90044ffc00168126cfef4fe4cfda4fd20fc9c6ab0fbf4fb70fac8f9fcf930f8d0f84c630cf7a4f6d8f60cf540771cf474f3f0f348a974f2c4f21c5454f1982f34f0cc594cf048efc4ef403bb8eebcee5cedd8ed543bb8ecacebe0eb38eab4ea300108e988e9046bdc3c1815006bdce880e7fce778d608db18e6ace604e538e4b4e430e388e3281500e25ce1fce178e0f4e04cdfc8df20d53cde78ddd0dd4cb310126cdcc8dc44dbc0db186e04d9b0dab8da34d9b0d92c0f9cd8a85fe8d800d77c0db0a974be20d6b0d608d53cd494d410d38c5454d29c3c18d218d170c4e0d080cb1c1188cffccf30ceacbe80cdbc0db0ccf0cc6ccbe8cb1cca98c9ccc4e010a41188c900c87c10a40f9cc7f84128c774c6f0c690c5e8c564c4e0c45c0168c3d80168c330c330c264c204c180c120c09cbfd0bf4cbe80be200db0bd54bcacbc28bbc8bb442ca0bac0b9f47158b9283c18594cb88003540168b7d8b754b6acb64cb5c857242f34b544b4e4b43c2f345724b394b310b28cb208b1600db0b0b800a8b0582ca0126c9414afb0af08ae84addcad34ac8cac08ab843c18ab24aa58a9d45724a974a8f0a824a77c22c80db05fe8a6f8a650a5cca524a4a02f34a3f8a3749cf0a2f07224a248a1c4a1406bdca098a01494149f489ea09e1c9d5085389cf09c009b349a44997898ac97e0975c969095c489c45c1c951c94749414936c92c4921c91989114906c8fc48f408e988df08d6c8d0c8c888be08be08b148a2489c489402f34889887f0876c86e8866485bc85385fe8844883c4831c8208816080b88034771c7f687ec07df47d047c5c7bb47b0c7a64799878f07848777c126c69846e046e042d00771c769875f0754874a073f819c8737472cc7224715870206f306e641f5c54b else 0x1cfe1cf5dce916f2d12511251cde9cd418fc1cce029a1cc817a49cc21cbc1cb19ca95c9a5c8d9c855c789c705c65db5b9c5b5b5b92301c579be41b5b80355c5193801b5b9c351b5b9771963098c85341dc495c434e1fc2ed5c3d5b5b997e96ea9c3d5c351c2f1c29123012301c1a1c0f8771dc099bff15ae0010917f144fd12511251bf25bea1be41be411251bde1bd39bcd92d456d1d8c85341c20c5bc5581084e1927a5bbd0594dbb70594d2a75377d2a752a744e184e192a752a75377c20c5baedba8dba2db9cdb9918c85b90db86527a5b8056309b7816951b720594d341d341d341c0e11413d26e5b69cb058b059896163083145380112512a752a75b6196d1d38016951b5b9b5352a74b0592a7563092a753801b48d17f1380163082ca020c5b451b3cc2ed53801274527452745b325b27d8ce583b583b5b1d5b12db085afddaf5958f5ae8dade5ad192a7532cd8451ac956d1d6bd9abc96f2d23012361aafdaa315ae19cbda9ada90465dd77180109a85da7fd26e5413c1f5d26e5a77889c4c205a719a6718c852a75a6341f5d26e5a58da5092a752d45a2b1413da461a3dda335a2b1a2515895a1a958f43468dc45589527441f5d2745a101a07c2ed59fd59f519ecd9e259da04e199d1cee5c2ed597e9589558959cbd9c5d9b9128e980a8276c276c276c5a0d2a756a959ae99a412a752d452d45999998f158959848dab997e9978996e1965c6e0595d9955594d117f1944c2f359411413d93459279914d914cee5cee5caddd91ad914d914cee5cee5c035590c9902040458fc02c402c418f3d2a752d45380138018eb98e118d698ce58c858bb96d1d6bd98b11341d8a6989c1896128895ae1802580a91b1588dc2c41885987f9875186a98601855984d420c44e1980a82ed45a0c4e1927a550fcb0586da5845126e583f183b583545a0d82d16d1d771822c9824d81ec20c420c420c5818c4e184e19818d8109288820c420c42f942f9580a9802567acc2057fa17b517ef97e757dcd7d497ca17bf97b517aa826057a4979c5796578e1783927a577d92d456f2d775577197718260577192a74c204b64d764d75a574d94e5d743126e573ad7328b0597280b0582c404e1971d82ed5341c4b9d7155341d70d15895704cdd4d413d6fed6f6926e56f2d6ea840452a756e016d596d1d28896c9820c44e1820c527a49414126c94156c156bd96b556af56a956a11698c126c126d695168cd413d686d680d67ad6729665d659126e5650d6488e1fd64043c1963a52a744e196309634563082ed52a752d4527a52a752d444e195b7d4ebd2d45341d28e962612a7561dc20c53b19617d611d60515f855f012d442ed5125112515e355d695d095c855c013e853b195b7d5b1d5ae15a5c2ed559b558954bed595558f558955811578d572d56a955dc2ed5551)) else (if j<14 then (if j<13 then 0x81e103c02050108150080c0a200c04010a88050100c2a20141e000c08030403c40300020680020000c26051006150106150682006200004050c0005098608030380404140003008104020554e061002150280c40000c02021018050e00040080020283000186002030a88000280c04011404080304c02281024103c02180108000181404200c30100018101404103c0200018800018102a2054300d0c0800081a01080213020004449e80601020a06000142620081c000c26060006063380406219c02030608180004060c000344860001808301030001038001f020813070100027e4000302080c0280830181020c00828480c18041018083008100c00100418000c020c0c06050604032881404205c1816401a000c2a050600c40600c20080c3a181404000085450a8040002100a020000c40183020a8040003100205010603000040420481c103010010c5201028204448100218601c010c0c01083000030044098000a01100408008604040400008404000183040082010200618081010201a030c000d01860c0902030002006180004030c00020808060600052280c02131c1e0201881d01840001010022000180d0100c50c00c000c06808602060180d010aa703034062000180d010804000301a021400060600c40980008031092170280c4001240618040610000a101004010c2a010201440002020280c2020042060080600113f6a04f1b5b8bbc8ee5c771e044997ea03ea034202be0215dca06e04035550fe01916c152745b5b819ca00e82f9600414dfdff99ff15fe91fe0c3145695022c92a75413d38013801380138011251d2c92469fdad38016d1dfd053801fc5dfbfdfbfcb058b059fb31faad77196951fa71f9eddca12d45896163456308b0596345c351e45d24ed6ea924698960b059f98df8e5b5b8b059f8856a9419c9f7ddf759f6b1c351f609f5192a75419d413c545527a526e403546e0527a5f49550fd50fd3c6894153800b05950fc5f881f5de4bdcc2138002ca1f411f38c2ca020c420c4c205611cc205a7fd89604045dca1b9cdf351f2cdf225f1e9f165a7fdf0e02605f039341d341d341def91ed5deee97a49a7fc2ca02ca094153801dca1ee65ee05ed5decd82ca03bb9e649ec55dca1d2c9b5b9ebf587f987f9eb4dda91eaedb9cdea8d87f83c183bb9ea09e9a9e901e859e7d5e751e6a9e649e5a1e51d2a744e182ca1695187f93e85e4bdd2c9380126e526e54e5c2ca1e3d9e45c2ca1e3d9e355e2ad28e9c291e229e1a5e120e1fdc65d2301e079c2f1dfd1df289cf1dec92889de21dd9ddd61dca1dd01dca1dbf923015ae1db745fe9db15da916bd9b451da0ce1fce1fd680dd989413d9c5d611da635611dd929611dd8a5a635d8202ed5d79dd6d1d629d4fc2f35d5a5d4fdd455d3d1d329d2c9d245d19c1f5dd0d else 0xd01820520c14520006060c0400c040d14040008100ca5d401a280401290988150b81030b85420680c2e181800150c1e000080c0a28300c00008545060000215101c0003004400030101814020307080002040c0d85c30705c0818082e101005870b88020300c00202004010c06180086010c0343010180601100a0d6380c40200c20083c06051002150d85c40781000183c020300080c0300038205406060608080e00030603c0018040c10600c010007050a85c1c183c30103407490c0203000100428140218010800018603028041c0313120d00060d0000c30200c18120c1e010180840001804181418030e94080183040284c061854180e0c2e0f0c00c4060081e19e8192b09808506810000c10020d0c06050629c3002143017080a0c01804260218000c018340428544e010980c3c33242a01b580c5060182a0d018a18020301a02141a04010618020341802141e010000c26281407270608000680c3020002e10041a0002880f030040a203c021702880c018343c5860041830240001080d0900c1820001c050c0a010c0184c4a281802101a000606130604050603430400cce021008080b99c042eac047a0200c2a30302a119c18000c26010283040400c0a0210100501060d060143060081a18041a0001092700008302020066706808606d9c0418101a6701080ad585404270183470000c2a02101e030a80845585404183c0200060085068040c00103005068200028101a0807830043014040d000909040001820201e050609a7078142e20001a080601450003c180510000d020304020001813010a050b840c0184c3078040c00100a030703440700806151006050083c40400c18180c300c078813018201825283008018305fc85418ab0c008024a200a1806020061c182a01000141828542e10554e1060240c0ca8a700060053840e0004a70700030200c180f100a080183440680c1818301a030c1806040041a03180618078604010041e205c040f0c000501860d045243a480c181d24300d0c080c0686040105430a820406008262000020506080f6484c18204c1e011503050c03c202030207804300613120d010044008000613020a0f0081400203c02050b88050084806201424000c0a0c0c00c40c028a02040003040f000183018382090182008140618001c105c1e040c06040006060c00430206c20183400183c0010082a030c0815081e050804060080c40400c02021018060080c4a500406001000020304c02281004010188120300406200010300c001814041c0008150081404200006020088050680c00201404150188000205430681826080180060085406181404010188060080030a80404001002156d00004299c1a000cf40006860d3380030a83806001010150280040003c04051002020e00040003420203c0a180) else (if j<15 then 0x2002150601850a8042010001e18141a161c2403060800010480a03060c0c0a84830a8000405018046040542008200c180c10130c02080186030101830600c040610080208000203060500830302030061b100c0302804400018180110020303060201840e0a848a2201006150088050619c0c2240ce101400100c0a0c0308050601830199c0218100a010c08060181440101406183006050c040c4212020189f90000c303000181944001030040500880004060c0c040f008200628041010042000080203100608041a10200610a82408018140230041c0f0c1c0f0186020700c30086006181402030c0a01080a0200861300800100d141a06040004098340c030400460681802000184c6000040618030a18018042a20601a060185410300010170c02130200018283c18100404030a88150b83c04203c240302898b020041e0214040e0808050903c020e030f0a0201424010702070204810060a8386020302408030380238142408030041c041c0406098e1701064a0105c301814181810240e0a820502808301810240e0780450200c020610260f000184020081c15030a0f018180a20341e0600081203000307018001e2c02020c18da95014021818040104060406020040e008c290c00430403402181418080c1a010c074b018a402203c0a030c0801950200a030c0c00060043070000218542e080c0803078384008081e18000a080d5218078041a2811520c078818010041e2008020f0c02130106040400c1a205c080d0c27290b8344098601e01068a0a0985c020d142e0d0804030a8617018081e20301c010005c50b8000205060a0c07004001b142e010001418285cd20d0cd2130183040100008185c040f0208010003030983c0606008a020081830004c02183400010c1e0600060f008402070183060040018540200030804030000215142a01020004060000c18000a170c3c03020044008601e1e2426000c30010006000986c3098040017020a01006242620001c060084c500a2426183830010c04010304c43584c20080027890c0a060c04180285c3098142e184c0205030801098183000181c011030030087040104c06081008020406cb0100430300002180800010c02000204c40b8602078143018482e020c06050b8618078483078480818101e010c061303004a018140a01030604028041c02020a08018142e20100a170c080600860a098342e01078c010200030a8041a0310000c0900c100d1b169006860806e2f200c1720000606290680c1000060c080662f200d1716900606cb0a8083018341002060a02008603000301a12040a0806b2da00c1410020a8750000343018302a184818080c100c08040604000409014101848100d0c0204060600090183a5832a00d1018290400c1a28201a1008180d0c1a0c081a0806060 else (if j<16 then 0x200c0a01100002030200628080c030c1e030804c70804010181840701820200c0018040c000c3006081c020986c9010402648402098449041c0307860f0980806200a92100c00040c30030804060086010101830903c20186c02181802040188500408120786080680e4e200c301506096b0789c06203c0c0306080d0200002203c0c000088c90100c3b58180627068a080300c1e20201e010003050a89c04186010030a85c5558141c01018aab028041c0314000d028604010000220000c0f008803068401018103338302030141803101a0804060d04080201804307c9d560310000301072b00838062000040f0c021808ce015384c4028042667102a030206670089c26204c1c0c0c1c0f0607f9028041a2014020d0c1e180006000c040533852b02838020316120006a9c4060154e131000060283040704c0a011000670084c40405c200aac2028382e181008150106050782030305c10181430170c0417040613041e060180018281018060000c50003c0205018a060184050400c30300c1e01101a060802030786010180830005c0a0310000f0280c4010042e18380610000a0e0780c50703c0c03100c01018084078182403101c0f09920106074a0602030203425580c1c0c12920f008304d581006021156010183040b81806180c2a0c0c2a08084e08040810102a0c0c061504060c00845400040e018003008142000040a1b24060d0c0c030403440400c1a18341e0304080d0300c3a48201a0f100008018344a4820060d101a060400c40680820780c1a1924061124060f0c04010780c40052420001806181010b8042a05010b490405c1821242a050105c5018141001101e030406020780430203c020d100a060080c40080806181000010c1c0601860407040f0300430402120781830080c0c0d101e030701840702310180030186c2e183c10185c3618200210141c10201e0c0c0a0600860604240503060e06041507040c0284150080c3a5d241e03060a000280802031410060186150400c3098080218480010480610481060380205124e030006020284000784060181404001430080680c0c280c1a060c04060900006280004060080c50080820200004199c04050c0005010667028405040405338600338181820182a10200c102026100026050c0a080986060104010119c3000040602030a04008000605140c01018004020081e010280c6078040004018a06078043020201e03028a15060400028081e01018c00028080215018c030104080784010705f90080c302800061830040e01880e0a84050100c0020101005018927000400010203000081c18081c08078804090200205030c04010200605008c080181004200d4e10140408018805018000420041c0c0c06150706010e0383248300205100401028600018405060542420 else 0xa8084e06100c011383c40785c2fc814020f100a010786000080c0820081e030c0a0600004402830100610260e0085440103810184c1c0f0c040e00860607840e0784c0420100a0801880f0304040280c0c0114080601879a040c0401860433840403004062060181014260c09080407008303004060410100601810415010100300ca46060558e181068000c681707862b04080e0786ab0700c1e20a41020081c1aa4080d0e520309834400048080d101a020200c4021a41e1808d214a40803068813030343040042618101e12ac080007880e098412068413040183019a4295810060f125613078104020481a1810060d0c1a010984840c034209818020d10020f0c061701840307840403000303004261834021e0308040704c3c481826184c00060c00010285c4098000206102e060280440b800202054040110020c07064b0406cb080613081a010980c40c0180a1861a01008300f0c300c07860c0701830703420000c1a1800020f0c020d06060109820360c1720000403440106c181e40180806880009034182008240d0c1a120d8304030342030481a18200c01000802030040008145405040040d5018040c0d860c0686c0c12140406000204010185400101d2a081a03080c0c08360c081e01a84a44098041a1808100f030000230c4020d004a450103424180018020684850204c1c184c000e030802090140c205c10401420600c30180c2410482a101024030c0806080213080805010041003180a0102008402b1c20)))))
def g63H7 (j : Nat) : Nat := (if j<1 then 0x128000000000000028760000000000000000000000000000000000187a8001a460000000000000000000000001e6d000101d00000000000000000183f000000000000000000000102e0007a5240d8001e5b00000000000000295e000000000018fb886800064c0000c8341c8000000000000000007213034f87c25e8001a0300000001984000000000001fa0000000000000000068c80000001e7d0000000000000012360000001095000167c0000000000000028c2a88f1a2000689e0000000000000000061400000000000000000060d40000000000606e000000000000000000000000000000000000000000e4b8000291800000000454528000000000000000000000000000000023e0000000000047180000000000000000000000000000000000000122b0000000000000051a00000000000000000000000000000000500e00000000000158000000000000000000001e378000440813a0000001e8080008598000000000000000000000000000000024b000000000000000000000000000000000005a3800058932040000825000000000000000001a29000000000000000000000000000000000000000000000000000000001026000000000058900000000000000000000000000000000000000060000000001c4500000000000000000000000000000001a26800000008b00000001a8180000428000000000184f0a5162f800000001b600009ba000000000000012580144000000000049920000000c568000e538000000000000000000000000000000000000000000000000000000000000000000239000082d8000a5c0000000000184398e2000000002700000000000a4021b80000000000000161080000000000000000000000000000001a5480000000001c8ad01a000000000011c208b0000000000000000000000000000312800000000000942000000000000000000001246800140e80000000001c07e8e681c90c00007938000000000000000000000000000000000000000000000000000000000000000867800000000000000000000000029100000006068000282c000000000000000000000a6c2040000190541b484c00078a800000006840000000585600069a8000000000000000000000c52000000000000000000000000181200000000000e6f0000000000000000000003980e188000000013200000000000001a93414c000000000000000005173c738001a5f0000000000020c000147ca99d23cb24e61fe04e00000000000000000000000000000000000000000000000002540000000698c00000000003962000503e0000000000000000000000000001883a924476905a00001060000000000017742e000000049b200041869160800800808000400800801400164a0012104080cb else (if j<2 then 0x7d80000000000000000000000000000000000000000079a6000006b65e00000000000000000000000000000000000000000000000000001648000000000000000000000000000038ee000000000000000000000000000000000000000000000000000050d60000001a55000000000006624a2e000000000000000000000000282400000000000001a770000000405c00000000000000000000002bf13e0001937008000000000000000000a020000000000168f0000223800020e000000000000007190000000189059e40000000000000127288820002866e8f8000000000000000000003232a260001c8d0000000000000000000000000000512600079e1a3a800000000e12810000670000000048cf029f8140001a1e000000000000000000000000521400000012758000e4d000000000000002198000689600029d4000000000000000000000000000063d00000000000611800000079f80000000000000000000000000000000000000060da00000000001122c55e8a248800000000000000000000000000000000000000000079fe0000182000000000008060003910000000107b800000000000006a1800000000000001892800000000000000000000000026a80000000000000199a2590000000000000070f6000000000069ad085800000000000000000000000000000ca000000000028aa000000027a69cc40d00000000000000719600018c6000000000000000000000000000000000000006a300000000000000000000000005a280000000e4a8208000000000070860000000000000000000000000000000000000000000000000000618a00000000000000000000000000000007078000000000000000000001e92081800060cc00000000000001e19000100ac18e6340000000000000000000004889871000000050bc00040840000001c5d09942788000000000000000000000000000000000039de0000000000396e0048000a0f0000000000000079fc43f88520000000000000000011a4000608c0000001676000200000000000000000000000000000000000000000104300000000000c800001e5f800141422420000000016100441e800000068b427980000000000000000000000000000000000485e00000000000000000080aa3c000000000000000000000000000031afc42000000041160000000000000000000016228000000000000000000000000000000000000000000000000505465a80000000000000000000000000000000000511c000000000018dca478000a51800000000000002a0b805e8bb43b00000000000000388065a0001289800043170d868e9a2400000000000000000000083a60700000000000000000000000000000000000000000000000000244800122cc828000421c0000000000000000000 else 0x181c00031ede74315c000000000000000000000000000180c80000000001a08800000000000000000a28000000000000000000274c06000011be00000000000000000000000000000000000e))
def g63D8 (j : Nat) : Nat := (if j<14 then (if j<7 then (if j<3 then (if j<1 then 0x2fab8c85884ff7650b10bf6e0a16213f5d842c427ebb665884fd768cb10f9e65196213fdd932c427ebb0658857d750cb10beae2196215f5d731c42bebae81886bd64d0310beae3a06217ddc540c42fab8e61886de634c310beee298621bb58b20c42fab8e41886ed6248310beee2906213fdc9648427eb94c7084fd76d0e109faed21c21e7d0e438427fbb287085fb7050e109faec21c215f5d443842fcb8087084fd76d0a10d7ac9a14213f5da4284376b1485085f97090a109feeca1421bb589428427ebb085085f97010a109faed994213f5da32843e799465085f9708ca109feec994217d1c5328427ebb0650857d750ca10bf2e0194215f5d441842fcb8043086fb7648210fd48490421fa50920842fcb96210867f65d91109fae5b22213fdc9644427fb82c88867f6519110cfecbb1a213f5ca634427eb84c68867f6518d109fae431a213f9db434433fb2e86886dc63d0d109fced21a219fd9643443cfa1c86884fc7650d10cfecaa1a217d1c543442fdb8286884fe7610d10afaea21a219fd94434435fb2086885f67110d10bf2e021a219fd97624427fb82c4884fe7618910cfeca312213f9db424433fb2e84886ef62d09109fced212219fd9642442fb38c84885f970909109f8eca12219fd95424427f3b0848867f6510910d7ec821221bbd8842442fcb8084884fe76cc910cfecb99221bbd8b324427f3b4648867f658c910db8c719221f3cca32442fcb8464884fc764c910cfeca992213f9d832442beba8648867f650c910ddec4192217d9c432442fcb8064884fe7690510cfecb20a213f9d841442beba8828867f65105109fced18a219fd96314427f3b0628867f650c5109fced10a219fd96214427f3b0428867f65085109fceda02215f5d7404433fb2e80886bf64d0110bece3a02219fd9540442fa38a808867f65cc110bece3982213f1d9304433fb2a60886dc634c110be8e2982213f9db204433fb2e40886ef62c8110bece3902217e9da20443bdb2c40885f97288110cfeca90221bbd8920442fa38a40885f87648110ef6ca90221fad8920443f431240887ea4248110fd28490221fcdc520443f838a408867f65c4110bf2e5882213fdc9640427eb94c6084fd76d0c10d7ac9a18213f5da43043cfa1c86084ff7650c10dbcc6a18213f5d843042beba886084fd76d08109faed21021bb58a420427fbb284086ed6250810bf6e0a10213f5d8420427ebb664084fd768c810ddac519021f3cca320427fbb264086ed624c810beee2990213f5d832042beba864084fd72984109faeda08213fdd9410427ebb6620857d75cc4109feec988213f5db210427fbb242086f96244010b3aeda1c87b35db328ca5fbb28220cdf764c4319b8e6b22433edc16448677bb24210cdc73591109dee4b22212fdd1624426e39ac4884fb7644010 else (if j<2 then 0xdecc2a08613f5d8410c2beba8821867d65104309faed908619f597210c376b1642184fd7688430cfacb10861bd586210c27fbb2421867d6548430ddac490861bd985210c27ebb0421867d6508430bf2e0108613f5db43c82f6b9687904fd7690f20f3e8721e413fdd943c82fdb8287904fd7610f20afaea21e417b5c843c8377bb285904fd76d0720bdae5a0e413f5da41c827fbb283905fb70507209faec20e415f5d441c82f6b9083904fd76cc720afaeb98e413f5da31c827fbb263904fd760c720bdae418e415f5d740c835eb2681905ed72d0320bdee4a06417b5cb30c836f31a61905ef724c3209faeda1c413f5da43883cfa1c87104ff7650e209faec21c415f5d443882fcb8087106bd64d0a20bf2e1a14417edc142882fcb8665106de634ca20bf6e0994413f5db418827ebb483105f970906209feeca0c417bdc9418827ebb0831057d7510620bf2e020c413f5db31882bebae63104fd768c620bf2e118c413fdd931882f7b9263104fd760c620bf2e018c41bd58621882fcb8443106f66148620bf6e090c415f5d6644835fb24c8904ff72591209fee0b2241af590644836fb1cc6904fd7298d209fae131a415fdd563482dfba2c6905bc7458d20beee2b1a417d1c563482beba8c6906dd6318d209fceda1a413f5db43482f6b9686904fe7690d209faed21a41e7d0e434827fbb286904fc7650d209fcec21a413f5d843482beba886906bf6410d20bdae421a417e5c0434835fb2684905f970d0920bdced212417b5d242482fdb8284907af6450920f58c8a1241fadc142483f438284905f970cc920db8c6992417edc1324837bb0cc29057f7558520b7ee8b0a416f1d161482efb9ac2905dc7358520deac230a413f9db414827ebb682905ed72d05209fced20a413f5da41482fcb8482904ff76505209f8eca0a413f9d8414827ebb0829057d7510520d7ec820a417b5c841482fcb8082904fe76cc5209faed98a415f5d7314837a30e62904fe768c5209faed18a41b718e31482fcb8462904ff764c5209f8ec98a413f9d8314827ebb062905ed720c520deec218a417e5c0314837bb0c42905f97088520de8c290a417edc121482bebae80906bf64d0120bdae5a02417bdc940482f6b9660906dc634c120bdee4982413f5db430835eb2686104fd7690c20f3e87218413fdd943082fdb8286104fd7610c20afaea218413f5db410837b30e82104fd76904209feeca08417bdc941082fdb8282104fd7610420afaea20841af590410837ab0882104fd76cc420afaeb988413f5da310837ab0c62104ff764c420bdee498841bd985310827ebb062104fd72d93109fee4b26215f5d663c427eb94c7884fd7218f109faeda1e213f5da43c43cfa1c87884ff7650f10beee2a1e213f5d843c42beba887885f57110f109faeda16213f5da42c4 else 0x27fbb243a067d6548740bf6e090e813f5d821d033eb2843a05f970087409fae531c813f5db329027ebb465207cf328ca409feec994813f5d832902beba865205f9700ca409fae530c813fdc9619027ebb6632057d75cc640decc398c813f5da319027fbb263204fd760c640deac218c817e5c0319027ebb643204fd7688640deac310c813fdd9219037b30a43204fd7608640bf2e010c815f5d4635027eb90c6a04fe76cc9409fced19281f3cca325027e3b264a04fe760c940afaea192817e5c0325027eb96c2a04fd72185409fced98a815f5d7315027f3b462a06dc638c5409f8ec98a813f9d831502fcb8062a04fe76c85409fced10a81bbd8a215027e3b242a04fe7608540ddec410a817e5c0215027eb94c6206ef7358840ddce6b1081bb5cd621037639ac4206ef7158840ddce2b1081bb5c5621037638ac4204fd76cc840ddac5990813f5da3210376b1464207cf328c8409feec990816fdd13210376b1264205fb704c8409faec190815f5d43210376b1064204fd72984409fee4b08813f5db31102bebae62206ee62cc440ddac5988813f5da311037731462206ed628c440deac3188817e5c2311027fbb262205bf744c440dbcc698881bb9893110376b1262206f6614c4409faec18881bb9883110376b1062204fd76c8440ddac5908813f5da2110376b1442204ff7648440b7ee890881bb58921102fdb8242204fd7608440ddac4108817e5c0211027eb96c9984ff72593309faeda16613f5da42cc27fbb285985fb7050b309faec216613f5ca61cc27fb92c3984fd76d07309faed20e617e5c241cc27fbb283984fd7610730afaea20e613f5db21cc27ebb443984ff76487309faec10e617e5c021cc2bebae81986bd64d03309fee4b24613f5db428c27ebb485186ed6290a309feeca1461bb589428c27ebb085185f97010a309fae530c613fdc9618c27ebb683186f661d06309faed20c613fdd9418c2ee39a83184fd7610630afaea20c61bd584418c2fcb8083184fd76c86309faed10c613fdd9218c2ee39a43184fd7608630bf2e010c613f5cb644c27f3b684984fe76909309f8eca12613f9d8424c35fb2084985f970109309fae5b0a613f5c8614c27f3b682984fe76905309f8eca0a613f9d8414c2beba882986bf6410530bbce620a617e5c0414c27f3b642986f461c85309fced10a61bbd8a214c27e3b242984fe7608530ddec410a61bdd84214c2fcb8042984fe76d0130afaeba0261afd93404c2ef39e80985dc73501309fee4b20613f5db420c33eb2e84186bd64d08309faed210619f596420c376b1484184ff7650830cfacaa1061bb589420c2fdb8284184fd7610830cfaca210613f5ca610c27fb92c2184fd76d0430cfacba0861af593410c27ebb4821867d6590430deac3208617e5c2410c27fbb2821867d655043)) else (if j<5 then (if j<4 then 0x41b7ae919083bb58a32107e79946420cff764c841cfaca99083b798d3210776b126420df7714c8419faec190835f5d4321073eb286420cff72580419fae5b26633f5c364cc73eb2cc998e7d65593319fee4b26633fdc164cc73eb2cc598e7d6558b319fee0b16633f5db42cc73eb2e8598cfd7690b31cfacb216633fdd942cc73eb2a8598df47150b319faec216639f59442cc73eb2c8398d7d7510731cfaca20e639f59660cc73eb2ac198cff72583319fee4b24633fdc1648c67fb82c518cfd76d0a319faed214633fdd9428c6ee39a8518cfd7610a31beae2214633fdc9608c67eb96c898cfd70d91319fae1b12633f9db424c75fb268498cfe7690931ddec5212633f1d9424c777b128498cfe7610931bbce6212637d9c4424c67f3b48298cfe7610531afaea20a633f5cb604c67eb96c818cfd70d90319fee4b20633fdc1640c67fb82c418cfd76d0831d7ac9a10633f5da420c776b148418cff7650831ddac4a10637ddc5420c67ebb08418cfd76d04319feeca08633fdc9600c67fb82c990cfd7098f219faeda1e433f5da43c87cfa1c8790cff7650f21be8e2a1e433f5d843c86beba88790ebd6410f21bdae421e435f5d441c867eb86c910cff7059221afaeb31c433f5c2638867eb80c710cfd76d0e21bdae5a1c433f5da43887cfa1c8710cff7650e219faec21c435f5d443886fab888710ebd64d0a21beae3a14437ddc542886fab8e6510ede634ca21beee2994435f5d7318867eb86c890cff72591219fee0b22433f5ca634867eb84c690cfd7018d219fceda1a43b718f434867f3b48690f9f4390d219f8eca1a433f9d843486beba88690ded7210d21bece221a433f9db424875fb268490df671d0921be8e2a12437d9c7324867e3b26490edc634c921be8e2992433f9da414867f3b08290d7d75105219fced18a433f9d8314867fb82c810cfd7098c219faeda1843af59343086f6b968610cfd7690c21f3e87218433fdd9430876f31a8610df77150c219faec218435f5d4430867ebb68210cff76504219faed988435f5d7310867fbb26210efb4398021df48730043be50e600877c21cc010efb4198021df28330043becc6600877c98cc010efb7458021df4e8b0043be5d1600877c3a2c010efb7358021df4e6b0043be5cd600877c39ac010efb4358021df486b0043be50d600877c21ac010efb4158021df282b0043becc5600877c98ac010cfd7298f409faed996819f59732d027ebb465a067d658cb40f9e65196813fdd932d033eb2a65a05fb704cb409faec196815f5d432d033eb2865a05bd740cb409fae530e813fdc961d027ebb663a057d75cc740cfacb98e813f5da31d033eb2c63a05f9708c7409feec98e819f59531d027ebb063a067d650c740b7ae818e813f5db21d033eb2e43a05bd74c87409faed10e819f59621d else 0x4437fb1462885fd740c510dfec818a217f5c8314437fb1062886ff6488510df8c710a217f5d021442ff39842886fc6308510bfce7a0221bf18f404437e31a80885fd74cc110dfec9982217fdd1304437fb2260885fd74c8110bfce790221bf18f20443f6a1640887fb6388110ff0c710221fe90e20443fca1c40887f94288110ff66510221fe4ca20443fd18c40887f83188110bfee890221bfd9120442fe39a40886fc6348110fda8490221fedd120443fc3a240887fb6448110ff0c890221fedcd20443fc39a40887fb6348110ff0c690221fed0d20443fd21a40887f94348110ff08690221fed0920443fca1240887fb3248110ff26490221fe1c520443fd20a40887f84148110ff46290221fe0c5204437e31e20887fa43c4110ff28588221feccb104437fba2c4086fc7458810dfee6b1021bf1cd620437fa1ac4086fe4358810dfa86b1021bf10d62042ff39e84086fe63d0810bfce721021bf98e42042fe39a84086fe6350810bfce621021bf98c420437eb2664086fd644c810dfc8730821bf50a610437f994c2085fe73d0410dfcc7a0821bf58b41042fe39a82086fe6350410dfac4a0821bf58b310437eb1262085fe73c8410dfcc7908217f1cd210437f31a42087fa4344010ff28488021fecc9100427fb82c5a1cfd72987439fae130e873fdc961d0e7fb82c3a1cff7258343f3e8731487e7d0d6290e7fb82c521f9f43986439fae530c873f5c26190fcfa1ac321cff72586439fee0b0c87e7d0e6090fcfa1ac121cff72582439fae1b12873f5cb6150e7eb86c2a1cfd72185439fae030a873f5cb6050e7fb82c421cfd72984439fae1308873fdc96110e7fb82c221cff72580439fae131e853f5c261d0a7fb82c3a14fd7098e429fae130c853fdc16190abeba8c6a14fd7018d429fae1b0a853f5c06150a7eb84c6214fd70984429fee0b08853f5c364cca7fb82c9996bd64d0b329fae130e653fdc161cca7fb82c9197ce74cca32f9ae999465f39c7328cbe6b8e65197ce70cca32f9ae1994653f5c2618ca7fb82c3194fd70d91329fceda1265afd93424caef39e84995dc73509329fae1b0a653f5c0614ca7fb82c8194fd70984329fee0b08653f5ca63d067eb84c7a0cff7058b419faed99683bb58b32d067ebb465a0fcf328cb419feec996837d1c532d067ebb065a0d7d750cb41b7ae819683bb58832d067fb92c1a0d7d7598e419fae531c833f5c2639067fb82c520cfd76cca419faed19483f3cca329067fbb26520cfd760ca41afaea194837d5c432906bfbaac120e7f75582419fee4b04833f5c8635067eb80c6a0cfd70d89419fced992833f9da325076e31c64a0fcf328c9419f8ec992833f9d832506beba864a0df6710c9419fae5b02833f5ca631067eb84c620cff70588419faed990839f597321067ebb46420e7d658c8) else (if j<6 then 0x120bf8e6a0241bf18d40482ffb8a80905fc7150120df8c2a02417f5d3304837fb2660907ed42cc120bfce3982417f5c7304837fb0e60906fc61cc120bfee898241bfd9130483f6a1260905ff714c120bf8e298241bfd8530482ff38c86105fc7150c20dfc8730841bf90d610837ea1ac2105fe73d0420dfcc7a0841bf98e41082fe39a82106fe6350420bfce620841bf98c410837eb2462105fe718c420dfaec18841bf59031082ff39cc9885fd7299310bf8e6b26217fdc964c42ffb92c7885fd72d0f10bfae521e217fdc943c42feb9087886fe43d8b10df887b16217f9ce62c437f21ac5886fd4358b10bfce7a1621bf18f42c42ff39c85886fe6390b10dfeeca1621bf1d942c42fe39a85886fe6350b10df8c6a1621fedc142c43fc38285885fe7310b10bfee9996217f5d332c437fb2665886fd64ccb10bfae9196217fdd132c437eb2265885fd740cb10bfce7a0e217f5cb41c42fe39a83885ff7250710bfee498e217f9cf21c42fe39a43885fe73d0310bfae998621bf59330c42ffba261886fd644c310bfae9906217f9cf20c437f31e41887ed42c8310bfee890621bf59120c42fe39a41886fe6348310fda8490621bfd0d628437f21ac5086fd4358a10df886b14217f9cf428437f31e85085fe7390a10dfcc7214217f1cd428437f31a85085fe7310a10dfcc621421bf593328437eb2265086fd4358610dfa64b0c21bf98e418437eb1483085fe7310610dfcc620c21bf588418437eb2463086fd628c610dfac818c21bf588318437eb2443086fe6388610bfce610c21bf98c21843fdba241087f87448210ff6e690421fe1cd20843fda1a41087fa4348210ff28690421fe10d20843fc38a41087fa4148210ff08290421fe8c520843fc18a41087fa43c4210ff28588421feccb10842ff398c8885fd7219110bfae9b1a21bfd9363442feb96c6885fd7418d10dfec831a21bf19063442feb90c6885fd72d0d10bfced21a217f1da43443bfb2c86887bf6490d10f78c921a217f5ca43442fe3b2868877f6550d10bfee4a1a217f9cc43442feb9086886ff64d8910df8c9b1221bfd8f624437e31ec4886ff43d8910dfc87b1221bf50f624437e21ec4886fe4358910dfa86b12217f5d0624437e320c4885fe7318910df8c6312217f9cf424437e31e84885fd7490910bfce721221bf18e424437fbb284885fe7650910bf8eca1221bf1d942443bfb2a84885fc7350910dfcc6a1221bf18d42442ff39884886fc6310910bfced992217f1db32443bfb2e64885ff74cc910bfae999221bfd93324437eb2664887ef62cc910fd8c5992217f5d232442fe3b2648877f654c910bfee899221bfd91324437eb2264885fd740c910bfce619221bf18e414437fb1482885fe7310510df8c620a217f5c8414437fb1082885fd748c510dfec918a217f5ca31 else 0x4482ff39cc8905fe7199120bfae3322417f1cd64482ffb8ac8905fc7159120bfcec322417f9cc64482ff388c8905fd7119120bfae9b1a41bfd93634837eb26c6905fe71d8d20bfae3b1a417f5d2634837fb24c6906fc6498d20bfce731a417f9c663482feb8cc6905ff7458d20dfec8b1a417fdc563482fe38ac69077d7518d20bfae831a41bfd90634837f320c6906fd6418d20df8c831a417f9c463482feb88c6905fe76d0d20bfce3a1a417f5c743482ff3b486905fc7690d20f7ec921a41ef19243482ff38c86905fd7190d20bf8eca1a417fdc543482fe38a86905fe7610d20f7ec821a417f9cc43482ff38886905fd7110d20bfce7a1241bf18f42482ff38e84905fd71d0920fdec721241fb18e42482fe39a84906fc6350920bfee2a12417f1c542483f7b9a84907ec7350920fdec6a1241fb18d42483f7b8a84907ec7150920bfae999241bfd9332482ff38e64905fd71cc920bfee899241bfd9132482ffb8a64905fc714c920bfae9b0a41bfd93614837eb26c2905fe73d8520dfec7b0a41bf98f614837eb1ec2906fc63d8520fdc85b0a41fb50b614837f21ec2906fd43d8520dfa85b0a41bfccb614837e996c2905fd7498520dfec930a41bf19261482ff39cc2906fc6398520bfce330a41bfd8661482ffba2c2906ff6458520bf8e6b0a41bfd8d614837e31ac2905fe7618520bfae830a41bfd90614837f320c2906fd6418520df8c830a417f9cc614837f318c2906fc6318520fdc8430a41fb508614837fb08c2906fd6118520ff2e030a41bf90c614837e218c2906ff4218520dfa8430a41bfcc861482ff3b682905fe73d0520dfcc7a0a41bf18f41482ff3b482905fc7690520bfae920a41efd9241483de32482905fe7390520dfcc720a41bf18e41483dfa0c82907fa7090520ff2e120a41bfdd941482ff3b282905fc7650520df8eca0a417f1cd414837f31a82906fc6350520f7c82a0a417f9d841483dfb2082905fe7310520dfcc620a41bf18c41482ff38882907bd4110520bfced98a417f1db31483bebae62905ff74cc520bfae998a41bfd93314837eb2662907ee42cc520fda8598a41fdd8731483fa30e62905fe768c520bfae918a41bfd92314837eb2462907dc638c520fdc8518a41fb50a31482ff38c62907df318c520bf8ec98a417fdd1314837fb2262906fd644c520fdc8498a41fb50931482ff3b062906fe760c520dfaec18a417f1d831482ffba062905fd740c520dfec818a41bf59031482ff39862907df630c520fb8c618a41fb9c831483f6b9062907ee420c520fda8418a41fdd8431483fa30862907df310c520fba6218a41fe9c031483fcb8062905fd7488520dfec910a417f9ce214837e31c42905ff7448520dfec890a417f1cd214837e31a42905fe73d0120df8c7a02417f9c740482feb8e80906fc61d0))) else (if j<10 then (if j<8 then 0xb30bf8e2a1661fedc142cc3fc38285985fe7110b30bfae2216617f5d261cc2feb94c3986ff4298730dfc8530e61bf50a61cc37e214c3985ff7458730bfee4b0e61bf50961cc2feb9683986fd62d0730bfae520e61bf58a41cc3dfa0c83987fa7090730ff2e120e61bfdd941cc37e3b283985ff7250730dfac4a0e61ef90541cc2feb9083986fd6210730f7a8220e617f5d321cc2ffba443985fd7488730dfec910e61bf59221cc3f790c43986ff7648730df8ec90e617fdd121cc2feba243986ff6448730dfac890e61fb88521cc2feba043987ed2108730bfce3a06617f5c740cc37f30e81985ff7150330bf8e2a0661bf98540cc37f214c3186fd4298630dfa84b0c61bf58b418c37eb1483186fd6250630dfac420c61bf592218c2feb8e84985fd7490930bfae321261bf1d9424c2ffb8a84985fd7110930dfa85b0a61bfd08614c37f210c2986fd4218530df88430a617f5cb414c37fb1682985fd7490530bfae520a61bfd8a414c37e3b282985ff7250530dfec4a0a617f5c8414c37fb1082985fd74c8530bfae910a61bfd92214c2feb9442986fc7648530bfee890a617f5d1214c37fb2242985fd7408530bfae3a0261bf187404c2ffb8a80986fc6150130dfee8b1061bf1d1620c37fb8ac4186fc7158830dfcc7a10617f9c6420c37f31a84185fc7150830dfc8530861bf50a610c37ea12c2186fe63d0430dfac5a0861bf98e410c37eb1482186fe6350430dfac4a0861bf98c410c37eb1082186fd6488430dfcc710861bf98d210c2ff38e87905fe7190f20bf8e2a1e417f9c443c83f7b9a85907ec7350b20fdee2a1641fb1c542c837f21cc3906fc4398720dfc86b0e41bf50d61c82ff39e83906fe63d0720bfce720e41bf98e41c82fe39a83906fe6350720bfce620e41bf98c41c837eb2663907ed42cc720dfac918e41fb50a31c82ff38c63906fd644c720fda8498e41bf5d831c837eb2063907ed720c720fda8418e417f9cf40c837f31e81905fe71d0320dfcc3a06417f1cd40c837f31a81905fc7150320dfcc2a0641bf59330c83f6a1661905fe71cc320dfcc398641bf58730c837eb2261907ed424c320bf8e298641bf58530c82ff38c87105fc7150e20df8e8b1441bfdcd628837fa1ac5106fd4358a20df886b14417f9cf428837f31e85105fc7350a20dfcc6a14417f1c5428837eb2665105fe71cca20dfac8994417f1c5328837f21cc3106fd4298620dfe6530c41bf90d618837ea1ac3106fd4258620dfe64b0c41bf4c961882ff39e83106fe63d0620dfac5a0c41bf98e41882fe39a83106fe6350620bfce620c41bf98c418837eb1083106fd648c620dfac518c417f9c6318837eb1263106fd760c620dfac818c41fe5c0318837eb2443105fe7388620dfcc710c417f1cd218837f31a43105fe73d9120bfce3b22417f5c76 else (if j<9 then 0x41886feb868310dfc7350621bfee0a0c437fdd131886ffb826310fee43c8621bfae9304437f9ce608877fa1ac110efe4358221dfa86b0443bf10d60886ff398c890eff6219121bfae9b1a43bfd9363486feb86c690dfd7418d21dfec831a43bf19063486feb80c690dfe7690d21bf8ed21a437f5c243486fe3b28690dff7050d21bfce621a437f9cf424877e31e8490dfc7350921df8c6a12437f5d3324877fb266490dff744c921dfec899243bf18e41486ff3988290efc6310521bfae918a43bfd9231486feb846290dfd740c521dfec818a437f5c0314877fb244290efc6388521fdc8710a43bfd8f604877e31ec090efe43d8121dfa87b0243bf8c7604877e18ec090dfe7318121df8c630243bf90e610877e21cc210dfe73d0421dfcc7a08437f1cd410877f31a8210efd64cc421dfac898843fb90d210877fba2c010efc7458021dfee6b0043bf1cd600877fa1ac010efe4358021dfa86b0043bf10d600877fa0ac010efd4158021dfe62b0043bf4c560086ff38e65a05fe718cb40bf8e2996817f9cc32d02ff38865a06ff3298740df86530e81bfcc961d037e992c3a05fd72cc740dfac598e817f5ca31d037eb1463a05fe718c740bfee498e81bf58931d037ebb063a07bd740c740bfae418e81bf58831d02ff39e43a06fe63c8740bfce710e817f1ce21d037f31c43a05fc7348740dfcc690e817f9cc21d037f31843a05fe7108740bfce3994817f9c6329037eb2265205fc714ca40bfce219481bfcca619037e194c3206ff3258640dfa64b0c81bf58b319037eb2463206fd628c640bfce318c81bf589319037ebb063206fd620c640ff2e018c817f9cf219037f31e43205fe7388640dfcc710c817f1cd219037f31a43205fe7308640dfcc610c817f5cb63502feb90c6a05fe7318940bfce3992817f9c632502fe38a64a05fe730c940bfce2192817f9cf61502feb96c2a06ff32d8540dfa65b0a817f9cc61502feb90c2a06ff3218540df86430a817f5cb31502feb9462a06ff628c540bfce318a817fdc9315037f3b062a06fd760c540f7ce818a81ef5d031502feb9062a06ff620c540ff4e018a81fe5c031502ff39e42a05fe7388540bf8e710a81bf18e21502fe39a42a05fe7308540df8c610a817f9c4215037fb9ac4206fc7358840dfee2b1081bf1c562102ff38e64205fe718c840bf8e2990817f9c4321037f994c2206fc3298440dfe64b0881bf4c9611037eb1662206fd628c440bfce318881bf589311037ebb062206fd620c440bfce790881bf98f21102ff39c42206fe6388440bf8e690881bf98d21102ff39842206fe6308440bfae5326617f9c664cc2feb8cc9985ff7259330bfee2b26617f1c564cc2feba4c5985fe7198b30bfae3316617f9c742cc2feb8e85985fe7190b30bfae321661bfdd942cc37e3b285985ff715 else 0x59332bfee0b26657f9c742ccafeb8e85995ff7150b32bf8e2a16657f5d261ccafeb84c3996ff4298732dfa8530e657fdd161ccaffb82c3996fd4258732bfae9306657f9c660ccafeb8cc1995fd71d0932bfee2a1265bf50b614cb7fa10c2996fd4218532dfee8b0065bf1d1600cb7fb8ac0196fc7158032bfae1996837f5c232d06ffb8265a0dfe730cb41bfae019683bfcc960d077e992c1a0dff7258e41bfce7314837f5c332906feb846520efd644ca41bfee0994837f5c032907df9968320dfe7398241bfae530483bfcc9609077e992c120dfd72d8d41bfae1b1a837f5c863506feb80c6a0eff63d8941df8c7b12837f9cc625077e318c4a0dfd7018941bfced992837f1db32506feb8664a0dfd708c941bf8ec992837fdc132506ff39864a0dfd700c941f7e6520a83bfd8f605077e31ec0a0eff62d8141dfe65b0283bf4cb60506ff398c0a0efc6318141bfae430283bf188605077fb9ac420efc7358841bfae1990837f5c232106ffb826420dfe730c841bfae019083bfcca61107df9928220eff3258041dfa64b00837f5ca64cc6feba4c598dfd7098b31bfae121663bfdd942cc77e3b28598f7d6550b31feee2a1663fd1c542cc6ffb828598dfd7210731bfae530663bf50960cc6feb868518dfd7490a31bfae121463bfdd9428c7ee39a8518dff7050a31bfae021463bfd0a618c77f214c318efc4298631bfae5a0c63bf58b418c6feb868318dff7250631dfac4a0c637fdc1418c7eea166318eff4258231dfa84b0463bfd05608c77ea0ac118dfd7490931bfae121263bf1d9424c6ffb828498eff6290531bfae420a63bfd88414c77ea16c098dfd7299031bfae1320637fdc9640c6ffb82c818dfd7498831dfcc9310637f5c2620c6ffba2c418efe6458831dfac8b10637fdc1620c77fba2c418efc7458831bfaeda1063ef593420c6feb868418dfd7690831bfae921063fb58a420c6feb848418dff7650831dfeeca10637f5d9420c77e3b28418fbe6450831f7ac8a1063f7dcd420c7ee39a8418efe6350831fdcc4a1063fb589420c7fbb8a8418ff47150831bfee0a10637f5d8420c6feb808418dfd72d0431dfac5a08637f5c3410c6ffb928218efd6250431bfee0a0863f750b310c7eea126218dfd7498031bfae530063bf98a600c6ffba2c018efe6458031dfac8b00637fdc9600c77eb12c018eff7458031df8e8b0063bfd09600c77ea12c018eff4158031dfa82b0063bf98e41c86ff3988390efe6310721dfac918e43bf59031c877f21ac190efd4358321dfc62b0643bf0c560c86ff39cc910dfd7099221bf8e6b24437fdc164886ffba2c710dff7058e21bfae1a1c437f5c243886ffb828710dfd7010e21dfa86b14437f9cf428877f31e8510dfc7350a21dfcc6a14437f5d3328877eb266510dff744ca21dfac8994437f9cf)) else (if j<12 then (if j<11 then 0x831103ffb8a85987fc7150b30ffe8530e61ff50a61cc3fea12c3987fe62d0730ffac5a0e61ff98a41cc3feb1483987ff7250730ff8e4a0e61ff98941cc3feb1283987fe6210730ffac420e61ff9d221cc3feba443987fe6488730ffac910e61ff58621cc3ffa0c43987fd4188730ffac890e61ffd0421cc3fea0843987ff7150930ff8e2a1261ffdc9414c3fe39282987fe740c720ffae818e41ff8c740c83ff18a81907fe41cc320ffa8398641ff90530c83fea0a61907ff32d0620ffa65a0c41ffcc941883fe99283107fd740c620ffa8710c41ffd9363483fe326c6907fe7418d20ffae831a41ffd9063483fe320c6907fe7118d20ffae231a41ff9c643483feb8c86907ff64d8520ffec7b0a41ff18f61483ff21ec2907fd43d8520ffa8730a41ff50d61483ff3a0c2907fd7418520ffec830a41ff19061483ff398c2907fd7318520ffec630a41ff18c61483ffa18c2907fe4318520ffa8630a41ff10c61483ffb1e82907fc63d0520ffe65a0a41ff4cb41483fe30e82907ff6390520ff8c720a41ffdd941483fe3b282907ff7350520ff8e6a0a41ffd8d41483ff31a82907fd6350520ff8c6a0a41ffcc941483fe99282907fe6150520ff8c2a0a41ffd8c41483fe31882907ff64cc520ff8c398a41ffd9231483fe32462907ff418c520ffa8318a41ffd9131483feb2262907fd424c520ffcc298a41ff18531483ff3a062907fd740c520ffec818a41ff19031483ffa0862907fd410c520ffe8710a41ff50e21483fea1a42907fe31d0120ffc62a0241ff90730483fea0e60907fe414c120ffa8298241ff5d031083ff39487887fd7290f10ffee6a1621ff1cd42c43ff3a665887fd74ccb10ffcc999621ff59332c43ff99683887ff3250710ffa8790621ff50d20c43ff99483087ff3210610ffa8518c21ff50831843ff21c43087fe4308610ffae831a21ff5c863443ff39486887fd7290d10ffc87b1221ff50f62443ff218c4887fd4318910ff8eca1221ffdcd42443fe39a84887ff6350910ff8c6a1221ff1c542443ff3a664887fd74cc910ffec999221ff19332443ffb2264887fc644c910ffe6520a21ffcc841443fea1462887fd420c510ffc8710a21ff90c21443fea1e40887fd4348110ffc6290221ffccb41043ff99282085fe7198a43bfae3314877f5c26290efeb94c321dfd7098643bfee4b0c877fdc16190efeb94c121dfe7198243bfae330487bfdc56210f7e38ac421dfe71d8d42bfae3b1a857f5c36350bbeba8c6a15fe7118d42bfae231a857f5c06350aff39ec2a16ff63d8542df8c7b0a857f5c36150aff398c2a16fc6318542dfec230a857f5c06150b7fb1ec0a16fc63d8142dfec3b0285bf1876050aff398c0a16fc6318142bfce2302857f5c46050b7e308c0a15fe7199332bfae3326657f5c264ccaffb8ac9995fc71 else 0xadd856b02b2a15760aa40556c2a90152d0a8b0540c29d014d50a5d0528c291814750a2d0510c2840140109f704f3c2768139909bd04d5c26681319097b04b3c2570129d093f0499c248812290903047ac238811a908c7045dc2280110d08790432c215808f2084a841f820ce104c081c840781162100307fa03f641f940fbb07d603e741f140f7f07b603d541e840f33014083c801e2a0309078103b9c1db00ed80089031601d8a0eb606d783a9c1d300e7d0184839980224019f0727804481c780e2d0089035601c24011206ff837b001a400d206e8836e801a40daf0089036501ab000d206c08034802240d72026b8034801a40d630089035601a9a0d4d069f0034806120d1f0686033f419dc0cd3065c0327419040c6b014080a0418b00c4d0621030ac18300814060482fe817ce0bd005e282ea817260b7805b282d38166e0b18058482bd815c60314056a02b14156c00d2055182a401502011205330291c1468000005108281813de09d804de8040c134c098f04b802564127c092b048c0241411b600d204790236c050208c0045882258110e0870042e820f8104e0814040280a040ff407eb03e801ed40f2c077f024781db00e9a073e038f81c200dca06c6035381a300cea065a009c0192c0c60061102fd0176c0b8805a902c7015bc0ac0054902990146c0a1004f502730034809ae00d20262012e40944048f0240011b408b4043f02160106406280314020100f9c079803b901cf00ce80674038301b800d340674031f008900c500612019f017b0044805c602d4016080ad80536028c01408099804960230010a807f801ba01ef00ec007140364019f00c6005f402bc014f0069004e0023a01120081803c001ba00d2005f802b001320086003780160004c0000002080098004c000f00003ff388c6a17fd7118d42ffae031a85ff9cc6150bfeb98c2a17fd7018542ffce199683ff5c332d07ff3866520ffd70cca41ffe6530483ffcc960907feb90c6a0ffd7018d41ffce199283ff5c332507ff996c0a0ffd32d8141ffe6430283ff4c860507ff3866420ffd70cc841ff8e2a1663ffdc142cc7ffb828518ffc7050a31ff8e2a1263ffdc1424c7ffb92c818ffc7259031ffee0b2063ff1c1640c7ffba2c418ffc7458831ffee0b1063ff1c1620c7ffb828418ffc7050831ffc8530063ff50a600c7ffba2c018ffc7458031ffee4b0063ff1c9600c7ffa12c018ffe4258031ffa84b0063ff109600c7ff3848710ffd7090e21ffc8730443ff90d60887fe21ac110ffd7418d21ffae031a43ff5c243487ff38e65a07fd71ccb40ffce418e81ff5c831d03ff39c43a07fd7388740ffce418c81ff5c831903ff38e64a07fd71cc940ffe65b0a81ff4cb61503ff990c2a07fd3218540ffce418a81ff5c831503ff39c42a07fd7388540ffce418881ff5c) else (if j<13 then 0x5020281198e8d6346ae4355b1aa60d5041d30352e00780d47c01a4351019500d3f469d434cf1a5a0d27468f434531a100cff467ac33bb19c80cdd466bc33471998036bc41f00281198e8cc2865f632e4196a8cb18655e32a019468c9f85f78326302b00c9506482322a190b8c80063d231d6055b0c71c50ac31b818d68c6780ac03183055b0c5d0348600d218ae8c5386276312018868c3d861b630bc0df00c2a406120281184f0c22c6100306518270c0dc6038030918028bf883f362fcf17de0be945f1c2e7517bf8bdc05eba2f5217a38bcb05e322efe1771815805da02eb9173a8ba9805a82e9304028221c5d082e75172d0b8ec5c382df916f10b70c5b502d8916bb0b56c5a902d2516850b3dc59b82cc1134903e285944197116498b1d058c22c4e161f8b09058122bf215ef8978857a021a315dc8aea8572e2b8415b8833f456c42b4315960ac4409ae2b0202730316055de2adc15648aae855462a9015388a9585486239015180a85453f4288414f189788526a011214e600448535a0d0c14c50a59c52900dec149a8a4d44bc40f15148b0a3ec51c828cd06d780a045164289f01408a21050d22856141f803c050580a341410828d0500c27eb018482050116227d013e080a044f442692135289e2c4ee8275913a309cbc4e3026fd137709b3c4d7026a51349099ec4cd826591327098bc4c2825f512f10974c022425b412d0896284ade255c12a2894d84a460e3c067e886e84a282501008909378498e24a81248891f848de2454121e8353448540d4d120588fb0478a23b611d188e4046fa235e11a18630846502315117f0343045ce22d0115a88a5831840be7113f889b0448a04c4111b0889c05020f8a110e0881443e421e310ea0871434860e3c10dd0868c43182179017b085981ab0011206d78690c42ae2148109a88468420e20f8106e882f8415620981042881c840b6204000890809440141ff30fec07f043f641f9b0fc607de43ed41f4f0f9c07cb43e3c1f070f7c07ba432e21ede0f6980c2405021ec0014087a943d141e730f2c078e43c3c1e070efa077743b941db70ece076043ad41d440eab875103a5a1d120e778736039721c9e0e41871d038ba1c4e0e1d870a0382a1c020df786f8037c01bc90dd906e2c36f81b6d0daf06d2c36781b290d8706bbc35b01ac90d5d06ae805020ab60d5186a2034d21a520d21868b034321a0a0cf38672033621039081c80c24333c198f0c058660032e219620ca980348327000d2014083c54324219120c818606801a404d7006900348116200d20c7600348022418d10c61062cc01a418a40c44861c811e4185f078a83534308818290184840e4203c0fd90c0d0602c2fd817ec0be8851d42f6c17930bbe05d742e8c17330b8605bc42da416b30b4c059d42cac162f0b04057c42bac0e660 else 0x416fa4b78c5b9b2dc016d74b65c5b032d7416b24b5645a932d3816954b4745a1b2cfe16794b39c59b32cce165e4b2cc59532c9c16474b20458eb2c6a162c4b14458872c3816174b094583b2c141605419dc58062bf995f80af9a57ba2bd595e40aefa54b62bb315d4cae800d58008915c84ae1456f32b6e15b1401a456b2156495a7cad18566d2b2b1590cac4855fd2af31571cab605599006915608aac655502a9695468aa0654ec2a66952d8a94654902a3e8356001a4546e00691516ca8902b622a1c9501ca83453b200691501ca7e053c929d914e9ca728537929ad14d0c81905330298e94c28a5e652d4296094ab8a51e52702928948c8a43e1d442904147a4a39c51b728ce14614a2cc1c3b142b1453ca258510d287d1436ca18050a928431419ca0985025280d1401c9fe84fd927e113ebc9f384f7927ad13cec9e50474f278293bb89d9e4eb0274e93a089cbe4e482716938589be64ddc26e4936889afe4d6826a4934b89a2e4d0026769331899464c8826369313898564c1825fc92f5897664b9825bc92d58967e4b24258492bb8959e4ab42540929a894764a24250a927e893be49c824da9262892d6494c249a92468920e48ec246a922d8912e4874242e920f8904e481423fa91f588f7647a023c091db88e9e4738238891be88da646bc235491a388cde46542318918688c0600d222f8117288bb245ca22d7916308ada455a22a5914e08a42450a227d9139089a244c222579124088f24446220b90ff087aa43ba21d190e4086f2435e21a190cb0862242ea216190a90851a42762131909408452421a2101907c083e02b6220ea906f8834e418820b690558826e41242082903c881b640c8205a9025880f6405c2020900b8803640041ff88ff687f7e3fa41fc28fcc07ecc3f471f980fc447e043eef1f6c0fad87d8a3eb61f518fa407cfa1b7c10e28f9a83486011200be8f93c7c803e2d1f0d0f80c7bd821d41eee803487b943db71ed206cf07b220112102d8f5e87ad63d541ea08f4a857a000d20069082ac7a2600d21e7c0f37401a43cbe1e5180348791020ab1e388034878c43c4f1e200f09401a41ef81e030efac77a03bb51dcb0c20076fe01121db20d9f036bc309e1da88ed08764e3b0c1d748034875ac3ac312e98eaa0752232411d3b0e97c74983a311d0d0e80c73d800d203258067c0224028106d78044873a20d58018480b500612064b1cdf064847346315d1cc80e5d472bc394b1c980e44471ec38e31c660aae8633c2c931c588e26870f638641c288e0e87056380c1bf88df586f7e32541bd80de346ee4374f006902ad801a40000008900c246e702ed002b0011680224371902b0031606df436df1b62004481028064b1b588da686d16011200690d9f03df03669107c0d9286c3e35f41aec8d728303422271ad98d6800)))) else (if j<21 then (if j<17 then (if j<15 then 0x88e614723238ad1c2079e746f6a3748a30a8dbb46cc236151adc8d5346a01d42d1a5a8d1a4679a3371196a8c8a4639a317118720309460922fdd17c08bc545d722e6cf3ce8b8045b0a2d1916468b084578a2b79156e8aa44546a29c914c68a484516a283913ee89d844d8a26791316896844a4a24d9124688fc446ca2309115e88af444c2221510dc88574420220b5102487ef43ec21f150f5c878f43b821d450e7c872715b121c510e0286ea4367a1ae10d3286824337a19610c6a861a42f9a17810b7285a642c9a16010ada85524299a140109d284c6424ba121108e2845a421ba107107f283ea41eba0f11075a838e41bfa0da106aa833641958c5d106308301417720b6d059882b9415120a3d04f8064b412ea09281d30823741101e461040a81f210f1a076d038881b140c7205fd02c88149409900bd9022680fc406ea02f8633c809b4046201d500bc2e754023a00c1001a78503fff1ffacffa07fc13fd91fe4cfef87f653fa11fcbcfe387efd3f751fb4cfd787ea93f471f9ccfca87e3d3f111f81cfbc87dc53ed71f64cfaf87d6d3ea51f4acfa287d013e77160ecf9b67cc02a481f2b4b0767c9a3e3b9f180f87a7c223e019ef90f7727b9e07b61ee1cf6e07b553da11ecacf6287ae53d691eabcf5287a753d311e90cf4587a153cfd1e79cf39879b93ccf1e60cf2d879553ca31e49cf23078fd3c731e32cf16078993c3f1e18cf0a078393c0f1e00cefc877c93bd31de1ceed077513b9f1dc8cee1076ed3b6b1daeced4876913b3b1d94cec70761d3aff1d79ceb90759d3ac31d57cea98753d3a931d42ce9e874dd3a5f1d28ce920747d3a291d0ace81073ed39eb1cedce718737139a51ccbce60872e939651caace50872713923176cce44e720c38f69c708e336717c38b29c4f8d67e7117387a1c344e13c707f38301c0c4e0046fe737e81bed4df3c6f7f37aa1bcc4de146ee337661bac4dd346e77372c1b8e4dc2c6df736ee1b704db3c6d8736b81b554da746d0f36741b334d9446c8f363a1b174d8746c2b360a1afe4d7ac6baf35ce1ade4d6ac6b3f358c1abf4d59c6ab735481a9d4d4bc6a3f350a1a804d3dc69cb34da1a664d2fc696b34a81a4d4d23c68ef34641a284d114687734261a094d01467e733e819eb4cf0c676733a419c94cdec66d3334c199f4ccac663b330e197d4cb9465b332ca195c4ca9c6523327e19384c9546493323619134c864641b320018f84c764639b31c418dd4c6bc6347319618c54c5d462cf315018a24c4d4624b311418824c3b461bf30d618644c2f4616330a6184e4c22c60fb307218344c174609f304218194c07c6023300617fc4bfa45fa32fc817de4becc5f4b2f9a17c94be145ee72f6017a64bce45e572f18177e4bb945db32eca175d4ba9c5d2b2e8617394b98c5ca32e46171e4b8a45c2b2e else (if j<16 then 0xf2ecfd7648bb115d7b2eb4d7590bab95d532ea2d74f8ba695d272e8bd7428b9f9005fae7997396b9ac5ccaae60972ceb94c5c96ae4597206b8f45c6c802fd718cb8a75c442e195708cb8235c062dfd56fb4b7c35bd42de556eecb75f5ba02dc956e24b6ff5b762db456d6cb6a35b482d9e56cccb64f5b1e2d8956c2cb6035af62d7456b4cb5975abe2d5856a8cb52b5a8a2d3d569b4b4c35a562d2556904b4635a282d0a5682cb3ff59f02cf15675cb39759c02cdb566a4b33b598c2cc0565ccb2cb595a2ca5564fcb26b592a2c915645cb21b59022c7c563bc02e30171ac71cfecab1ac58c2ac5b9629eb13c588aac3d961aeb0a85844ac1896096b02057f4abf495f66af9857c0abd795e76af20577e9590d5dc4aecb575a2ba755d04ae6357222b8b55c34ae0756f62b7555b7cada756c82b5e55ac4ad47569c260d55a42ad06567b9da9159c8acd1565b2b25d58f0ac55561b2b04d57f8abe155e12ae9d5710ab6d008900c255694ab3755902ac0555b4aacb290f875115550aa8d553b2a97d5480aa2155052a7cd53b0a9b954cd2a61d52d8a94154912a42d51d8a8d1545b2a28d5120a879542d2a0ed5030a7fd53ef29efd4f58a79953bf29d4d4e78a719537929b0d4d50a699533f299ac7e04a6585324a98c94c2655e652fe297954b9ca5b31f810fc08ae80a59852bca95694a86a534528697c9549f4a4df5266292e5493ca48b4f15a91b148a2a43e3f97a908d4808a3e951e728edd4738a38506ac28dc92ccca35b519a28c8545f4a2d3515628a1544b4a2335104287754364a19350ba28565427ca1235086283654184a09f503e28165406ca0134ff827f253f549f8b4fba27d353e549f0b4f7627b053d4c9e934f3e279553c849e2b4f04277d53bbc5c7928c2a76cd3b189d654ea32747d39f09ccd4e592726d39009c594e1d2706c061297c21f6c0cb5538007cad4df6a6f6937869bb04dcea6859370c9b6f4dae0ad89367a9b264d8983a6135f09add4d5d26a8d35209a7d4d352695d34809a2d4d0b2680d33e8056006ac07054526a99dd4cdb2666d32f891994cb29e141329c7d7c4c9ba6481320a98ee3068a636d318898b14bc09e140f95a989a4c39a6131306a981a4bffa5f812fa297c24bd3a5e50a36e97814bb5146152ea61c154b9e25cb52e3497074b5d25bb12da296ba4b53a5a512cf296664b23a58c12c2295fa178ca578c050295c44ad2a56292ace954c4a96a545929f694d44a5aa5279290e945c4a22a5089280693e449e4a4ec92726938049b29579926949333498624be525cc92c74954249f524ac924349162482523d491cf48d82466522ec9157489c24485221c90f3487024315215c909b4840241b520b490434814240151fdc8fd747dc23e851f1c8f7b47ae23d051e4c8f13477a23b551d8c8ec60140a3a7d1d else 0x8140c4050c03021014000c31400060c140818301030500100c00100440a05020c0c104c00041460801030c050a021c08189c00405270a001010084c180020605150001031420180c9c005020601030027181800440c9c5000103270414081868aa9fe4007492a013a0014140c5405680060fa70600129ca8040040a0b040010003414084010304000514040c0815680061402000c2804140c001060105030c1000040c145141803051028040810000c1470002010503142804001440100050c140020829000c200c141008386031500020401180014329c1c54087080304270514002810144070e08060402051c109c143050801030402271c000c081004507081a032aa70405232c2468a8040c147001a03150104051c0008369c1014606012a04051418269ca8101460001030c141c68040c00659490511013a001c40146800045150203010500271c100c1400045020300051612184c100c14000460a0903040100051c001404309000102051440000c10045071a010403146804001041a040003100c100030400030c0c04001041204080e40009c1050003040110280010327110104104c0408144040001180305184c00140841301020410244c0014105130501030004183068103400086130111041024184c041014609130e00050418000c14104f91009040c030002204c0014104050213180c041800142060008081804004000103081018040c30206010310040c202062a1f01001924040c300060828054408140c60001025105031828054400080c610010051020318105c00080c501020e0c200c48a404503021201102018080440803020110400c080440200120ca8200c0814054072901030c280814040050a020501030018000420501030c0818000440a012900101000200020105101c18200c40a070e0213e41400044111605000114080028140c504000a05031410580800140c6f9050a0002141400043c8ad6445321cd90b0c8393615b2089901ec8005b51b1fa58f9cc7b763d031e358eecc75f63a631cd58e44c70b637a31b758d94c6af634e31a058cccc64f631a318858c14c5f362ec317058b4cc58362b0315158a44c50b627a313758984c4af624a311e588ccc44b621c310958824c3fb61f230f35876cc39b61c430da58694c23a6199b0c5185f2c2e66169b0b01855ac29a6141b09a1849ac23a6113b084183eac1de60e5b06e1834ac18a60bdb05a1829ac13a6093b04518202c0ea6069b02f18152c096603fb01a180b2c04a601db0091802ac0025ff5aff517f82bfae5fcbafdf17ecabf4e5f97afc417e02beee5f67afaf17d3abe865b892f9bd7cb0be495f132f81d7bd8bdc95ed52f63d7af0bd615ea52f4cd7a38bd015e732f34d7970bc9d5e432f1bd78b0bc3d5e132f05d77f0bbe55de52eead7728bb7d5da)) else (if j<19 then (if j<18 then 0xa2a270300491c38a818000850900030cac140830514130006142804c418000860118313a0003491c0414c4ac0850502010c00a89c0c1453105020e10143808349080305312a0e0221240c14c438a80871301002b0414601048084180e040c10004830408030c180c0031203040c292404340c006000c0d04031430380830c12020c0431240c0050a05010d031b1800104830012040c1c000830d03125000041834494000105000d02051010300400ac086000c0d18030218301048318020e0c102004600c9c087040001272b0218602010c49c0860a0401273a490d032010603034085180e01060f00271c040c009c08501272b02101014080434184c0c209051a010702081820043400180c9c7040501ab0327021c1406ac180c9c6a714c9012bf90d0020101404aa9cac0870a2b273a0149000d032410085018629cac340c90a0c002b0214169ca800ac106000c060d2b02182410003000c0d2b021414306834600c087000c080d2b021830340c084000c120d03021860683038085890c0a0210602010309c0860c0d0002101430040c00086050c03000214203014ac085010400270214583010a80008604000c0d021428600007e45cac1480a0503011700021c3014ac0840a02010c0306001c2850681c0800602143103000418281430040c00087f904020a010005032028600724ac33e40080a0131002b0218ac60e8752400300c80402141800062b0c03240400c4ac085020100312b041810080c143400047070803020114289ce80400340c1480402050d00011848040c003854309c80315003127021810140848543828309c918020831270418040c10009c086010305002714105808040c4c3003e7269f4034d0b1804161a000c14072aa702300c28c69ca808616f904020ca700130524246008c69ca8107181a0d050216243404440850c0d89000214404c0400ac106130004031010003034ac086180a040c12021860281031801040c27021838004830600120c180c203000e030c1404380c4120608380d240040a01490003142804140040105000c280418004000208280524004110b014900031839240030311000e1058003830005120c18000432a03501200491800303408185110d040102140818002040300010c0818aa9c040062a050100102804001840a010403020018505c0c00105000e083820181008046cb030401102c0004300121b0c0400202000868000830801030c0502121c0818004840008030c18000c30206010027031800084810040c60206122a50001829240054040c6022a041200142804140c40503080c1420a01050302145830140c40800050c1408383080305121020181408485120508200c04149c086081211010214200c48a9401460a01030510181048a8145490005010314472c180010041470c05020c else 0x34b040001101008000c402040100105010003093100040314412c100440501090031cb041c14072c08184861806020e1014040818405010208061218140448a9401860504122a061414a89c000c5020801061700121c60085c1848003d4080005020312160f50204804a85c1001407000605021028240400c540187050104003106189c3c18000c501030a000214143804100818602032700101404a89c180c60905a72a0406180018081440a06000102149c3c000c42700080818abe69c00650010a170004182807e408180060900060c24140400c418107000d8b0802142c00400820500028b0d089018224008004080c8b0002142c20400008508028b0c0090192c083832900070d084b021c1404a540205000212081014040820409050102081408200c31000080210082022a0501020608501c1404a89ca40c600024b0d5008291c2804080048b02050c28141ca89c000c70908000510082035400050206311200081814483820400020c5008145848203003112081048142030b02000810c4a8081800212d4084b500800491430092c0034214070a10012900142008a40044b02050ca42030012c0860a0901020014202c000840a0106315000291c08212d403000a4705060104003129cb502428081830d12020610140448184ab030412101406ac0c0810487141803c70f041828201854040860d1205021008105c0048514000301041408100c0048502062b0100121b29246000040c207030204001214240410484cb50130507061801042448100c30300080c380c20501024703141c34380c40e00080c18002030187000c00202071a000103140818011c0c5060a0003104524040c44700020c280008303002901132c1018003804614020806100020183050108034704181420040c08111c7050104081004102018409050408101c140804408031187021408601004002060203040100471808601000ac0464918032b01146010500c180460a18080001142c10043040301000e14441038304020105101c080430203010400471824200c100450401081004143cb09060104140c102032b04010c100c24700082804000840e014a002903180005291ca40c6020e4a00031414052b1c080c61000014a4702031c28403000080c6040fc70203141020a40040a015a2900141004080040dc70205100819280c2000629024a5a0100180928201800510000103103c040c004000f0401031408192b1c000c6290002070a150103200805280c00502061a4a5001001d246b2800040c61029021a00011810a40030a5a0129001528a40030d01020510000c080440d010502101004000840a070002102808003034a010029140d40a400045cb1305060400290150240800383000e020c08201830100060e10380818314131206103804a81800086013) else (if j<20 then 0x81a038a01040520180408204010304081010085c152c3860c0705080214104838a8142060402010508141408442040403082a4b051810a8040c14504082a1405143418082014504120e2a0601181c0c100040501cb060a0218501408184040205cb060e18100c189c145030a050610104838a814186040105020806271c100caa9c141860a070503101004a814185918b13040002181008052c385aa004b290c01081c100c20a404503294b0110a4500c180450208010c101c4838a82004704a90c024b0118440c30a4200460a0da908011408002031a0403052a014b29201014680ca40461aaa00054b080129201c6810000c50a0501030d5a001c10143408d00004700014a47050318143408d000046591a000110141c68000450503010c18082039118020e1010040c14205c38714040c0e0103081517472814080c54382030285d1ca04010e0005081858382031a07030008141c14083840402000e10d0100414011c6b4470508021400142030508081c68040044900010c04081830dc70206104f1c100c4911813c7040218103420ac001860d082b000614103aac0c15443ca480a0551040eab0f0229245808040c12af1fe40032a43cc0a29c7010b170f02205be4080c331c003c1494a042b0800291844581008505c54001404a0400020516081830371c10085071a0004031410040c003850414000e103844041840349000c28e80524005030e000ca924003113a4901001404100c391050403100814043111318040102182c08043040305081034200018045ab0601051010a80400145030d4900011404a8001440206050c0838143020108200804307141a0400031800100c30103000a0414049c003020a27001010083418002060801060010100418009c50d0103c9a7001829241ca8e8040072ac901001008182000611021008382890803112702180004142808508271101021428300818040060c493a0100141054380c0430009c89100040310200c1004404030e2b011438500c180450106080c0c18043040306011018042010608a810180401246034900011028101804001460a0400010605180c140004404030e0001140018040c4010389001024000430e00010dac1406441018609050100916b041c244c14064410187050601009104896b21ac1810380456b1305061801041c45ac1824100466b0506041301891c11ae240446b040513010618441018044040005061301896b2044601005ac146040501061044244c00140466b040600110e192c000c0804102070804010c141c3804100820704020803100c10200441404080c1c684c20100c6091a130804031800692c0410513080403122c140831a13080003146800043310008031010002004401140408101000043020600312a08031c4c10012c0454b0031082a03180410 else 0xe454040c001060017080f0305021c541804140c0061108063a0a1347000203041530180c143c1050b022717030a010406000d2c382820001454a05000c0008380c4c146000e0f0315021800380c4c14505031502112fe410445ca80838000ca17050804000f061c29680810385418700020e13051400083818144c6082703051048000c109c14608180301051420180414089c0c71705080400a7061c2808380410169c18801872a03051400200c3c38081470c060f0100140c1430004c9130d082a01001c3034149c0528007150d4901020018369c08301400605020f060803001c0c185c004002708030e02051c10000814305020f014b0406110003240c58183c00511cb000d0349a70205241000081434503170005105800183404146150f064b0103051f2c3818a804146900f060027014a04203c20100c00527034a0400140c00104840800270304140c001030e0f061803041b2c00180c083854108900f03020013051c38180c1041205000e4048140041302a90300140818100c0051205020c000c3830105000305021000143031200050c112f1c3c18600c107a70f040003142b2e40011c3ce8040e245410c16050d270f01030e004a042c371c0c10000866717060313000c04182442259c4c001066713060400159c4c10004120113670416240800304c106120e011367041be4004c1410502050e18670018019de8043018140c4c91304000c0506010367241409ea244c100071367060502144d9c1830105000e0c0410003814084130267170001050c04240430003136701050c14000414304050c03170100185407e45c00500179a0c0514343c0644000c0870d08010300021828203404085150f03000d01021ca4080004429020008010d031c14080c0442902900d001420a800084014a0200101034380414a80c7010051a94a03184c54145c08a80c70a0012510d031820a8a4004014aa9001054000408185001206011014080c00045130401000c031820180c00080460d020508012a001c3454a40804140070d020547012a031ea40928040050d0f29020103051c0800043290201001028380400305472a00021128040030502030010540414084000302051068121c004001401030608180c182031308020610180c042040a0806010214200c00041050802050c50180020400060308103420100c408140201121c0c00041058704030c4f1c10000850601020010680c1c100050a1a07040014100400600c3860a04000103051b2de405249c340c70501cb030a04182b2c0c00041060a1a0700051428100c3130e04031008381830a08031501041828101404082038704050102060e18102018080438604080602050e182814201804483870803048705141c685010200c608060a02101c00043081a03118704181c684f1c100c607))) else (if j<25 then (if j<23 then (if j<22 then 0x22810300020340c651150003904a041c080410000c5150d0e080504031c4c200e400401441080e143a0d040018545c0c003c106150d02c70e04001c343850041410007080f17040014009c5c60485001712180f04180030480c1050a170300050c1204200800104840115000410485c0c0004106000f0108180318ac005c600c106000c1203181408049c100050c17030005273104229c001031501000631031a2c50c4380c505060103102054001840e00060c20a8140040e4a000510a8140c30e4a05031004ab240040e4a4900100c38004842a000e0d40385c00a924649060f00104c04081000505020100104c04100042a080100030c021c20000c0804508012a0200144c200c340450d140200011413e434004020113001018100034405080100032a041c3c0c041000501000c03104c00203c04300c715081706031b02011324040fe4340050b900217060f041c4c003c300c504120f0c031410004c300c5020e2a000117031c00103c044020e000804010f062020100c044a90802010314200010180454b08032a0017041c14085c04005010c0500100814040040591020010080400301001812102010606c404181b0f2c385c3c000810718030004103c046010005cb0c0f039001002a04243d6804100050c00081408480040c0108000d03183004140800480c70502900d00141928000840e2a0305104928140c4470a031502145c04284814340c7082a0005104928001440e170f010506021c00485c041418087110201040e00031c0020180c04140870c060300132434a8040050c020512504a001c3448300814006020306170014000c0830481460203060f001410000c580834147cb062a0105144c180c00144928048040512170c02031c480c00084040103000c12021c10480c00300860605021200144c0048181404300c80c0605120102031c4818140c08006121701030400050c0224003020212050c10000c1430400020103050c181408040c0051501000210000c0408413050d0208f92a0020540034042008147050206130803001c0c169c00402a70f042706030020140c183c005150df90a2705001c00369c9c0c081470e2702001014080fe44c00613050d02080615032014184c0c00505080613030018140fe44c005010c032a05080602200408109c005060401001010009c200c141804089130502060d08030020129ca8080050da7670f0305001c359c200814006020400670514100008341450502670010319fe44c081018003490c0d0102041700672010140be4340060af90308000d18281408200d9c00715000e0f06010305203820140040006030a0e13051c543c1814289c0010813da080106022a0020289fe4183400615080f010300021c50042a2c380c4c148270a050f041454203c0c00086150f010300021b else 0x30c18629c3c18559cafe40c0800b15670c0002143c0c281003e4084c309080c00040267180004305408504050800670c021eac003c2be49c10140854a0e04000510180c300040d02087a03c9150020080f259c0051505670c0002180014303854086000c0502103c000804600c600a70f18170218200434000850415000f3a030c270113022eac10305c3c00044c089020e1701030d000c0424569c00301450f02000310ac629c3c199c0c340008a160c0f03040e002a0224100420359c0860aab000f0127150220554030001050d0e0c0f06010003229c3cafe4100418085c9490d080100040c1e9c0400345c103075089c908f90102002028559c3c00300c9c4c0434b18000d0e170f0c04202a26af4030345fe4009c3c100408e02050e030004194024129c0c00343008915a700020c051924369c040030147180e17060113050c0424284c341008200c185c04a890249000114342004180244087500008490d011702212400205c183804088f904000d0e170c03051828380c04284c20ac143490804f90218151a24009c52e82860116aac082054d020306000c1410003408383c040c3090d0e020f0106001c00343c100c306040803000c1450e807e434006f9040003020c0f1eae40541810300be400043cb1506010c0014103c00184020f000310343c04180050d0e0f030514384c0030140c6020f010600151c200428083810140c34a0304f915020f1844009ee82810083c140c54b0f3a01030c14340c38afe460307040d08f902180c1c302be4ac4c0400348271408f94a180c1c54143c6010083007e6ad28b04020f010600185404143040c010300050d18e807e434005270100130514e80814340c50f01060010ac08040fe4183c008030d01f9000f1808380d2400503f90d00100414080034513010004050d18004838189c3060f0108000c0e031cac08381030200e9c5c90a040c02a717184838109c3050c050304000e18129c21240c003070a160e0f0301040002270c2c140430004030c050027143c38000c42b020654a700180819529c005040e000cac0c380a9c0060002010403f9130c2058083c04004fe4c4349180f4b16130cf9010d243ce80cac100be44c3094b040d020c03192c08303c180004340c92bf904020806130d01c917030f3428ac4c58200c100430083cb3a01270d001428100820044c307f9040f2702130c1c2810083c1924044c3090af9040f0201130c2034140c3810012472b500402a74900030c24100007e4084c3070416a7170102130c20e80004143450100050c102810003c080c044c309f91318040f01502a0c240034383c040c08148a70f01050d17021f2c00e80c3c0408148ab000c0f060501894a022b1c3c180c000862b0da70f01000602222458151c3c040c4800a808bab00270f065a010a150) else (if j<24 then 0x20813011703490f2c3cc5244c42b0d02040e03004920c43c0020100c6510e15000302041c0410000c4130803010002041c08e84c180050517000f04144c08380400186080f0600105c0400483c1060512031810080c5c00104861206030001041810040054085051718030414140c1030217030004310e1c3800103150104030c0018041048300050e080d030002182820044c380861804020e001430080400380c6041402890d00183c201800404064a00021454143010340c6170400120f0218343804100c300071715000106021b2c005c0c103008388051217000106021c00205c0c1030487050203010014041000084080603000102180b243420000c605020f01000318544830000850001030c050218000c301408504d00d001008480f2528006150d0e01021849002010480430000c60a4704030d00182808041048540c70a01d00d00140b24304941280074a040d0e1401020c490028081950004850a040e17030002120c24100048304020e000c3c003140345040203060f0018003ca940305120f060002172c003c040c0814712170f0004021810aa24004014a0002102854143038afe4083460a2b0d0ef90402010c1824543438ac086014008000c272b1302180804c40010515000102080c051eac541450e8309c0c4c08a150100020c05180038503404140c30109170f00180302182be430ac4c100c200034a050208010c001834385420081400713050c01080d031c60005c04ac0c100a9c901a713021000205c0c4c109c08c434aa708170f0218031c00205c603c08615000e0c0d18021c1054303ce80c009c4c08a0a0017032a05010c0424540a9c0430001070f0108180314ac005c18300e9c600891808170300042731022429e4543c0c9c4c3480ca72717062a0003202854009c5c0cafe41018083cc1500270c6b13021c5400200c303c08750150dc9000a27f904026b2f432400345c0c07e4109c30ba72a27020500183038009c605040227010c00180804149c005130c080006030d1c4c5414309c205ce8340ca130c02081727030d20ac4c0032e818100c349021406052a0408030c240a9ca814005ab0c000603271808049c00145060002010403270c20300813e40034607040c00f902180d1c4c309c040020340c804150208010c001c08569c34001460c0200081306185414196832ad2808804010200061454082030185020803000e041aac08380c001061505143a0c128b0313022a245414200e40303c08915c700020c051a2c1038503404000c0830a12670d03122c000830340c60e080d670216ae401000300c34088000c030e2d9c340c3050c170003020e180014205c30183c0880acb041703000c020e249c0030384050c01030827060220ac00145c329c180882700010c05162410205c0c009cc408904020f00 else 0x5122931081624c408204040c012a00050631d024022c08044008b90690114380c3c20140860502080ca4080540340060a2902500c08183408381848c42070b29020008152c00343820a94070a162902014b0c500d2438a8a4004084aa90010200cc414072ca8088a9030801004a021e24a800084084a0200101014c4a4200418ab40913020312014a00a9200004081048502040f121000041060485020418121000081060485000103041214040c003448501000d12101048081804006041206da010215002048000c041050f1200041010145c340c515051217060d031c4818100c0854007120604000203011c485c340c40400170d03144854100040204151210200c1054485150601f90c00182006285c105018a001204030c1c54064410005040f001210200c08104850b02068ac703050020385c140034086ba0c180412014a05ab24180834004abba014a040812030c24301854044040c0001104830000c4040615031010344818540c60c010306000d021d1c343ae806ac30542010080cc0c063a010f15244818100400340880a1802baab4a040308120c2c3018040041203000410104804340c50412060002010f03200804101434186050204124a011706200004103040d00021048340008402060f03001428e8100048340c70d00060cac203c180053a00010d112c48000c043c1070004080454100c40103000412143c041000412010400103c1000301000e031000061c300c501870503100838002044708020e0501031c380800204a9020008105c0400380c50e05170247031aa40b1c00403010587001418042030005010e17041008180400100e1c30891000e0c5c0400140820618050402010818083818040c504120803000c011d1c2014040c50c01060300c7021d1c54201008180470e03180402080c01200c003834ba90203011400201018045470e01000214081b1c0c0050a0412010002c70320380c0430008040310040e414420106c700040c5c100030c17c78a0003021f1c0e280008501c78a000214a45c0f1e280030088060004081014a4040c417010400120d031e240804004150191000314540400300c5c78a05031008184810542062903024ac70018103048183c000c702010f03001408481810540c60e02c74a030018283008181048600482902c74a500c001c203c1800085120603000401181048005408501000e0c543008044c00c4188040c03020e31061c5404c72400505030e061014380c1840e0003061010204c00041860f0800061008ac4c144040318020eab4a05203ce80418005ab04051201004a0620291c08144c1860a0403020e15061cc4280004af244c704120618050e01494aab28180c04003c146040803170e1410300c0038503170002130e18ad50003842b02060e0014203cc5244c52b0416)) else (if j<27 then (if j<26 then 0x420081860f5aab0102051854205c140418a808803010f050214145c08384080f02051020180408406010205101058085c14505170400101008340414504910005100004143180502000114000804143420740c4c9130302040001184413e414084c0070d010005021420180a9c005a7270f060017e408183c0050ac927f90200184e9c9c10005080d0006104c200c100050601270012241928000850a473a8b010615020d2624589c042820143c089050106020e145c3c14201808605080127060218029c5c0414180870f01000ca804003020e274a01001820001854427120400103d2e9c180051350a704001458180014085f900170c10099c004041302001008040c119c006020e0c0467001809e8104c005122a000210289c0800413040800060118081400044130400082a05171ec011280414513040047012a061ec0112804185112b54000e14c03c005c6018107080103133000041c28c0204c0410689150f060001130420c060381000046300400080113061c44c0101804514300489130018444c5400c0100460149130f30040100061c44101400045113004000e14205ca838040c1008c72ca0105310408145c040e241008c4208310005010302081c2004a8172cc41071204008b0c011940022c041050e0302048b15051f4010142040603012a02001814180cc4082060e04030c081434081c1814040c4c2090e00020810100820004000d0ef94b08131c0034180c20044c7490405032aa73100cb0228092c4c2004100c00349032a2900100c2128100050f3105010203081320c44c540c072c08708030104000d191ea40c0be4a80070a08f90d0014143820c4072ca81080d080103004a041c4c34200c040008708012a17021414c4481840517010012061804085c48405a72ad0310618200018040850090010610172c381854086cb060512100540340040206540800140818015030486160d020e06011b0f222c0818480050d0e31500f14003c08301940347040d31500f1438a800184124a060010200c5c14043c087120100064a0218591c28003c086124a020010142004c740a818702120100504a061c3c18003cb0e032a00010402172414109c48c41860e0801000402271720145c04004c18605a72a0431061808200c183c006020e00010406150520000410199c146080f020600143820000810183004850040106100418a8080050031150608021818329c00403022700100fe43c00413160d0e0417f9000f24040fe4004c50a000d06030ff9311325272c14345c1800043c08a04f9060d001410080c003c50a13040df950310f204c205c0c140410083c904001703020f181407e43400504f902060f001814c4004c185014a06001028a404342008615000c088b0d021ca454043000086290801000d8b0c02202038ab2cc4086 else 0x11d406048041014a8001890301150e68001808040c4c108000806030401180c38083c1450612041503169c9c0ca80814187a727062a0400031c1408019c1850602030d0514100c2838541861304050a2700061c4c383c0410140c702031506104c08380c541862713da01a7cb04150203289c0410480c201470103270806149c541008040c207040e030215061848129ca8141869a03010f1010199c0040603041300144c340a9d9c18007510512060013041d4414042018019c10802060a121503183408289c0c180070d120f010203051c4838180040a080102105414362c040860a040cda2a0502010e18281048a46004512030c0402011808202860100c08382030049500e14060104052a0029182c100c38083c0460315010c48062c004c10600080401100ca4000442900010c100c004c1450417010300050d1c151c0434005010503000d14000414d034503f9040213001808383018002060a040c1203170e1c4c14100c5c00387040317470c14d11c30313020e0c03040017c72418003020413040100170e18003a442040c02050810600c38082054617040800100438200c0814547910c0405c7001820045c00412911503080418600018481054207061204158700182c08d0183800604030e000514385c1000d11c6340402c70015240804004020687040017e44c5814480804303c9f9040f0012ac4c3c00180be6443490d0e0f040300f99113244c105800a4040c5c34970180406000a016ba92460583c181000a4044c30a29130d12f903a9910f241434602028a4000805aca2b0d0f110029020a060128601034203fe40aa6444ca0d066b910f29021c0ea64628a5ac08713f92b00080d184c040c2144346040203061300184c485ca43c50a0b1304160212010329170d304c0944a43c5050e041700032913204c580c0007e45c3480406010b03f9170d204c0cc05807e45c3481304060bf903170d20284c000fe4045c3480a0b1306030ff9510d24280848040c3c307f913024703170d1c0c051c340050a1304020629010c0f24284c081be435443c8000201f903170d1c580b1c5c04d03478bc70d02f9170004031328ac4c214400a4629041300105834085c145014a1803291102ab05240c105c004000302050c14340444a400083c14803041300100c0004143451600050f080302010c132aac14180c002806c1a49130d0e0603f930910f26a4c02813e4600072b130f300a04060001244c08203fe412c244349ab30130d00290a040201284cc2443c00106130330000414c04c1804100063002131706010f0004244cc018041060007c7068a3004f9001c3c18580c30006040e000611e81000304167a040c001410085c14401001705103404100814504020605011400181404405082a170300041c00180c100451308040010143c0) else (if j<28 then 0x3c04484c602060103000f130c20180c2060c030c340d9c3c40d470e060f03183d9c34301030f0210003c0414080c6002701050f030d1c3818091c3c0c60e0f06010203186008041444a130e080c0219243406ac1030087060d180300140830041440e08a703180c1808385c2060306180c0e001715081c14300c04545540318001150080032b54020e0600180430341444903180f00010d1d2400180c3c04347490817180f06020d2124203c10000834749000118050c171520340c14045451801050d001400141808040c60203010067140c1030380048608041700101030480418003c7120d870f06141048301804000c7040f0206a703192c0c3c004020d0803101418200c4131201080f031808044c005c0c603020e0f1000383c3040206170004142060000440402010017140804005c451020401001430040030f01000310304804541450e0817150c12192d240014083c040c3054a0605010c544818040c146f9a70f1327001be4340a9c9c1461302060d08031814340c20185f90d06050213001c180408119c0060d0506130014040c119c005000217050314543c200c4041501470f05031c143c559c4f9000227080f150305243018140c40803020f0e152c1000181438087080f06000305180820180014508000305a714081800169c50c060001109d2454301404605080c011514000a1c1430040c5484b00060501152c9c004c18046020304060100181810040c005040c0e151200511ca45408145c5020f0103104c0c04182050006080c00044c0c205130315081034184c0c20513031708100c005c2040d06000308162f1e2830000860b040212060103170d240c049c0034505170104120d031c549c340c404270f0103f9a7940c240a9ca8149e500071305a7271704031c2c4c100020182be40c3c30b141701050203671c4c18289c5014080c5491304000c0314284c10545c0403e65034a0af9011314170605270f021d0334569c0c5c0051300080f0104031c000410099c0c60002041303144c569d9c1008000c80417136705010203205c280048340c68b150f000a2703022054483c9c140c68b12010200141004083c3850405020f0e14101404083c3860405060102150e1c101804140830387050104020e1438040818401020c061000140418540860eab0601021410180854385080604020e14203018083850a0017020e1410180830385040806020c0e183008383080601020e142018e81408386020c060c061c0008406910208112400061c5c0860817030f1806041c140c0228c06010718000601c78a0504205c601b1e281410708da2a0201050e1820104860201450405020118081860100c38085420750a72a04180518385c08162c4c1070017010504081be4a860000830380c8041206011010480c180450308040c0200 else 0xf915050127170f1c54140a9c5e509c3c813a7042703145414205c043c64b0294060f01171c4c6008543850315020e104c383c3040100030f14483c180c000460da70f2706144e9c3c9c0c5130e0f0210100c3c3808513120f060314499c180c404020f060314119c180c418120c130e14100ca80838506031701051434100c004120e04c7030c1838480c3048b06050c0f341a2c08d0100c0060eab0d060f162aacac34183c61300030f10ac0c4c003c50806290d0f15aea43e28a434612a913020d162aa4a44c083468b2902121304030d20a44c084818000c34804020f13006918a410084c0c0004348301813009114c0103c4c0050eb013040d162ac0c034104c6300d130010acc00c4c3da4629040313010d18c0104c004130400081703180818200c413060501100c08140440403020501169c9c183c005130da72702144c18200c005040001150e0218c4300838413020601cb690d1c0018072d244c34713050d0201174010083c1814307490006020f0c180054383c4170c0e0f10045c001840106001710143c0018405170200061410083818343c6000206010d0f182004140840f0d050210ab4009a43452a490602000d1854045c000c500170f03103454480040515041210ac085c0c48106150d120c18541048404000c0d120f18183c104840d0e0f061010083c1840e0f120d101810483c3450c0e180d12140819281048503170501103420140440406120f0d14600048343c51201040c00145c30d05170c4818603c0051800170c103c0c184c7010300171410031c5c0c50ec70306100b1c180c41303000fc9152d40004c3f246040203c900140848185c0050412060f0100031c08121c483f240c70100060c0408101840415020e08d0051c13419c1440402470e0fd0061c180410080c5040502010314203c0838345020e0d0dafe460200c9c3c34800a72706030d0f1dac129c0c60086c90400080f0d270223e4541404309c4c7050ca715270d184c1454200c5000c170803145c0c1000305150102121314099c1410305150103000c13199c18040c003060100026710ac0004080d9c60403180c170018180c00305c5040003021817245c103000515050e0c011318483834043050212130f405430049c084c704180c0010009c0c305c4c62b000601030c671c301060080051815080e0d141054149c0460347180005150e02081c386000099c146040c1705103020)))))
def g63H8 (j : Nat) : Nat := (if j<3 then (if j<1 then 0xb1d000000000000000002485000000000000000084650000000000000000b16320fc056b0000d547000000007516000000000000c5f00000000000000000357d0000f3e6e09de018d36c03b6a02e658f531e00000000347693ab03c424010000000085100000000082ef414800000000000000007527000000000000000045b78396e0ed0000000000006016a2d30000000000000000a2b20000237a000000000000f55c0000d1e9115e000091e6710f5561c25f847bf14d421c0000000000000000000070bd02810000000000000000516cf2f1000023350000e0b00000d4a200000000c36a23ad032b00000000d5c50000000092f60000000000000000000000000000000000009246000011fa55ef24300000d490f32a0000000090b39580c2a4e0b1634c9113b3ef000000000000b54f00003276b534000034d065a500000000000000000000e1b700000000a2ade1d3947d000000000000000032110000000000000000000080ab150905e4000073fc000095bdf10804b2c0deb30351a1049d81d44598805e50c70000751380780000000000000000000004ae000071c40000000033e1653ff02092220000000000000000c31645dbf33600000000000054e20000146c0000000061d73279c32955aad4c415f9e19c96075450000051c565c6e1f40000c0adc18883b3257e951254e80000e355851f0000c461a133e2bf71a400000000000012a5958515f324890000e2255195f0fd00000000000041b461bd00000000c3680000259c81dd00002421e2f3d2dad5a40000000023f5557900000000c3ce000094e40000000092600000a34300000000000000009556000000000000000072ec000000000000000000000000000000000000958123e93098f5990000955941fe0000000034d3e45835dd0000e31c0000e4fd00000000c45b351926084377f47ec220516bf5580000000025b60185045c0000326b000040810000000094b70000f3cd4385757324420000d241f51e0000c23924fb720c018e12000000c399d431d55094000000000000000000a37d000072c7655db537f4f5117fc45ff19ed0b700001c008a0cd0071410c11001400000001010c10030013452430000d00c90043c60436801d60061c00801c129328300a00300000000008b0c01000c50080034020c004110000004010100928108b00000c20c0044411810010c42d208e00d1400041412025073010424051d41c52c12410dd0060001c10000034c10c405100300534000708000b00018004600c1840020c10c03010400822950320001850411002c000a3c000200148908000004110518104000108100300530000144300200104c2000970010c00410000c00426838042842442810073c308a4c1009100002449c400020ae081043080 else (if j<2 then 0x3470000130f860b00000000c20190c40000a2ca00003500e1240000000052660000d079028d00000000000000000000000000000000b43a00000000000000000000000081b5000045eb702cf22852630000006fe071025c90c8d35933d300000000443400000000a224410e4522f5419535000000000000f0cf0000514982ea0000b4190000b4b100000000000005a00000000063150000f206c47300000000000000000000b338000000000000000072940000639f0000000000000000950100000000000000001361e50390f5207a0000c4fab4389331357a00000000f318652181f0306333730000000093a0f55aa58be2610000e2d80000f44c438af34555e70000000091ac00005012000095fe0000e0860000000000000000000003a300000000504b2601000000000000000040460000000025663370000000000000f112000021220000000000000000000094810000000000000000a49270cb00000000f3d5245900000000b2fb00000000136311ff0000000000000000609c246000b41120445d0469a26200000000c2aa00000000100d0000e2185037000034ffb2840000000022d723c7c5ea416400000000e29c0000a0d5235700000000b4350000d37563250000742b1131a0d4b3a500003387616700000000025e336f0000b00642b133d1e539000072a20000000080f80000000000000000a0f7c53e00000000000000000000000000000000c59100000000c26ff07be11500000000619d000090d2e017a2c2515f0000518424f20000b4450000d49c44630000000003d70000000000000000000000000000e27a93af0000e4a70000d5cd0000e4dce348000024a40000456e8232f100401d0000812f000091df63eb7137c0f6a2cca038000021ce15bb0000d4880000000000000000e0ba000000000000a0df74a500000000000045af20550000000000006562d091d139000012c500000000722d00000000c5c993f8c43ed4ec0000a03ac2780000000075b3b1770000000044e9f009824a0000000000002480000000000000c39cb3f1000000000000322722ab00000000000000000000a0ca00000000532f335a53e40000000055780000000000001451f21e2095d38d0000141c0000000000000000111a0000000033dc00000000000060f2d1c351f6f425b428b5fb243b0000c154a4af00000000000085460000923314040000127d0000051b00000000b35352090000000000002548d4fc5321000075e6c2fcd531a3ec0000a5b1a00500000000d0c10000000000000000000000000000d0d90000f467000000000000000000000000000000000000000000000000000085e8f4deb4b8000000000000f360000000005140c30703d6f5c0719784be008b0000d1600000000000005244000003b20000c16215550000b43c00000 else 0xd0140000c01f0000c17a000030020000230d43db0000000015a3000000008076f1eef32cb0e0749bf23022d972160000f4cfd043000051dc101b0000a0d1046f0000b06d802604c3f457e5d00000000012e00000f4c7000024f9a2f70000a5650000000091ae121d214e3456102dd23a00000000000000000000000041e5f083029bd58a0000854a00000000000095f6000072936161300f0000c13d70343544254d717c43490000717100000000c2a8330a0000000000000000000035ae8181a1a0533a0000a4f10000349f0000000025b5342ff21730c3e191b583600a019fc1f1000000000000336e0000000000000000f3fa128fa5a90000000085938236c38300000000514f0000438100000000000000000000000031f90000000000000000c1eb0000000000000000444bb5710000d26ed5020242a483750df231000000000000e4c5922a00000000e4bb00000000e3de45d4c15a0000d2ee560c109f0000442e339500000000d12a00000000d319000000000000000000000000837b0000a40f00000000000000000000000000000000000000002144f4ed62d2c05cd07c0000510323a80000000022120000a028b1aa72ce32cd65e10000000000000000000000000000333c0000313c00009494f34f000000000000a3fef3e70000000000000000833f0000000000000000000065760000b3a200000000000000000000000085070000b02f000040dd6070000000003498a1e200000000000000000000a37f000050ee0000000071702320305f00000000000000001496e477a16da2c600000000a0b533d8e540744d0000426a00000000c3bf815000008183a549000000000000000074ce0000000000000000000000000000449a0000b01c000000008337b56991ba516e315d6085851c3344255e0000e5fd0000000021b10000000000005380000000000000a27ec08eb0ae0000000000000000c0bbc472000063660000a06c00000000520400000000000014fe41b86059d301000014a8645e0000f1c900006198000000003409e13e0000424f000055e900000000f142625500000000b52f000000009237000000000000f2450000e5c4000000000000d5fa000000000000000000004044d0f992740000a0d8905d71560000c505213651b3000040600000c1fbc587806165a70000000000000000000000000000417e00000000000023d0c3ed000031ad000003a10000219982b41491011800000000d4bd50c654cc80d6000021170000055453e89093000000000000537184a134c2000000000000b0e6000034c60000000000002290a0ac00000000b2ae814b00000000054e0000000000009382000000003308f51a652b0000619b0000317225cb3511000052d19205000072b0000000000000f59f0000e)) else (if j<5 then (if j<4 then 0x219d04a806600000000c0eb94bf54db55ec51cd0000f14180b600000000000085860000e4080000000005ff55d500000000856c0000140db27b53bd000000000000524d720a936d0000258dc5e080a11444203c000000000000a1e054c1c47c000000006147e388734b00000000000000000000731d0000000003f30000118b70a69123000000000000000090e70000c1d1d06e00000000000000000000000000000000a28000000000a5e20000e0d0818f81f3000053ac00000000610454e70000000075e50000000080e922c3a0fe000000000000d47f0000000060e2e2b8b1a6223db56d00000000a406000095c80264e1654471a158b1a3b2400000f30052ba000000000000000000000000e2290000000000000000000000000000000000009570000045d3f203000000000000000055a154480000a4c933b00000000043170000000000000000653324e30000503b00000000000085ed63b1c413356f6003f2520092a4c800000000000053230000000030f354370000b2bb000000009499540e655700000000b5d120b2a2a6927500000000000000000000a46a0000000000000000e15b420bd1b2f0dc00000000241182150000304cd12565c20000000052e7000000000000d02231a533640000607e00009432a01032fda367e3df12a313e50000e2dd2069f356d5c1c0d33352404f41190015542c000062e9339e0000c2c800000000501e0000f59b9436f3c554ea0000000055b09441631ae410f3ee630615bc64d6000092d50000b4f4c03d0000b0db64ee050b00000025f132612b3493720d9106d0a200000000704921de00730000a3f90000f4ca45b8f3e0a2b572f5000084ab00000000c5ab528600000000b4b3914aa5b4528500000000000091b9000084d70000846ed1ca229a0000f464550600000000b08ad4eb0000002315a6000000000000f39400000000e386000013d47297a0fa63a4652e0000806b61bf000000000000000000000000000070f123970000b439000000008339000091f81058f247906af24c00000000b37ce3c2f2de000002d6334132e1606593690000634200000000439d0000b09700000000858e0000000055140000000000000000000021ab80410000000015a8c417b3f7a10b0000000000000000000052670000635c0000000030bf000000000000e1f700000000d38f112900008372000000000000e3c0d2d40000000000000000000000000000000002430000052a544f05ac0000b0a7803100000000d0a4505600008096a12c752624e1d17400000000209a0520000063300000000080451389f33400001568000051d863bb026d00000000032d930c2538c1d5000000000000000000000000f22f92bd338b00000000e3f00000d4aa04e0000000000000000083ff000002ff00000000d042903f0 else 0x29162af000000000000d1d95405241be365122b030982f084128013628ac2344190b0f40000f23cb35b000000008288000084233109b22ef10d70af0000000000000000408d00000000b312000000006001d13ff305037e0000000044204390c41863140000b13b046b00000000f2c00000000000000000f3c64282c5f84468000000000574b2b9f48eb0ec0000e094000022e45173a1cf0000726c000000000000711c539a00000000000000000000052d0000e17522cfe60600000000028900000000000000000000614c00000000e2b30000e60412e671017143000043d90000d3920000000031e30000000000000000307500070000b2a900000000f376f433000042f80000000000000000e2380000560d000000000000000000000000f5ba04ef0000f422545200000000000015c3000000000000a13ad3e200000000000000000000000000000000000000000000000042510000d21400000000d33e000000000000240b00000000000000000000553c000032e20000000000000000d58ca58465cf95dc00000553000051ed000000ff00000000b16f00006127303511c0000000000000a59200000000a42a00004470f332e4d40000000000000000a346000075a2c179000002730000000074b5d4ac1128a2990000000080510000635122e8c54300000000560a34a900000000f12e8602320732b78074a446000075d80000c5cc00006008c052950ab2777378000000000000801131db0000000061d600000000c155000075429567f2130000100b0000a1fd0000450c912d00000524000091c2c047d5e394972258511e00000000951d00000000c34aa462e254547900a09053000080be000093130000d0b812be0000c296052c423500000178c0720000912611ef00000000f04d00000000000000000000b35080320000c1a8e59600000000000000000000e31b15fc60aa000000000000000000000000b21ad482a0ef00000000f560017b0000c07700000000a393000063b7d51500000000000000000000000000000000453200000000000000000398007d34b0000015770000000000006107455100000000548600e113c85449a40c527c24f80000e44015d754f072490000757b0000000034a000000000f11da3b80000000041af000051bea0e8000000000000000005d9a487000000000000b358a1d230270000d3aad4dab062000000006088000000000000000022bc00006478e407000000000000000000000000000071bb0000d3910000833d03f2000031e860a5c403021b00000000000005f782d000000000000000000000d57f000011c7308c000000003310e609717665f4318630eaa15345b9c29f000000000000000000000000642d1572e55f0000c2920000021f453b7180d354a50e00000000e00ed272c187a41500004) else (if j<6 then 0xf379000000000000d2e300000000c545000000000000660ea02a6594d2fa00000000c084000000000000000074ba000000000000000034cd00000000652300000000a5f1e3d2f563623b0000611f000041c8157c0474548a000000000000d1e1000000000000c105000000000000a11000000000207f00000000355200000000000000000000000000000000000024bcb0820000b24891b0b4cbb5080475308f0000f2e50000b2cb03fb000091690000626862700000316854dde5ad0000000043ca31a993a9f23e00009048020f118200005087a49500000000000083ea0000e56a729e000000006253a5bf000053620000000094ad00000000b27100000000516a0000a3c90000803e0099338e0000b53ad4d20384548b3530a4140000045a15eec3ba0000818da2ed0000f41643cf00000000f11400cc000085ca00000000e2c494660000000012c9754c919a000000008564000094f300000000d05000000000000000000000d11600000000000000000000000000000000844e0000000090e30000125b8327119200000000015900000000f1ccd5280000000080c5510a000000000000a5ceb03000000000000000000000a32200000000b24b00000000000001e7a22300002138222100000000b2f921960000f3f400000000000043ae12f265da0000f41ac4b4000075250000254b42dc0000000000000000f5950000d02900000000238cb45384021189d426e0c90000041f50680000000000000000e2959529000062fe0000f27fd0cd6589d157d1bc0000205441da00000000f0bc00000000000000000000000000000000c256705a0000b05b0000232e0000e02b228e61ea0000522c01ec0000000053a6810261520000f5880000b0360000835f0000000020570000309e75043302f4d50000000083fdd14500000000e0a90000f194728bb45544d10000000000000000a5f5000004e5329dc0e45582000064a31202000002b600000000248d030b42c1723ff2a701a2742982690374800c6283a0da0000c5f20000f0f0000000000000d5970000000065dfc064b43f0000000000000000000000000000039b0000d1350000251860a373c195bed4c0000041fc634d000055b2000084270000000083044603000000003024000010e5153d71210000224e00000000000000000000000000000000c0210000035e21460000000073b9504e228cc32634b9f1660000d25a0000c298000012dfd40a0000e44715c7000011c10000722694b6250fb1b633f60000c10c10405080e31144df73dd74f6b11bd3b4000071e4f44ab18c00000000000000000000000000000000b43d00003443933b000000001484f4a60000000053ccb59e71c6a257000040670000348f00008328b15cc3b583be00000000d3cb0000734000000000201a3 else 0x1090517d52eb94d80000000041110000855b55d642650000000000000000a1f5325d71cbf31f000000000000f41e64e662a1900483c3230e0000235d000092aca0392590000000000000000063240000000000000000a0b900000000000000000000915115d2000000000000b210f34e00000000000000000000720e846d83da5575f287341dc03300000000a193e5de000000000000b536009b0000a2080000f59d000000007517447ad089f0c2d48c43a7e4f77130000000000000000000007250c36b0000c259b0a800000000000000000000000000000000e600a2a0f45400000000000000000000659af0ce92db51a7c3bc00000000342400000000000000000000000012f42019000074d95134e3e36333000000000000518af49ec0c00000f0d7f605000070fb000000000000d1f20)))
def g63D9 (j : Nat) : Nat := (if j<4 then (if j<2 then (if j<1 then 0xb10ff50b10ff10b10ffccb10ff8cb10ff4cb10ff0cb10ffd0710ff50710ffcc710ff4c710ffc8710ff48710ffd0310ff50310ffcc310ff4c310ffc8310ff48310ffd0e10ff90e10ff50e10ff10e10ffd0a10ff90a10ff50a10ff10a10ffcca10ff8ca10ff4ca10ff0ca10ff90610ff10610ff8c610ff0c610ff88610ff08610ffd9110ff19110ffd8d10ff18d10ffd0d10ff90d10ff50d10ff10d10ffd8910ff18910ffd0910ff90910ff50910ff10910ffcc910ff8c910ff4c910ff0c910ff90510ff10510ff8c510ff0c510ff88510ff08510ffd0110ff50110ffcc110ff4c110ffc8110ff48110ffc4110ffd0c10ff90c10ff50c10ff10c10ffd0810ff90810ff50810ff10810ffcc810ff8c810ff4c810ff0c810ffd0410ff50410ffcc410ff4c410ffc8410ff48410bf58b43bf98743bf58743bf58343bf58a43bf98643bf58643bf58243bfd8943bfd8543bf18543bfd8143bf98c43bf58843bf98443bf58443bf58043bf98f42bf98742bf58742bf58342bf59242bf98e42bf98642bf58642bf58242bf18d42bfd8542bf18542bfd8142bf98c42bf98442bf58442bf58042bfd9332bf59332bf98732bf58732bf58332bf59232bf98632bf58632bf58232bfd9132bfd8532bf18532bfd8132bf59032bf98c32bf98432bf58432bf58032bf98f41bf58b41bf58341bf59241bf98e41bf58a41efd0641bf58241bf18d41bfd8941ef90541bfd8141bf98c41bf58841bf98441ef50441bf58041df59731bfd9331bf59331bf58b31bf58331bf59231bf58a31bf98631f7cc631bf58231bfd9131bfd8931bfd8131bfd9031bf59031bf98c31bf58831f7cc431f74c431bf58031bf59321bf98f21bf58321bfd9221bf59221bf98e21bf18e21bf58a21fbc8621bf58221bfd9121bf59121bf98d21bf18d21fb88521bfd8121bf59021bf98c21bf98421fb48421bf58021bf98f40bf58b40bf98740bf58740bf59240bf98e40bf58a40bf98640bf58640bf18d40bfd8940bfd8540bf18540bf98c40bf58840bf98440bf58440bfd9330bf59330bf58b30bf98730bf58730bf59230bf58a30bf98630bf58630bfd9130bfd8930bfd8530bf18530bf59030bf98c30bf58830bf98430bf58430bf59320bf98f20fb50b20bf98720bf58720bf59220bf98e20bf58a20bf98620bf58620bfd9120bf59120bf98d20bf18d20fb90920fb50920bfd8520bf18520bf59020bf98c20bf98420bf58420bfd9310bf59310bf98f10bf18f10bfd8b10bf58b10bf59210bf98e10bf58a10bf58610fe48210fec4210dfd9510bfd9110bf59110bf98d10bf18d10bfd8910bf58910fe88110fe48110fec4110bf59010bf98c10bf58810bf98410fe44010e7d0e439f59443f3cca329f594329f594419f59731be98021be580219f59740bb98840bb588409f594309fd9510 else 0x1ff99331ff59331ff98b31ff58b31ffd0b31ff90b31ff50b31ff10b31ff90731ff10731ff98331ff58331ffd0a31ff90a31ff50a31ff10a31ffd0631ff50631ffd0931ff90931ff50931ff10931ff90531ff10531ff99031ff59031ff98831ff58831ffd0831ff90831ff50831ff10831ffd0431ff50431ff98031ff58031ffd0f21ff90f21ff50f21ff10f21ff90721ff10721ff8c721ff0c721ff99221ff59221ff98e21ff58e21ffd0e21ff90e21ff50e21ff10e21ffd0a21ff50a21ffcca21ff4ca21ffd0621ff50621ffcc621ff4c621ff98221ff58221ffd9121ff19121ffd8d21ff18d21ffd0d21ff90d21ff50d21ff10d21ffd0921ff50921ffcc921ff4c921ff90521ff10521ff8c521ff0c521ff88521ffd8121ff18121ffd0c21ff90c21ff50c21ff10c21ffd0421ff50421ffcc421ff4c421ffccb40ff8cb40ff4cb40ff0cb40ffcc740ff8c740ff4c740ff0c740ffc8740ff88740ff48740ff08740ffcca40ff8ca40ff4ca40ff0ca40ffcc640ff8c640ff4c640ff0c640ffc8640ff88640ff48640ff08640ffd8d40ff18d40ffd8940ff18940ffcc940ff8c940ff4c940ff0c940ffd8540ff18540ffcc540ff8c540ff4c540ff0c540ffc8540ff88540ff48540ff08540ffcc840ff8c840ff4c840ff0c840ffcc440ff8c440ff4c440ff0c440ffc8440ff88440ff48440ff08440ff99330ff59330ff98b30ff58b30ffd0b30ff90b30ff50b30ff10b30ff98730ff58730ffd0730ff90730ff50730ff10730ffc8730ff88730ff48730ff08730ffd0330ff50330ffd0a30ff90a30ff50a30ff10a30ffd0630ff90630ff50630ff10630ffc8630ff88630ff48630ff08630ffd0930ff90930ff50930ff10930ffd0530ff90530ff50530ff10530ffc8530ff88530ff48530ff08530ffd0130ff50130ffd0830ff90830ff50830ff10830ffd0430ff90430ff50430ff10430ffc8430ff88430ff48430ff08430ffd0f20ff90f20ff50f20ff10f20ffd0720ff90720ff50720ff10720ffcc720ff8c720ff4c720ff0c720ffd0320ff50320ffcc320ff4c320ffd0e20ff90e20ff50e20ff10e20ffd0a20ff50a20ffcca20ff4ca20ffd0620ff90620ff50620ff10620ffcc620ff8c620ff4c620ff0c620ff88620ff48620ffd9120ff99120ff59120ff19120ffd8d20ff98d20ff58d20ff18d20ffd0d20ff90d20ff50d20ff10d20ffd0920ff50920ffcc920ff4c920ffd8520ff98520ff58520ff18520ffd0520ff90520ff50520ff10520ffcc520ff8c520ff4c520ff0c520ff88520ff48520ffd0120ff50120ffcc120ff4c120ffd0c20ff90c20ff50c20ff10c20ffd0420ff90420ff50420ff10420ffcc420ff8c420ff4c420ff0c420ff99310ff59310ff98f10ff58f10ffd0f10ff90f10ff50f10ff10f10ff98b10ff58b10ffd0b10ff9) else (if j<3 then 0x7cb678d6741671866e166aa66886651662165ea65b36591655a6538650164bc647e6439640263b66371632562e762a2625d621161cc6195615e612e60f060ab5f59606660285fc75f825f595eff5ec85e6e5e305deb5dad5d685d2a5cd75c925c3f5bf35ba05b5b5b015abc5a705a1659ca59a15963592c58ee58be5879582657e157aa5773573556f756c05674564455f155975567551454cf5491543e53f953bb536f532a52e55284524d51fa51bc5169511d50d8507e50324fe64f854f324ed14e7e4e244dd14d7e4d474cc34c694c0f4bca4b7e4b324aed4acb4a9b4a644a3b4a0b49db49a44974494b491448f248a648764846481d47f447cb477f4741470346e146bf4681463545db45b2455f452844ea449044604430440e43ec43ca439a436a434142fc42cc4279422641ef41a3415e411940e940b9406d403d3ff13fb33f6e3f223ef93ec23e843e313e013dbc3d853d4e3d093cd23ca93c413bf53ba23b5d3b183ad33a803a1f39e13979393b38ef38953865382e37f0379d375f371a36e336ac3660362935dd3591356f353834ec34a73462343233ed33a8337f333332fc32be3264322d31f631d431ab31823160312930f930c2308b303f30012fb52f622f242ee62eb62e782e3a2df52db72d722d2d2cef2ca32c5e2c042bc62b8f2b510c2a2b0c2ac02a7b2a2f29d529a52967293028f228b42868282327d72784274d271d26e626a82671263a260a0ef625cc25872550251224cd24962451240c23c723822336230d22ba227c2230220721bb2184213f20f320ca2085205520101fbd1f6a1f171ed91e9b1e6b1e421e041dc61d881d4a1d051cb91c741c281bff1bd61b8a1b4c1b151ad01a8b1a461a0119c31985195c190918c4187f183317f517cc1779173b170416bf169d1658161315c0157b153614f114ba1475143713f913ad1353130712bb128b124d121611df11a11155110210bd106a102c0fee0fb70f720f3b0ef60eb80e880e430dfe0db90d7b0d360cff0cc80ca60c680c2a0bec0bb50b700b2b0aed0aa10a630a2509d209a90979092d08da089c0865082007e2079d0758071306d50690063d05ff05c805830537050e04e504bc0477043203ed03af035c031002e702b702870242020b01c6017a0151013d011b010700ec00d100af009400800065004a0036001b0000ff98a43ff58a43ff98643ff58643ff98243ff58243ffd8d42ff18d42ffd8542ff18542ffd8142ff18142ff99332ff59332ffd0b32ff50b32ff98732ff58732ff98332ff58332ffd0932ff50932ffccb41ff8cb41ff4cb41ff0cb41ff98e41ff58e41ff98a41ff58a41ffcca41ff8ca41ff4ca41ff0ca41ff98241ff58241ffd8d41ff18d41ffd8941ff18941ffcc941ff8c941ff4c941ff0c941ffd8141ff18141ffcc841ff8c841ff4c841ff0c84 else 0x5007922511125858a2031114583a9042c81028487022c8901c5090e14596203912c684831410a10448092c1fc8a0c48a14445892c50107f2282122c5892c5038af2488922c80929e438a00149162c8892c00310281c8222cb1404388072058928008110e38b1200a1a0a40b07248892c1a8140e38a222c49628101072459012502802c1c81624a50221c62224b000d1c510284911624b1424282072488b2c514c714088122c494011c5112040b1200a058e288162488a2c1e814123911658a501424720ac1891050b0e500d022248142c8072800b092088a2c1c04928408222cb14922880e4450b2c1ca0220249142c39400064912048a161ca0092588104451012583d093e4a14445160fe4202284111658a790808510445901258a1aa127c8a2c82b080c48a2c490560818c285890e5084901e4b14285900e50481a127c912c88a2c1c00928408222cb14202848e285800e5009022249142c3940040b092088a12683800804a122848716188f9365091624a1a0e47c801448b1252879221051028594341c201044492c2858728084f92210016285890e18b142040b121ca1614407142c48728581052048a1624394340029620509220829014005024480a41d0008585142438b2c180792848a12682160e0c2942458928680791410b122c4872940b7914411142c3941210b790a08b1450d0b001fc840458a22240052029121e44840a31a00442160230a12583860044a10245890e5088a20396142c39452441102450b121ca04000489028005025880a503842838b3420a0e10a0e243222cd0658507342112024322242202cd062c8090c59008507201902c68399bc9993995c992598fc98d39895985e981997d4979d975f9736970d96cf968a9653961c95fa95d895a8956a951094d99494944f942693fd93db737c9388934a930592ab9282924b920d91d691a69176911c90e59099903890018fca8f778f478f028eaf8e7f8e5681358e268de88d9c8d348d048ce28cb98c908c678c228bd68b838b4c8b1c8ade8aae8a698a2489f489d289a9896b891f88e888a3885087fd878e874286f686aa866c8627659185db859d856d8552852984f284a684768446841683e683af835c831e82cb828d824181f581c5818e815e8135810c80dc80b3807c803e7ff97fc27f927f317ee57e997e627e0f7dbc7d777d4e7d177cd27c7f7c4f7c267bfd7bcd7b7a7b357ae97aab7a747a4b7a0d79c87991794c790e78d078847854780177d8778c7747770276c4768d7648760a75cc7580754274ef74bf7473743c73f773ce739e737c735a730772d0728b723f720f71df71a1714e712570af707f701e6fe06f946f566f266ee86eaa6e656e206de26d8f6d666d1a6cdc6c976c676c3e6c1c6bfa6bae6b706b166ae66aaf6a7f6a2569cb6971691768d2687f68256)) else (if j<6 then (if j<5 then 0x64410122584043830300a8281a0a4c5208405034000ea41470a040031c805000445208700022911c0548016381000842240b0e042c38e40480164438c404800a2cb071c8892c105800e391205bc861228a0210510125857928208904048022145792820b14448092c50d040e281882c8902c525820c1c816404852800b07208099650887188892c52584061c822404960c0ca0720890525bc8a8e2c112404808e285f92241012002c7142fc96248892de45471610012448160fe45861440a2058d000e2c0862250a202438bf20031624a1114242160e0bc8b0018c22288160e0ca09208902d2ca0a1238a201c0cb2844490445160e5258406249222c8163526594f228a144038b92500792c48a1640381932ca792250b22284960e0bc94961019844816162848c288000e045911240a201c00b2c2472228b07082c009208902c1bc8a045082240496341c5031c50a1640b140e2bc8e2248b2024a0715e400e2c5111624b14081fc8a0438b2240b03125038e2c814124438c2c8140024b071c88b2c50212121c82240b03925038e2c8149200b071c5902924887188902c0e38a12508222c81628385020e48b205238a222471640a4714004962088b2c518471410492404872c2fc8a1c510121cb790a2c112288090e5bc8b08009144049a0e5818528490126839129e400a245100e08494f244300280110a5808a685090e40a00f2442032c8090f2cb14f22881440487292fc960418a16043160628a121cd002840b0406510121c88bf22872c28807f2a488b0448a2024b07f200301285002c04291145092c1fc9116100121c0800a28b0c404963403c8a0a5091640496341c5000c04a162c8092c50d020e282812c5901250d042d1c50002590125830322503902c81628388820e40b2024a110e3052200b07145892c50911081c816404960c00a07205901250b05041c816404942c100072081a062488a0c04a12404960c0c88a8fe4a142c80928682802c1c92c2c81453e488a8e08a021c00a0a2852c0088714b0b1251879222a3842850b201cb001250816403942c2848e285900e5021600249144039a23241012848a2068587220c294245902844d0702145122c81493e48821440a16403940024b1004b00222452c2858728402792208296285900e5a480f250914688070de4b022848b2014a1a01e45022c50b201ca492de45105828900045142c3942210b799200116288160e0c8941240b201ca1114247142c8072808091124812c004885850b0e51811082492224b1a161c403144942228496340838b080cb1424b1a0e2ce832248a2024d0716141962488a12583800c40a124449696505101c88a2c1ca4b041881228487032ca112040a121c2cb2840b10445892c68394f2005144450b08583890453c860060a202438b0a500792c50a162439602 else 0xa130821d0a04ae48d4e0cd080412b0c0d38e4048414093f91a024ab2d38828406005608816323a72034a0356241172d5871430809549c1142958802406094e0892240496569c6790814002308ab2c9c0980835882288ab125862708340022889012595a7034248cf21011a24127222027931402ab2c590089dd14560410c920019a008c74e51d0404ac2832c809089cc0203e460092acc2cac504020bca71a00296ac8042c08401a1246272d58402082804e391202460796ac2162608531f3253d01a94b565938122348096214118ac28c8e9c8901a58480046134e20a101201584244938e9c594200c0042a5ab0e2881812a93842852b1004498209c212245801c22a14013c90630b0a048141c0c706293c9002891c20b000a30b0252480063108e38a090a0c7223808b92006149c4800a296100c8d000387125800e1054b2c041aaa04804928a04024559b18584024401b18807220400a28211020052210380022910c04504262001d065082818211000c0912421126293f900401221000824884002111004582f2a40102c28e2804b9106002144480b8e5031702080040661102242001488c976898a1c002020259100203070804722384000e10101225d0203831126005050210c0814091f20060814091006c6224000110884020042204200102820247c8018091202c0041888b281000a46593202838100109002088708046a32c706022499022002172c9968e0480918440042cb0504383802439100141061459395065110a083100005383245c90a081aa4f4001258908160010c48710121418c445892d1c905280c11424908200028c465800a0c5164e54114003880c0c8120a41100201960a05382265890008303549e80528286020018b241120a068001c10e100c0052c4889724b0206015054e468172c011021410c465920c0c001a0149169c3160be400e9c4142c17c801c5121c20080085939340aa7f2002161cb051c9c00a2cb15284430af2104134e0019c448042c2030106013942c8490a1cb15149fc802c8f920253960010292404a71c18b000814916253882c094f90048b202538e2c0d5940a10b2c445c74e5037908080050668b2059388120029024b15232c20a003bc934e1411c40b0010182270a4112c007080a042024e50a960038620595094e102981430123e400d253910a07c801c20e10148802c9c8152e4840a04980f244b172c4842c040110a44b20253860004205253881640b00083902d1c59400107232cb122a283900010a2220b10009c20f2c9a71c1849600402952e3a7222499620002140480008210520870b0004720a4106541c500020ca16414820e18a010648b92a4103549e8002458802400021880400380d10aa4192263940344800040c920200a9002cb20a470354005010450010181d05204712003880) else (if j<7 then 0x1872838084012c1064e48b120029054513840c5114e18a79003164e18a7900305281878a4fe401010a161c04312105c0272c7140c9c00a2c80792589b1974020a29e47a70080b2c9ca000c311129ca179610085f20830034b474e5017952008201539402c44800818a14a4480549e58220005034148818589001c09004208001412a4f2e82921485041d50a4f40012a4b021cc4880a0209525810e161c008205492ca413154013cba05901c21480148a912144016202582285892d1c410000880a0840162025d052480281052b2430356105121558a0848412282121068a241bc808e0822b2828314515c71e1082050106742890d571c2033250a011d584195962a0420a2439156105002430a2a44c040a4bcca8e6d598288140ce9584944801d066002845d0a0a4822b2b1c19849d0a92602079402801566115658315151c004248cb56e868a0a481040259622ac28a2457cc700101192d5d020242920d2850108613001c51220ac2102ca0f201c18a8e002142c380042050014381123818e24014020a3831c829002040a0838e2c0040e1c300280418c087140c023831e4821c44800023960e0070846588061c1011cb47000849620303534008e2c0120c0438404209161409406ae38420a06240412b080e39240287022c2081c8960a48c040e04008285872418214560c09244a06240c208020239442498081e82b024110e20301085800e248cb2420487080809244b0504484010802394465900e2030908049200008b0e1040e0459420023841c48a8e2c002188040016547520c816008099452382064d9521410b951e80026c86223c801000c81765496041c3141e2a3800668bb325482951e8002420a8ea400b2d4890a34903222800104647125838a00087961028224181ca00068293020504044ab00388562420515413930c4901210281a09c310102820ca9380572490838409314158521589081410e02c48800c590121238e294028624205043830130c402b925ab085810654253800a52b1210b080c1d885a038b56242020c1c2801c4cb2c295840cc68054e4e4984c28e102401056109124c2c71c2c0142018a96ac4850c6038a20a9384315851018089301c20e28802929c00a40100152538d0641004040494e0c71a0818a929e80020908164048018847243058028081932c803003038a12a93822c401064000c0e249125811211268001ca01184030300389051c91493400102c11202324d00040d042a4a7a00072c0840322308490048a20087094e0069658082062a4a71a028172c612020c8090a34880046472440b090031012513f9301812b080cb1211388283002b04484189ca0d560c110404a72820279920012b2c52b100490e08093922959808315270440a5624c0802106270450a57424aa4fe420224498080414956013922c else (if j<8 then 0x801e282810c6140c0400315c900c500800638a24383032c51391e4b0f4e0c2941c4824e0cb06182271c0cb0618294222800e05e65a72a18c0848a030a9c30e44a031c1410196193942dcd00858383283c5270a18d20113940c0c00e0939228198001c75a540838a003148196584004a5a90231112006020ea658125cd0083830054140cb525f90a50b000230bf25800117c892c002811858d04294c7f200816242160728a470014a2c34a0b0418579020e38f0014e102438a00146b25800110885f20008a4029600045f240b000228b2c0890c22a400824216240c88528acb8e281142c4808c06a55978e5842c488805220724380052c20624382b42200b4720107522c00818589081c18528007122c4826804a05011c912583800a2062218080124871c0008ac14940047cab1440660a4191571cb811452b601031114a47f2095b02235481144b02c0410a53e46808eacb6058504a20d5858e3d4962c487605888214515c7f23148f3c5302c100ca562002929829f25a51b0b1d59128530520c7852200096295a9040c01114c08f2115a9224d801144911610b0354513800c5110804196009c3102830b4f2400c040060c701232400a109080c5800e1e5d008195164e008c928a0202455851832b04048851848722080851852b220808518889052402b023912e2810806146ab0c04b221418228ac301206910a0847955240015658802308890aac110463ab0214594125c114465ab1a145071204114ac4110e0808c5800202455851c106024400518496001408aac1000a04556008810414620440820a28b4e5bc82920074e20a16f20a4802051210064800459393246f9009c1161cb02032538018b1522141031423c8d4e0031a44b0504201810c01394246820e5a48a4fe40142538816580021c8968e9c609282c30004591965800c0e284a72a08b22004092c140a70448c2206480146024f240f90038224206119200b272454ba009d0d23240012c5cb1a04485043104e58100153922c0800ac0212572408cad80908141aa0e280862c5b0081c1912818092c0205101950002ae4944580410000ab0a430091c0010a18722240050229156c020600380902872a01e5384052c916002810e1040e2c80e0200384042092000289549e584205840a4c527f20081640b121c118870020a161070700206a124b0a6213c93009e5963840b5200522044310be4004052ca16423882c094f9004900a2008962025842400614525a71e0880014381284830e2c007021a594044891200282549e806202820c59527a00082c087080c44a170048a160838e0c50012225c92c088aa0c9cb80a05962438a000c34b0a48a012e443000450b8e48b1400087121411202c40500c48a0c51380147a70c53c80184940c0044e5030010a04143bc80272d3820c5800a500844e else 0xa030c2041250186102962a0430328207225c186280040e00a060620520503031028a24200c904513912e4f91e9c1141c8804e1bc970a08a132cb014f27c8c0450916404a7280818e2c4a7245000206414042958e1432b042870a0068714263ab0440714ac70b2824782255962a0410a1c391561460214387562810e1080a043840004587042060220a0b0c26382205092a440021de55270b2cc08580120e1440e440071c08b010a209734020012a93cb0a4b90e5008014506280400a04a060020a296810c003954b0c04b161039206503012038e063011496180932dcd008388))))
def g63H9 (j : Nat) : Nat := (if j<5 then (if j<2 then (if j<1 then 0x609a800000001451c61d861b88000166db927e70acc00012662000068c65cbac21c30000000000001e4d000000000343240000000010b200000000000000000080200000000000001518c00008365189200001045890de000000000000000003007000000000933962486ca70000051545863000016121f105212780000007ab278800020df2000000003079c000024e100006043a52340000b3d2ba152c3dc03100000581d4000040fcf40c80000000160cdd039118e1ca0f6777811880003cb3cc052000000002c7f80000b3c38000000018520204c81a100000639ff19d00000000000000000705f5c6ee286a24598000000000000b11d80000000000000000000028d260000000000000000000000000184180000000070ec40da34896a3ee0145e8e8748100000000009d84456cc80c0082800000001e2e483f5800000000000000006911800000000c0040000000000000741749ea8ced4000042840000012120000000030c300000c821f3bfea048c8da0000000030b80000064e2000f921f00000841d210f8000046100000000000002c15aa1df0000000014e60000000007132e46ab65cb000028f9f4db8a55a534600001cafc0000000041eb8000124210000000000000e276643f0000000004344f17461557052c832241c851fe149dc66de0000414fdc580c8c8f05b8000288706321000000000000142046499d979ac6980000b0d680000000000003130000001288a882000000000000000000000000024fbc000000000000000000000000030758000000000000781a2c6cc0000000020ba54e2800000000324e000000000b079a83d5036e00000000000064082000400038040000000004140820000002020218400020803b00041270258182020c0011a006000008003000020500001820a1c387481000120005060a0c00f000018500281000824107141c2820200000120840710040160000081060088b020420d00007840014286161c7001400080000c1010000100040028c00001140624581060c08000000090a1830004101810010617043d2800004a860c042020224003100010104080030a5020218100000204003040400a3430008000c009140460c0600881040421a0010101822c01400009860608203000c80e0001083001c29d3004181040c40b02087011614002080d202040070104843810200f042c0c3020e002800000286040010100101000420587020020010100801000189022820004001810c3c08d06201030a00380120c0050204081021c4830224081063450026080000c00103020028b1228b080008b801000101020c4011a003011004082080030d1e0c080000000000141800004107040070a08000000000788005c4800208202100410c060c0800a5000602040170408883040060622000880a18286 else 0x800000000d13561a600000000080857989c000020338405c2344000020860000000000001a880000000001478cc63f000000000000000003181190444628488100002a3b800000000000039fcc0000c0bb647d089f4000000005473b00024474000000005117a82b20144f49700000000000000000000000000e8a2925da11f0ced04405227d000034d92000023cc8000383d6618a000051ffecb400000c37400aec00018169b39b99bf243c00000113fe9671cfe9c6bb92b0213cbc1a2c116c17a0000000018307000000001807ce7c7000058fd8000165e4b11aa8dad5046e934000000003433400000000609b40000e4e530f43a3bd8446456a00000a439c534a6450000683140000000000004050400000000f33a92374000105dfa2c46176800000000000048fbc00008643000000003cc18a40c708c59adf10ac000010d200000805600000000798cad22400000000000000000000000000000191a60000000000000000000000000000034f9907f920ce00002cf900000000000000000001530000000000000000013220000000000000000000000000124a5538879a90000105eb33c6b1516cd0c000000005246d423c275a000062340000084c1b2c9a8887448a000090a680000904b0637d23c800000001477300002800a0e42000000004175c000000000000313f54ea8000083ab800000000a769806c800000001034f0000417b4819c477b93800000000012298000051e73086e000083205892400000000324e000000001811300004807800004660000040de80000c80d00000000385e5024e5376a0940000004da00004a4ed05720000000068b47c1e0e6705053000000000a70b000021f3800000000a1365993cc81508c2b09749b980000000042f1a923d4af0c5620000000034b86000000000000000000000317f8000000000000a1f6f1cd805f52653c33c800018fe4a4840000486a94f89a84920ada21c611680000804f800000000e88552a21921e513200000000000000000a0fb0000000004e85a3c7c2cfc05324f74000070bfa9e5c83b60000100221a3800000000917eb160dd01080f1000008f9184448039d0f979bf800000000e3de6988800000859c1ae00001c998038531550000144a2c3e5000000000000026da0000083b7c422c531c278000000000244320e49a49e4aae00000000000010a6e0000d2b7b0fa0000142390000000008c4d47d70000000000000000000000000000000000807b4849800000000000000000000168cd00005021609abe083000000003089bc2830000000024838000000000000000000000000040f08000166d5e0ff00000000102fe00003a040110e000000002a052891a000000000000000004678f42200000000127a0000000003c2920733000000000c4e40000000009ca0000000) else (if j<3 then 0x2b18d01a2cca4d6148540980000000184f300df000000000873e000021d2a0c1e0000000000000000000001017800000588000000000000010a6000000005211b02960000507a79267824980a5000009226c7b8084ba2b60000000014478c446d1cf400000000000000000000000000000293a80000000044a508c2e04dde27c10e58000004cb21c5e44f587900001258fa418800020a93007c0000000004ba848a46495e8ab8408922f6f098b1a65c69400000000019fcc553c7d0000000000000000007162c1408000000000000599a887cc0000d2298a188000000001015000000000000090db00000000020c8000051eb6440341978315f13838b6a000000004a38c0000000000000000000000000c31f0000000000664b294000000000a06f00000000000000000a0a30000000fa00000000614b80000a864000060cdc0000000000000000000000000c3618000108a0000002978000000000000000069b840001c6bd0000108340001a60900000000006ca000000000000300ae000000000000000000000000009fc00001008700000000189100000d19c80001c2160000000000000000000000000000000000000000000000350400000d166000000f3e0000e2ee000000000a8bd000000001c63049160000000000000682c228a00000000000000000000000000e0c2d183000000000e11c0000690f2ce8f031c61130000000002795000069d700001c3970000715b4000005a400000000000000668000000000c3a502e2d280000000000257b51150000000000000000050cbf0570209e0000000010f620000000000000000000007184a1f4c000000000000717780000000082dc80000d1820000000010b8607d4c25b000000000476ba3aa00cc005b990600000534a1243dcc2c68de41fef89994682051a30bc5207c0000a1750000000000000821e22acb13780000c3a2b4a5a18bf43a725e1000060e1c0000000000000000282f2000012ad8000244c8e71700007190800012824a17e01c0743ca0000e39618f5d8b580000844e800018686a1d473af000000000224c00fb8000383da00001147e905c00000000120b000000000060b000000000000000000000000000000000000007942e0d52238e005c800000000000000000000000000000000001018000145a3000000002004e00000000523d40b1be140000000001c73923ca30b980000000102c600002828b8f6545ef000000003859e0000e1bc80000000044eb01c9e874000000000000000000000000000000000000000000000000000000000000f43f80000000000000000385c000000000318fd13bccb656444a164fa4b40001a50eb2d5f19740000e7a901ddf030c00006115a35fe00c0000000000000111500000263500000000000012311000011ac4000000004177389 else (if j<4 then 0x7134800000000224e8000302a348292224589298c37043d000000000000000001484000000000859600000000000000000b3bc80000d114000000002966800000000a2b1d9dc800000000000000002d23aa47b42b7000010f5863d6d3868000000000000000000000000000ecb237e03af89f2000000000000000000000000059f9441bc000000006867a512e23c5c0e0b106c000000000000613e3c2840000f0fa800000b44000a71d581fdc000081aef44e09010d084a3b1314bb93a609520000f481b251c8c10c32c000011c8c10b984090000622540000a56500000000307ee00000000000a40000c410029e8000246e20000000000003426e000092c3800014b52494c037a800000001658e00005838000000000000060950c07e0000b3fd800000001c0d5000000002516c000000000000000000000000009a714e14000000001a260510800000126800020209e54eb3c199bc4c61e0000000000001c1b60000000071ba400000000006049ac800002134a03dc035289ae000071e2424e40001413a0000399a40000000003eae90600001e6507294a1f9c02ec00000000117340001a5fd6125800038aba000000000000000000000b09b7a179c42b045a0000281f800000000000009727cd00471b73644a03bc345684f23017a1e18e25878400000000000000000000020a780000415000000000000000000000049b7c0000000000003817689a800009463ca0ff02dfe01dd1a280001407924c000007a0a800000000000000000c23a0000a42081acc000106b800000000300aa000000000000000000000c3be2098f064bc4ed21b1190c042ca0000000000002509c85a7439d29bb0000128db000070b8cc4240000a31d80001c533e647000048548808e068f000009df80000000000000000000000000b18b6a42845b62510b1d780000000000000000190fb093600000000703ba11c3a85a506380000015da1f6634d60a3083e9e2a7b3d3800000001a12a000000000000000000000000030ece0000c0ca0000241432496629569934000000000000000030f700000000008fd18ab00000000010778000000000000000018a660000000000000c195653a50a380003884fa40b438ce1f0dc97a61fd000031c08000127fa70958000202500000d16138ecd0223c054000069710c36bc4b683ab50ab405080000c3366172bd1ee2112416ab245205d80000925a800028919602d901110e6800008202f05600b480000000000003a470000000000000223f40000000000000000000000000f1dc0a0d400012792a077800000000c5e9c010800038cdc0000000000002020f82520000000018dce00000000000018ae3e73c0000423010abd00dcb360b890400000000000048e4ad0d9a0d7212c78db00001280 else 0x93af800000000000000000000011f00000141a000000000849100000000000000000000000003c648000000000996c00000000736a39ed800000570000020fe4caa8a8fe000041630000000000000621d00001e8b2000028dab8fc8a6120000000000000000000006a018000187650000000000000c00e000000001081a453c00000000000004924c341521cac8fd24940000718d0000000004107e855dd0eda25d000001e080001c315946221f51c347e2d0000072315caa106c202408000284ae6326a2d680000000000001045981828ca800004240000000e4f03a50000000038c1dc03593056811400000000e32080001415161a000001081f84bee839521a80003ce1200003323000000000689a000000002c30f28eb104dc2073c7fd48cb702b68abc0351a1cef1e911fa2406c0000734e80002cede000054a18000292a00000b2bb706ec00000000949f80000000000000000000024f840000000000001cfcc00000000000000000000000000000248760000c2a0c83c8000025d8d3a780000c8d0000023e480000d123204144218000000004293017d800038352000000000000000000000632d000029034000003ed0000207ba0000b07c80001cec8000000001a11400b3c199d024d84bc0001456900000000251f6000000003a1e8000000000000000000000a3a4000000002c4344630000038e23c418828910c459494929dc227b3c371c38c2b407f5215f6817b8f3406cd00000109000000000a150800038c020000000050dd88b6c0000000000003c8cc0000124c0000048d3e018000048440000184a632ae00002050200000000000034b140000000000003837e0000a415c92b000000000000021e5800000000000039df4000105f9000018ccc0000c7700000792498acc855300001825381740000c19380003c0132623b45031b4e0ea40000136c69f8c00000000f1e1d9d8c8265417a000071ca49179e1bad2c900000000165e0f476800000000232961dea127d8a46000000000000000000000000008c800001e3e90000095f00001e561000071db400000000e489814af41fea0b1000072196433e00006350b86740001645b00004020acc5b646300000000000000000604aa187c000000000000118614a7600000000318e800000000f3528000000000000e355800018c1a0000c0e6588d00000c7450000100dc000149040000000028dcb622b71658000000000000c2db8000310cc610ff117800038090000000005034c000081d1f4a300000cb2880aff4135118450cf093e00002863c47ab87a1a296000024b790243000000002481ca40f00003145c000084db00004801889718032a1fc198da85dfc833a3e7a8e3d0d5ac504935b4a4bc0001833c000000000000020b000004933800000000400c816fc0000000000000000))) else (if j<8 then (if j<6 then 0xc995a5f1f46c80000000064150000000000000e607444700003c27c00009018800000000c8010000000000001a4e7a173809c400000000601280003123ee39be2e13a503408c000000000000250ba0000102d5a1840000000021048000012160000933baa4c400000000000000003c7280000b0b180000837200000000517040000e5750258800000000000000000000000000591000000000000003b7b39680000000000000000516f842c00000416bf8538c806a6a8000000000000168cc0000505dc4aa2000000000000345580000d2550000000000000000000000ca0608d80000722ec000087bd31df800035013e483105f8000000002527a0f8000030655872600000000086d2000052c10000211c9a1a10000601d800000000000079cfc0000000000000000000000335c107691cd900e0000000000002c56b0628c28fb2408000068fc00000000205414203000000000468d687011380000288ad62b7e1868000000000000000000000000107b5000000000000000000000582a80000479d0000000000000000000000000000000000000040f6c00000000a44410fe80000000012648000103f9c8280000197fc0000000000006075400000000a1caf1c638f29874de066000008690a00300005a1a400000000000010dcdcec466b42031216ed06b366d6703880001832c000070e300000000164c800003128c0001e185b237322a00000000012a9503f6cdde000062c30000048246331e23e8187400000000000000003c50c000042010000000000000d225000000000201200000000285e0259d00000000286c3454c33da1a1cc00000000000079756cb8a0000330e000038dfa0000c2616115c00000000e2fb00003c5ee0000e06b000000000000072fa28034000123510000000028f7e000011e8a1a280000c08c000039853c5ccc1f300005017e885e000000006988045d747fe41410000181ce0000d35a80000834a00000000314448028a72f0000611900001243f74a28000380e8a214000000fff028600000000000030af40000520fd8d6f8f76837800000000091a461620000000000000478e0000000004f6fc94200001a328c8c4c86dd2f9d108b11460000000030d080000000000000000011cc0000f039d97400000000000001223c00000000340d813d000000000c11480000c431a8ba00000000210fa00000020113b0000000000000000000000471a03a31957c000160660000000000000650ca13d80003c2f60000000000883c00fc7a800002a45c00000000000000000000042bca0f10000211d200000000000014a680000e3c9b83a8000000000000000000001870500000000000000000a41e8000000000338000000000000082740000000024046000000002848b0854c7f6b2b97952e82792015000029492c5f20000 else (if j<7 then 0x23a019600000a2cd0000512380000e02c90361a3520627e1c7000000003483d06a0614d80001d21b850f0290800000001216ad40ac0e58000122050000190818388000000000000000000000403680000000087fc0000415580000000000000000000000000000059f5b47b20000109e800000069e358505180002411e00005417800000001e45c50d8800010d07a2d3d08cb0b6000000000000000003052a000000007805d430600000000000000000000000000000000000000000000000000001ef00004a324000000006494000000000000000000000087c0000040f480000000000000000322b306c0000091429142acf8ba74c318261640000001acd25398a34ceea031b000061b3c0000000073c080000000100b8000039d600000000000000000000000000221700000045000000000000000000000000000000250940000521a00003115e0000000019d9bce9ce929905b000004ad6000000000000000000000d36200003cc974857707102161c29484a081a9000014241c356534b80002c750000081510000007c40000000078e600001c3de837c00000000000000000120f3c0486180000000000000000000000000000001c93600004082c000188f422fc000000000404d000000000107000004229420df8d02000032fa800021282000000000000207220000337900003c83422790000000014d2c0000301dc836203b5a8a772d400ca28d0e0000c11f2812c00000000000069663c24aa158b4788000308500000829a800020b2e488672a569e88c3f20000f423800024e44e4070000504cd00ff65f22428794b40000229c222a90aac000185d9c220b03a004d20000321981d1000004300000068e36476400000000000019218000061b188c7781cac64e0000000014fc00423000049c304f3166eab249e027510b60000000072028000086be3262800000000e34e000069a7b40030138726b000034fc383a00000587700e82e8e200000162d0a7c000042c260bd6471588a500001917400004301815280002c316c18d32a3693d7c99e0000000078f68cfd202c100000000000016920000000000000008b0000000002c28a000024750825c06fea720000000000000000004080800000000000000004203c000000000000000000001e05000000000000000000000000000000000000000586bc00000000b0948000101260000000000003857a0000b08d000000000242600006857c0001886b0000000030d4400001042000000001c88c0000000000001c23c23ac80000000121950000000030b00000000003997c00000000000000000000000000000082440001a380c378014c80001229dd3a18000248740000000050fb10ea6c734b472e9ec00000000000000000000000000e47b00002862fa2882257800000001446a000011537 else 0x20b8c0000000000000000128aab492800000001a26f0000420f80001c8b80000105b10a24000023468077400000000202e000000000000000000000251b9037000000000000000000205038e04000000000000000000000a893925769caa074f04b90000000024b5c000000000000103700000c426392f0000183f2000010c280000000000004a00192540000033e88ac88cde2011d06fa19ea8b606096c16382465cc2e048bc08600001c114871e12a1290a641a400009242a8d1d50c103d45444a8fcd86df21b3e15d30dd00001062a20cdfa4f442adc08161c4d1f02c3f065c700005806c81f40000000078a52c2d783a951b96235482ab06192053b947800000000000000002117e8278000000000000080fe20521870350dfe0c4b1d6f01600000000000004a4dc8e72000044a499a4800000000538350fae9074c6dd0000000028197242b0000285b7d20c0000302db20100000c8b1a47ff0be249452186d467d999c0000606b0000084b2043800000000097ee4d4c000000001224800000000000000000000140be000008ed9c4ee842c000000000000163cd8233b96cec9560585e41b21ebc0000000000000000203f40000000049b1f42c8e1ea8266800000001c816d3fe80003083286f320f0800000001e23774568000306760000000000000000000bd00000000000000000000040722923c00000000192540000000021ec4057000000000000029522434da4ff0000000000001c633f2b3ca22e88e5223d000000002c45a000092d7800000001837dd181f1d24ce3ea1024139c1e400000000000000000000006621701700000cd742724000021cb8000148b9113ab859c0001c23000005166c047f432d7416a9d474d4fc27e316cf1ab2cde903c1831290384cb4262da13c7800000000000074318209e84b282920000212c000000000c28c000000001a04ac1829a53400000000000000001477200000000000000000000081da000034b2a0000442680000000124fb744d81986c61c00000000612870019418e522f8938c00012639b0ae8000000000000d2228000048b20000000038a280000c6660000000000000000060f18000000000000000000002ced787a38227e10c80000000000001023400000000000000003073200009109800000001e689b3e8f014c000002b40000000000a0a000043674a3ce8e4a236e000040d5c00000000000041cad850025c0829b61818cfe20000000070df810074103000020cd34c94e10d73e5917c00001e13000000000000000000000049d43c57e24dca44a000000000a09cc0ec8000000000000f49838ac78cb8e605d218d17bb4892218430e7d00e880c7c00513cd800000001e4a8a3f10000000000000f39d80000000006a333e0c022287992108a0af28fec000000007)) else (if j<9 then 0xe448d4f09ba0000128ac9f7c48d7a1f1000000003042e61090000199d112300000137fc9139d20345ba312e2948bc79244f6f3c5823cb4c0800000000000000000242d00000000188d9835e0000000018c2a0000833f51f18000000000000000000000000061dd000034fb000000000000038cac4312b0f37931fc9488451611b51625096e000064290000000000000000000003c164a8f0e129c0226816800000000281e400004042045300000000000000000000000000000000000000000012210000000002503a0000000069ee58eba0000000000000000000000348000000000000000000000000000000d496000000000062eb1d728eb000000000b27360df34fdc2506130f59d204e396543e16ea1f7002fd257f0000000034fdac7ef000000000ccda84650000000038709c67b00000000000008161000000003c5bc0000000070374000000008064800010e1e44470000000000000000000000891800000000d027800000000000042b2000034e620000f2ccd069e86f6000000000000105956778000009920820000000000524c80f66623223ba5a4458f180000000018ac0000120c6000039c580000000000000848c000000000000209680001c54f00001a3680000000050da618a40000000032da480a00000811b00000000000000000426980000000022870000000000000000083b8d80e00001488300000000000004067000000000000145fca12b00cfe0a1a0000926f90bc4000000005238d8640097c694f9147286240000000000000000309d00000533e488b00000633e000000000000000000000617df49c80000000060dd40001827a000061ae40000000000000000389eec76eb388d8193d0f786d2b2f4000000000434d81af80002480144860000715cc00000000000000000000004250000000000000000000007235c0000000000000000000000000000000000000000000000000000000000000000000000000000849e000020e640000323b00000c86ce0cfd112e99300001803d0000192b40001841300002973a8c01448a11b3800014e0800000000224880001a9480000000000000000000002934649864713000000000000145d20000000000000e2a332ba21e000000000060b400000000085cf1448302400000c6cc0000501a9427200008028800028f9a6247004048f8dcfd861b2931e09b8000000000a11200000000084ba407b80002115de51b000000001815720200000201a4849e000000000000000000000000051b930e3b26eb0000000000000000000000000146c9a5d3000059978000100f811e700003d02f40d000000000283fe0000610cc853c000000009096800000001611f0000118938d3e0000000000000411c0000526c00001424fe6e3c11980000000108550000000000000000000007998c0 else (if j<10 then 0xe88f913c8898c40000000003edf1fa800000000a37769698000145ec000029e2bcf13e65900005885800000000000000002c70c0000000060598000000000000408b800006811200d20708000166fb00000000110be0000e3d5800004780e2a6619ed0cc800004923000058604837b8685c19842380000000000000081940000000000000000101c7821d00003131a0ef40000f2f151424000000000000210500000000001b68073400000000335e199545142e81e0000619acd080447fc360000034481425e000000001c905e91000007a27c0001c11700000000245ac0000925f80001115766cb0000598b284c200003338800034322000000000000000008915000070bb591538182104d0000000000000e04c0000000008935000038f7cc8ee0000114ff1d2c0000a6ae000078f42d16ec8b50000281ba032782a4c1c161ef944d0000012be8000106a000004248000000000c38b00000000000000000428e8099c40ee45814073000000000000091f8ea0ec000005c800000000192a2000000000000000000000000068cd80000000000000000000006688a0f60000187e183cf000070cb9092e00000000000030da00000a4828000000000000b36880000000105dd0000591d6416a000083b60000291860000d3d262499002704fe000028c78000083be60eba88200000000000000000000000000000000002d20043e1405e3898800000000b16700002ca800000226c800000001417233ad80000000045a5000071310000124400000000030bca45aa00000802c0001c6f64348800000000835d00000000000000000000071e1400000000843700000000180780000000008e6a0000000019ce0cfb348ce0000000000001a7a6110300000000085dbc2a3a83a4000000000000422f800000000f328e1f28000000000000103930470000000000000000000000000000000000000000000518440000063d000020bcf0b9800000000505d18e06c69b0000000000000000071c1800000000e8df00000000000000000000000000000106f7000021a568ad000009324a184183560000a1c600000001e000010fd80000000000000000103040000000000006a060000000000000000004bfc00000000000000000c6d7000000000000000000000000000000011413bb000020f3d234961fa80003912c6788e06d000000001026b922100000000000000000000020fba0000000038ba800000000000018f2c000103230000000000000000000000000380e024b2000000000000100a90000486c0000062df1059d11c000000000000021d0000000000f04909ac00001a04e03633944c000044b4000000000000000000000000000000621b000050ef34db2000071a5b12680000000061958000000000708628b41be8073a00009428800000001213f51 else 0x10d540652f3e96a3a000000000000000001c04c000000005146411acc6af00000000182f8000021aa000000000476000000000000000000529ca99cc0000e5bd0000215dc00000755b12ac8d02473c0000000020800000049070000511e8000000001172b96e000016154d2f5621e4000000000000000028cedc2dc000050b0c00000000000058d6b5274a61a0000000000001613b00005174400000000621cd8b5000000000420080000000043a6428091996c8c0e5fa947600001500b6875000000f4c000026c50000000010c2781caf43400000000000000000000001044c877b2983805800000000000079c540001217102bc8000040c3004c00001180fc5202244000000000000000000000000000001a29100000000000000000b259a010c0000000000000000000000000000000001c89800000000696c400014657542400002cbcf4832000030e8f0e))))
def g63D10 (j : Nat) : Nat := 0x4092c71102542f92871d02542c715024a1f92c6407e492c540750b245407e4b5091901cb2442d0e4928718b4091c42d940a1c91902475b92c64091d12d4e474091d62d4e474091d1e4b18b4092875b91cb40944714b40958714b4094792871cb40758914b407e512462d01f958918b4074491491d0e4b1491d42d01491f92d44062472d010b27940a1c62c940710b6492874062c725010b1f940914b1d02442c91f945018b24759014b247416e462c91d1405aed51a914f89a92c24346887d082103f6798e71b6342624bb96529a4ec931111fe3b46d8c616e288498930fc1383785d09c0e413812000ffa1ff90ffa87fc43ffa17f90bfa85fc42ff997f8cbfa65fc32ffa0ff907fa83fc41ff98ff8c7fa63fc31ff90ff887fa43fc21ffa07f903fa81fc40ff987f8c3fa61fc30ff907f883fa41fc20ff887f843fa21fc10
def g63H10 (j : Nat) : Nat := (if j<4 then (if j<2 then (if j<1 then 0xa9e74400000000000000000000000000000000000000000000000000000000028b9394e0000000000000000001c21c00000000000000000000000000000000078fb30d42540000000000000000000000000000003c0f00000000000000000000000000000000000001a870000000082040001d08000084ee00000000000000000005078000000000000000000000000000000000000065b505d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069ab00000000c14800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cfcb03330ae0000000000000000000000000082b389b00000000000000000000000000000000000000000000000000000b2dc00000000000000000038b1ea220000000000051cc00000002c5e80000000000000020480000000000000000000000000040c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115b33400000000000000000000000000000000000000000000000000000000000000000000000000000000006850538e00000000000000000000002a230000000000000000000000000000000000000000000000001a8ac00000000000853400009b90000e3640000000000144e4000000062a200000000000025200000000000131400000000000000000000000000000000000000000000000000007018000000000000000000000000000000000000000000000000000000000000832200000000000000146700000000000000c00000000000000000000000000000000000000000000000000000000000000007a5a000042fc000000000000000000103d000062800000000227424900000000000000014998000825400000000000b237c1380000000000000004750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4c54358000000000000000000000064a0000208780000000000000000000000000106d0000b0140000d348000000000000000000103800014468000000164500000000f3f4000000000000000000000000000000c21000000000000000000000000001014c000000000000000000000000000000000000000000000000000051c200000000000000000000000000000000000000000000000000000000000124300006964000000000000000000004400000000000000000000000000000000000000000000000000000000000020ea000000000000103a10400088c04004145000800110246e0400500840e234104000100010058 else 0x119f000000000000000000167980000000000000000000000b448000000000000001e0c800000000000000209f0000000000000000000000000000000000247000000000000000000000000000000188dc00050820000000189c0000000000000ff0000000184a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028058000148908480000000241800000000000000000034e780000000000000000000001e81c00000000000000000000000000000000058cf00000000000000000000001c56800030940000000000000000003836c13b00000002d1980000000000389580000000000282a0000c3c200038070000000000000000a4a0000000000009998008000000000000001a1a400000000000000000000000000000000000000000000000000000000229800000000000000000000000000000000000000000843ac7ac92c0001e5d800000000000000000000000001a2f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000450400019d00000000000000000001831000000000001207c000000000000000000000000000000000000000000000000000060340000000000033a4000000000000000000243080000000000112a311100000000000000000000000cb00075000000000000000000000000000000000000000000000000108d000018830000000000060930000a9a28078000000000000000000000000000000000000000034e18000000000000000000000000000000000925c452c00000005114000000000003298000000000000000000000000000001010ac4378b5000000000000000000141040000000000000000000000000000000000000000182c80f68000000000000000000d43a0000000000000000000000000000000000000000000000002c18800003360000000707e0000000000009830000000000000000000000000000000000000000000000001a0400000000000000000000000000000000000000000000000000000000000000000000000000028fe00000000000000000000000000000020be000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a6b00000003c4e89190000000000000000000000000000000000e11c00000000000000112c513000000000000000000000000000000000000000000000000000003455800000000000861000000000000000287a000000000000000000000000000000000000020f980000001a3e00000000d03647ca853ca5f000000000000000000000000000000000000000000000d46c826f42d8000000000000000000000000038028000000) else (if j<3 then 0x426000000000000000060d800000000000e3760000000000000000428000000000000002c8fd21781d000004eb00000001a83800000000001c9640000000000000000000000e4f4a48c00000000000000000000000000000000000000000000000000000000000000000000000279792d80000000000000000000000000000000000000000000000000001a5ac0000000000000000000000000000000005a61000086c94dbc8d50001a64000000000000000152780000000000000000000000856800000000000000000000000000000000000000001698c00048d7000000000000000000062255288a5371d20000000000000000000000222e106f62a7900000000000000000000000000000000000000000000000190700000000000000000000000000000000000000000000000000000000000000000000000690b000000000000000000000000000000000000018000000000000000000000000000024938000645800000000000000000000000000d2880001d1e8000000141140000000000000000000000000000028c58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f48226ce0ec0000000000000000000000000000000000000069c400000000000000000000000000000000000000000000000000000001820400000000001050000079cb0000000000000000000635000000000001449400000000001a34c000000000000000000000000000000000080101340000000000000000003ccb00000000000000000000000000000000000000000000000000000000000058ca000000000000000000000000000000000148280000000000000000000000000123c800000000000000000039da000000000000000000000000000000000000000000000000000000000000000000028f808940000000000000000001624112400000000a5e813c0000000000000000000e1900000000000000000000000000000018908000000000010284000000090e5e5b00000000000000000000000000000024dd0000000000000000000221a0000000000021680000000000000000000000000000000000000000022f60000000000000000000c130000000185e78e980000000000000000000000a2a000000000000a2d80000000000187930cb80000000000000000000000a23c0000000000000000004a0d000000030778000000000004b78000000000000000000000000018da800000000002cd04a21407400018798000000000000000000000000000000000000000000000000000000000005849000000020de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008342000000 else 0x257000000000000000000000000001257f0e20000000000000000000000000020e70000c22c68b40000000000000000000000f3d8000000000000000000000000000000000000000007300000000000000000000000000000000000000000000000000000000000001e7b80000000000000000000205000000000000000000100340000000000148c80000000604800000000000000000000000000000000000000000000000000000000000000008758000000000000000000000000000000000000000000000000000000005180000000000000000000000000000000000000000000000000000000000000000000000014688000331e000000000000000c32400000000000000000031820000000000000000000000000078b900000000000000000000000000000000000003445800072f0000000000000000000000000000000000000000000000000000068270000000000000000000000000000000000000302f8000000000000000000000000000000000000000000000000c186000000000000000000000051b0000000000000000000000000000000834c0000000000000000000000000000000000000000000000000000000000000000000000000012973c8000000000000000000000000000000000000000000000068f600000000000000000000000000000080e60001d048000000000000000000c14600000000000000000034cf0000000085d400000000000000000000000000000000000000000000193258a241b00003c3e186000000001104787104a529cc00000000000000000011de3350000000000000000000000000000000000000000000000000000000000000000000000000000000000022290000000000000000000000000000000000000388080000000000000000000001c5a0000000083118974000000000000000000000000000000000000000000000000000062e667360b519f532900000000000000000000000102dd3b20000000000000000001452800023fa20fc00000000000000000010b8000000000001a260000e0bc00000000000000000000000000000000011aaf1820001c1c80000000000000000000000000000000004363048b8eb8149000000000000000000066300005147000000000000000000000000000000000000000003255000000000000000000000000000000b3ec000000000000001c7c4000284f000000000000000d1cc00000000000000000000000000242c67000000000000000000000a2a000000000000000000000000000000000000000000000000000000000000000000000000000000000014c4800000000002c2c800000000000000000000000000000000000000000000718e63d40000000000000000000000000000000002ca5000000)) else (if j<6 then (if j<5 then 0xb43200000000000000066bb132c1bf80ccc78d0ce800000000000489da4c00000000000395d000000000000000000000000000000000000000000000000000000000000f2bc0000000000000000000000000000000000000000000000000000683be43c00000000000b3d200039058000000006bc0000000000000000000000a35a0000000000000000000000425e0000000000000000000000000000000001a32c000000000000000000000000000000000000000000000000423e0000000000000000000000000000000001012c000000000000002c2b00000000000182e7011b1ddc3f000070b0f3e8000000070de000000000000000000000000000000000000000000000000000000000000000000000000000000107ed4a358f0000000000000000000000039200000000000000000000b264000000000000000000000061810000e7140000000000000000000000d07000000000000000000000000000000000000000000000000000000000000000000000000000027dc00078db0000000140980000000000000030df12ac21e74b8800091a40000000785ae08dc650c1ae828a3de000000000000001c85400000000000000000000000000000000040cd50bc0000000611830a200000000000000029980007802000000015128000000103b4000000000000003917800000002160000000022860000000000000000000137aa75000166574be800000000000000000000000000000299300000000000000024ec000000000000000000000000009206000000000000000086000000000000000000000000000018fc2ec0b300000002044000000000000000000000004130000000000000000000000000000000000000000000000000000000000002cf020b1000000000000000d13e0924000000000000000000000000000000000213f40c800014bf0000000000000004177b3c400000000000000000000000000000122b01258000b1fa000000000000000000000000000000000000000000000a9a80000000000000000000000000000000000000000000000000000000000540003007000000000000000104600000000000000000000000000e0e000000000000000000024e4c17000000000000094f0000000000000000000000000041a90000a0240000000000000000000000000000020e50000000000000000000000000030570000000000008718000434800000000000000000000000000000000000000000000100840000000000000000005085000000000000000c03200000000000000000000000000000000000000000000000021020000000000030e1723b000000000000000000000000000000000000000 else 0x409700000000000000000018260ce88000a0f000000000000000000000000000000000000000000434e00000000000000000000000000d21200000c900000001e4480000000000000000000000000000000000000000000000000000000000000000000000000000000000b18e0000000497c000081004110957000143b00000000000160b80001a350000e2640000000b36c0000000000000000000000000014dc000183f8000000000000000000000000000000000000120b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030e0800000000000000000000000000000597f0000000000000000000000000000000000000000058cc0000000000000000000000000000000000000000051660001200c00000000000000000000000000000000000000001e7ac00000000000000000000000000000000000009040000000000000000000000000000000000000000000000000000000000001a8440000000549c0000000124600000000000000000000001cb380000000000000000000000e84fd3909650000000000000000000000288f0000b27a00000000000f31a0000000000000000001136800000000000000000000008882d380000000000000000000000000000005120000000000000000c2b00000000000000000000000288e91ce0000000000000000000000000000000000000000000000000000000044060000000000000000001cc30000b2a6000000000000000000000000000001e340000000000000000000000000000000000000000000001037800000000000000012f000000000000228000000000000000000000000005227000000000000000000063dc00000000000000000000000000861d8788000000000000000000000000038c28936220c00000000000640c000000000000000000283100007436c1b800050a400000000caa0000000000000000000628a000000000000000442000000000000000000000000000000000000000000e7740000000000000000000000c462000000000000001c4dc00000000000000000000000000847609a80000000000000000000000000388e0000000000000000000000000000000000000000000000000c03a000044e313c60ee00000000000000000000000000000000000000000000160f800000000000000310a0000418a0003021800000000002433800000000000c3b69740000000000000e20000000303d8000000000000000000724c29580007905000000000000000000000000000000000000000000000000000000000000000000000000000000062440002a570000000000021620000000000000000000000000000000000000000000000) else (if j<7 then 0x1213400000000000a1f6cd100000000000000000000000000300b000093aa000300a000000000000000789e000000000000000000000030da00000000000000000000000e91400000000000000000000000000276c00000000000000307faa39643e0003012f83c0000000000000000000000000000000000000000001dc00000000000000000000001ca968ce000000024b08000000000000000000000000000000000000000000000000000000000000000000000024c20000000000000000000000000000000000000000000000000f38c000000000000001a2a80000000000000000000000000000000000000000000000000000000000000000000000000000000000212b03700728000000000000000000000000024aa80000000000000000000000000241b0000000064d20d180000000000000000000000a2480000000000000000000000000000000000000000000000003a430000000000000000000000000000000000000000000000000000000000000000000000000002474000000000f90001899c00011bd000000000000000e3900000000586b000000000000000000120480007055901000000000000000080d04df60440000000000000000000c3f800000000000814a0b480000000e6600000000000000000000000000067fc000000053ce000000000000000000000000000000000000000000000000000000000001a80692381310000000000021e811e8000188d00000000000000040fa000000000000000000000000000904000000000000000000000000000000000000000000000000000000000000000000000000000000000a800000000001c2580000000000000000000000000000000000000000000000000000000000000000000515e000000000000000000000000000000000000038170001c0300000000b1c8000000000000000000000000000000a6b00000000b3f000000004117800c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a69400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1d00000000000000000000000000000000000000000000000000000747800000000000a0caa4840000000000000024158000000000000000000a1ba0000000015b0000000000000003175e6e00000000518c00000000000000000000000000116e0000000112d00000000000000011180002ca1000000000000000000000000000000000000000000000000000000000000000000000002cef80000000000000000000000480811f80000000c86800000000000293400000000000000000000000000000000060e000d00000000000000000000 else 0x1d3a0000000000000000000)))
def g63D11 (j : Nat) : Nat := 0x1907f
def g63H11 (j : Nat) : Nat := 0x5a10000000000052e0000000000029400000001e9c47000000e42c9000000a8c000000000000390600000000389000000c58000000000000000000000000000000000003320580000090000000000000000000000000000e00000000000000f1e0000000000145000000d18000000000000000041d00126c09800000003d000000005400000001c6800084000001c0c8243003648800511c14530007440000032400000000000000000000000000000008a00000181800000000000000000000021f0000008f000000000000000000000000000000000000000000000000000000000050d0
def g63L : Nat → Packing
  | 5 => (22,6,5,0,0,0,0,g63D5)
  | 6 => (299,5,5,0,0,10,0,g63D6)
  | 7 => (1551,4,5,0,0,16,0,g63D7)
  | 8 => (2386,3,5,0,0,17,0,g63D8)
  | 9 => (635,2,5,0,0,16,0,g63D9)
  | 10 => (40,1,5,0,0,11,0,g63D10)
  | 11 => (1,0,5,0,0,0,0,g63D11)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 4 73 3 10 5 1 g63H6
  | 7 => lookupWord 59 1203 3 14 9 1 g63H7
  | 8 => lookupWord 310 3109 6 16 11 1 g63H8
  | 9 => lookupWord 477 4779 7 17 12 1 g63H9
  | 10 => lookupWord 127 3817 2 15 10 1 g63H10
  | 11 => lookupWord 8 167 2 11 6 1 g63H11
  | _ => fun _ => none
def g63 : Forest := ⟨63,11,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 22=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 22=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 15=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_15 : block g63 6 15 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_63 : block g63 6 63 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_111 : block g63 6 111 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_159 : block g63 6 159 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_207 : block g63 6 207 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_255 : block g63 6 255 44=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 299=true := (@block_merge g63 6 0 111 188 (@block_merge g63 6 0 15 96 g63P6_0 (@block_merge g63 6 15 48 48 g63P6_15 g63P6_63)) (@block_merge g63 6 111 96 92 (@block_merge g63 6 111 48 48 g63P6_111 g63P6_159) (@block_merge g63 6 207 48 44 g63P6_207 g63P6_255)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_48 : block g63 7 48 25=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_73 : block g63 7 73 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_121 : block g63 7 121 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_169 : block g63 7 169 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_217 : block g63 7 217 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_265 : block g63 7 265 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_313 : block g63 7 313 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_361 : block g63 7 361 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_409 : block g63 7 409 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_457 : block g63 7 457 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_505 : block g63 7 505 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_553 : block g63 7 553 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_601 : block g63 7 601 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_649 : block g63 7 649 7=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_656 : block g63 7 656 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_704 : block g63 7 704 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_752 : block g63 7 752 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_800 : block g63 7 800 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_848 : block g63 7 848 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_896 : block g63 7 896 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_944 : block g63 7 944 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_992 : block g63 7 992 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1040 : block g63 7 1040 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1088 : block g63 7 1088 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1136 : block g63 7 1136 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1184 : block g63 7 1184 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1232 : block g63 7 1232 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1280 : block g63 7 1280 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1328 : block g63 7 1328 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1376 : block g63 7 1376 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1424 : block g63 7 1424 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1472 : block g63 7 1472 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1520 : block g63 7 1520 31=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 1551=true := (@block_merge g63 7 0 752 799 (@block_merge g63 7 0 361 391 (@block_merge g63 7 0 169 192 (@block_merge g63 7 0 73 96 (@block_merge g63 7 0 48 25 g63P7_0 g63P7_48) (@block_merge g63 7 73 48 48 g63P7_73 g63P7_121)) (@block_merge g63 7 169 96 96 (@block_merge g63 7 169 48 48 g63P7_169 g63P7_217) (@block_merge g63 7 265 48 48 g63P7_265 g63P7_313))) (@block_merge g63 7 361 192 199 (@block_merge g63 7 361 96 96 (@block_merge g63 7 361 48 48 g63P7_361 g63P7_409) (@block_merge g63 7 457 48 48 g63P7_457 g63P7_505)) (@block_merge g63 7 553 96 103 (@block_merge g63 7 553 48 48 g63P7_553 g63P7_601) (@block_merge g63 7 649 7 96 g63P7_649 (@block_merge g63 7 656 48 48 g63P7_656 g63P7_704))))) (@block_merge g63 7 752 384 415 (@block_merge g63 7 752 192 192 (@block_merge g63 7 752 96 96 (@block_merge g63 7 752 48 48 g63P7_752 g63P7_800) (@block_merge g63 7 848 48 48 g63P7_848 g63P7_896)) (@block_merge g63 7 944 96 96 (@block_merge g63 7 944 48 48 g63P7_944 g63P7_992) (@block_merge g63 7 1040 48 48 g63P7_1040 g63P7_1088))) (@block_merge g63 7 1136 192 223 (@block_merge g63 7 1136 96 96 (@block_merge g63 7 1136 48 48 g63P7_1136 g63P7_1184) (@block_merge g63 7 1232 48 48 g63P7_1232 g63P7_1280)) (@block_merge g63 7 1328 96 127 (@block_merge g63 7 1328 48 48 g63P7_1328 g63P7_1376) (@block_merge g63 7 1424 48 79 g63P7_1424 (@block_merge g63 7 1472 48 31 g63P7_1472 g63P7_1520))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 12=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_12 : block g63 8 12 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_60 : block g63 8 60 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_108 : block g63 8 108 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_156 : block g63 8 156 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_204 : block g63 8 204 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_252 : block g63 8 252 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_300 : block g63 8 300 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_348 : block g63 8 348 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_396 : block g63 8 396 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_444 : block g63 8 444 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_492 : block g63 8 492 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_540 : block g63 8 540 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_588 : block g63 8 588 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_636 : block g63 8 636 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_684 : block g63 8 684 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_732 : block g63 8 732 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_780 : block g63 8 780 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_828 : block g63 8 828 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_876 : block g63 8 876 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_924 : block g63 8 924 30=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_954 : block g63 8 954 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1002 : block g63 8 1002 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1050 : block g63 8 1050 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1098 : block g63 8 1098 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1146 : block g63 8 1146 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1194 : block g63 8 1194 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1242 : block g63 8 1242 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1290 : block g63 8 1290 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1338 : block g63 8 1338 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1386 : block g63 8 1386 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1434 : block g63 8 1434 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1482 : block g63 8 1482 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1530 : block g63 8 1530 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1578 : block g63 8 1578 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1626 : block g63 8 1626 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1674 : block g63 8 1674 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1722 : block g63 8 1722 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1770 : block g63 8 1770 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1818 : block g63 8 1818 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1866 : block g63 8 1866 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1914 : block g63 8 1914 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1962 : block g63 8 1962 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2010 : block g63 8 2010 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2058 : block g63 8 2058 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2106 : block g63 8 2106 35=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2141 : block g63 8 2141 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2189 : block g63 8 2189 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2237 : block g63 8 2237 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2285 : block g63 8 2285 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2333 : block g63 8 2333 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_2381 : block g63 8 2381 5=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 2386=true := (@block_merge g63 8 0 1194 1192 (@block_merge g63 8 0 588 606 (@block_merge g63 8 0 252 336 (@block_merge g63 8 0 108 144 (@block_merge g63 8 0 12 96 g63P8_0 (@block_merge g63 8 12 48 48 g63P8_12 g63P8_60)) (@block_merge g63 8 108 48 96 g63P8_108 (@block_merge g63 8 156 48 48 g63P8_156 g63P8_204))) (@block_merge g63 8 252 144 192 (@block_merge g63 8 252 48 96 g63P8_252 (@block_merge g63 8 300 48 48 g63P8_300 g63P8_348)) (@block_merge g63 8 396 96 96 (@block_merge g63 8 396 48 48 g63P8_396 g63P8_444) (@block_merge g63 8 492 48 48 g63P8_492 g63P8_540)))) (@block_merge g63 8 588 288 318 (@block_merge g63 8 588 144 144 (@block_merge g63 8 588 48 96 g63P8_588 (@block_merge g63 8 636 48 48 g63P8_636 g63P8_684)) (@block_merge g63 8 732 48 96 g63P8_732 (@block_merge g63 8 780 48 48 g63P8_780 g63P8_828))) (@block_merge g63 8 876 126 192 (@block_merge g63 8 876 48 78 g63P8_876 (@block_merge g63 8 924 30 48 g63P8_924 g63P8_954)) (@block_merge g63 8 1002 96 96 (@block_merge g63 8 1002 48 48 g63P8_1002 g63P8_1050) (@block_merge g63 8 1098 48 48 g63P8_1098 g63P8_1146))))) (@block_merge g63 8 1194 624 568 (@block_merge g63 8 1194 288 336 (@block_merge g63 8 1194 144 144 (@block_merge g63 8 1194 48 96 g63P8_1194 (@block_merge g63 8 1242 48 48 g63P8_1242 g63P8_1290)) (@block_merge g63 8 1338 48 96 g63P8_1338 (@block_merge g63 8 1386 48 48 g63P8_1386 g63P8_1434))) (@block_merge g63 8 1482 144 192 (@block_merge g63 8 1482 48 96 g63P8_1482 (@block_merge g63 8 1530 48 48 g63P8_1530 g63P8_1578)) (@block_merge g63 8 1626 96 96 (@block_merge g63 8 1626 48 48 g63P8_1626 g63P8_1674) (@block_merge g63 8 1722 48 48 g63P8_1722 g63P8_1770)))) (@block_merge g63 8 1818 288 280 (@block_merge g63 8 1818 144 144 (@block_merge g63 8 1818 48 96 g63P8_1818 (@block_merge g63 8 1866 48 48 g63P8_1866 g63P8_1914)) (@block_merge g63 8 1962 48 96 g63P8_1962 (@block_merge g63 8 2010 48 48 g63P8_2010 g63P8_2058))) (@block_merge g63 8 2106 131 149 (@block_merge g63 8 2106 35 96 g63P8_2106 (@block_merge g63 8 2141 48 48 g63P8_2141 g63P8_2189)) (@block_merge g63 8 2237 96 53 (@block_merge g63 8 2237 48 48 g63P8_2237 g63P8_2285) (@block_merge g63 8 2333 48 5 g63P8_2333 g63P8_2381))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_13 : block g63 9 13 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_61 : block g63 9 61 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_109 : block g63 9 109 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_157 : block g63 9 157 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_205 : block g63 9 205 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_207 : block g63 9 207 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_255 : block g63 9 255 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_303 : block g63 9 303 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_351 : block g63 9 351 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_399 : block g63 9 399 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_447 : block g63 9 447 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_495 : block g63 9 495 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_543 : block g63 9 543 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_591 : block g63 9 591 44=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 635=true := (@block_merge g63 9 0 255 380 (@block_merge g63 9 0 109 146 (@block_merge g63 9 0 13 96 g63P9_0 (@block_merge g63 9 13 48 48 g63P9_13 g63P9_61)) (@block_merge g63 9 109 96 50 (@block_merge g63 9 109 48 48 g63P9_109 g63P9_157) (@block_merge g63 9 205 2 48 g63P9_205 g63P9_207))) (@block_merge g63 9 255 192 188 (@block_merge g63 9 255 96 96 (@block_merge g63 9 255 48 48 g63P9_255 g63P9_303) (@block_merge g63 9 351 48 48 g63P9_351 g63P9_399)) (@block_merge g63 9 447 96 92 (@block_merge g63 9 447 48 48 g63P9_447 g63P9_495) (@block_merge g63 9 543 48 44 g63P9_543 g63P9_591))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_0 : block g63 10 0 40=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B10 : block g63 10 0 40=true := g63P10_0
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
theorem g63G : graphValid g63 (boundsBefore K65567) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63R : Impossible true graph 11 sixInputs.toFinset := by
  rw [show graph = targetOf g63 by decide +kernel]
  exact root_index (g:=g63) (top:=11) (i:=0) (before_sound K65567 V65567) g63G g63T (by decide) (by decide +kernel)

def flatValue (x : Fin 6 → Bool) : Bool := Nat.testBit (4276808928 * 2 ^ 32 + 4274579456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem flat_correct : ∀ x : Fin 6 → Bool, sixEdge x = flatValue x := by decide +kernel

def monoWitness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩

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

end PEqualNP.Outside.L_meta_90617

open PEqualNP.Outside.L_meta_90617 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_90617 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808928 * 2 ^ 32 + 4274579456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808928 * 2 ^ 32 + 4274579456) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
