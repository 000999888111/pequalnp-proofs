import Mathlib
import PEqualNP.Defs

-- The signed live-wire search, its checker and the input-fixing lift are copied from the merged
-- L_meta_15281 and L_meta_10856 (same repository, Apache-2.0), which follow L_meta_8453 and L_meta_1667.
-- New here: the search tables for this six-input function, the lift and the AND/OR circuit.

namespace PEqualNP.Outside.L_meta_93363.Model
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
theorem getRep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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
        exact Or.inl (getRep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (getRep w i) (getRep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (getRep w i)

-- Remove a last computed signal from a backward derivation. A gate whose value
-- is already available, or is unused by the suffix, needs no entry in the plan.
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

theorem extractPlan {u target} (gs : List Gate) (w : List Sig)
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

theorem bRead (i) (w : List Sig) (j : Nat) :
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
  simp only [bRead]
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

theorem exeBits (gs : List Gate) (i) (w : List Sig)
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
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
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

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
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
  ((n*n % 2305843009213693951)*(n+7)+971*n) % 2305843009213693951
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

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)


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


end PEqualNP.Outside.L_meta_93363.Model

namespace PEqualNP.Outside.L_meta_93363
open PEqualNP.Outside.L_meta_93363.Model
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Atlas := Nat × List Decor × Sig × (Nat → Nat) × (Nat → Nat → Nat) ×
  (Nat → Nat → Nat) × (Nat → Nat → Nat)

def top (g : Atlas) := g.1
def first (g : Atlas) := g.2.1
def target (g : Atlas) := g.2.2.1
def count (g : Atlas) := g.2.2.2.1
def record (g : Atlas) := g.2.2.2.2.1
def tip (g : Atlas) := g.2.2.2.2.2.1
def locate (g : Atlas) := g.2.2.2.2.2.2
def items (g : Atlas) (k i : Nat) : List Decor :=
  let d := top g-k
  let v := record g k i
  selectLive (v >>> (10*d)) (decodeBank d v (first g))
def vals (g : Atlas) (k i : Nat) := (items g k i).map Prod.fst
def roots (g : Atlas) := (first g).map Prod.fst

def SB : Nat := 7

def tips (raw : List Sig) (v : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let b := v % 256
    (b/36,raw.getD (b/6 % 6) zero,raw.getD (b % 6) zero)::tips raw (v >>> 8) n

def deadTest (raw : List Sig) (ws : List Sig) (k hint : Nat) : Bool :=
  let j := min ((hint % 8)-1) 5
  let d := neg (raw.getD j zero)
  let cs := tips raw (hint >>> 6) (hint/8 % 8)
  (makePool true d raw cs).any (fun pool => poolCut true d SB k cs.length pool ws)

def mirrorSteps : List Move := [swapRows 33,swapRows 67]

def variant (g : Atlas) (code : Nat) (ws : List Sig) : List Sig :=
  if code % 2 == 1 && autoOK (target g) mirrorSteps then ws.map (movedWord mirrorSteps.reverse) else ws

theorem variant_ok {g k ws} (h : Impossible true (target g) k (List.toFinset ws)) (code : Nat) :
    Impossible true (target g) k (variant g code ws).toFinset := by
  unfold variant
  split
  next e =>
    simp only [Bool.and_eq_true] at e
    exact rotate_excluded h _ e.2
  next => exact h

def links (g : Atlas) (k tag : Nat) : List (List Sig) :=
  let code := locate g k tag
  let row := code / 2
  if row < count g k then [variant g code (vals g k row)] else []

def checkRow (g : Atlas) (k i : Nat) : Bool :=
  let ws := items g k i
  let vs := ws.map Prod.fst
  let h := tip g k i
  decide vs.Nodup && !vs.contains (target g) &&
    (if h != 0 then deadTest (roots g) vs k h else
      testAll (k,ws.length,ws,preCov true ws,[],links g (k-1)) ws)

def Ready (g : Atlas) (r s : Fin 152 → Row) :=
  properPairs (target g) r s ∧ (∀ a ∈ first g, faithful r s a) ∧
    ∀ k i, i < count g k → tip g k i ≠ 0 →
      Slice true (roots g) (target g) (neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) SB

theorem checked {g : Atlas} {r s} (ready : Ready g r s) (k : Nat)
    (good : ∀ l ≤ k, ∀ i < count g l, checkRow g l i = true) :
    ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have h := good k (by omega) i hi
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at h
    by_cases hn : tip g k i = 0
    · simp only [hn,bne_self_eq_false, Bool.false_eq_true,ite_false] at h
      by_cases hk : k=0
      · subst k
        intro n cap run
        have : n=0 := by omega
        subst n
        have hm : target g ∈ (vals g 0 i).toFinset := run.1 ▸ Finset.mem_singleton_self _
        exact h.1.2 (List.mem_toFinset.mp hm)
      apply node_sound (raw:=roots g) ready.1 _ h.1.1 h.1.2 _ _ h.2
      · intro a ha
        exact decode_faithful _ _ _ _ _ ready.2.1 _ ((selectLive_sub _ _).subset ha)
      · simp
      · intro tag xs hx
        simp only [links] at hx
        split at hx
        next le =>
          obtain rfl := List.mem_singleton.mp hx
          exact variant_ok (ih (k-1) (by omega) (fun l hl => good l (by omega)) _ le) _
        next => simp at hx
    · simp only [bne_iff_ne.mpr hn, ite_true] at h
      have test := h.2
      simp only [deadTest,Option.any_eq_true] at test
      obtain ⟨bank,he,hc⟩ := test
      exact poolCut_sound (ready.2.2 k i hi hn) _ he h.1.1 hc

def segment (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && segment test start n

theorem segmentRange {test start n} (h : segment test start n=true) (i : Nat)
    (lo : start ≤ i) (hi : i<start+n) : test i=true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    simp only [segment,Bool.and_eq_true] at h
    by_cases eq : i=start+n
    · exact eq.symm ▸ h.1
    · exact ih h.2 (lt_of_le_of_ne (Nat.le_of_lt_succ hi) eq)

def blockOK (g : Atlas) (k start n : Nat) := segment (checkRow g k) start n

theorem block_range {g k a n} (h : blockOK g k a n=true) (i : Nat)
    (lo : a ≤ i) (hi : i<a+n) : checkRow g k i=true := segmentRange h i lo hi

def Interval (g : Atlas) (k start n : Nat) := ∀ i : Nat, start ≤ i → i < start+n → checkRow g k i=true
theorem concat {g k a m n} (x : Interval g k a m) (y : Interval g k (a+m) n) :
    Interval g k a (m+n) := by
  intro i lo hi
  by_cases mid : i<a+m
  · exact x i lo mid
  · exact y i (Nat.le_of_not_gt mid) (Nat.add_assoc a m n ▸ hi)

end PEqualNP.Outside.L_meta_93363

namespace PEqualNP.Outside.L_meta_93363
open PEqualNP.Outside.L_meta_93363.Model
def gbK8 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def gbK7 : Nat → Nat
  | 0 => 0x2283c001701679411f022000ac0024a8000000000300080e2c05490013662800186854198c600c7006e500702108074001262000c10010b7fe43fd43fc43ff41fe41fd41fc41ff31fe31fd31fc31fe21fd21fc21ff30fe30fd30fc30ff10fe10fd10fc10
  | _ => 0
def gbK6 : Nat → Nat
  | 0 => 0x861fd510c2faa2187f14430ffa0861fe410c3fa82187f10430ff98861fe310c3bc62187f4c430fe18861dc310c3fe42187f88430fe90861fc210c2fca0187fd0030ff20061fd400c3f880187fcc030ef98061fe300c3f460187f4c030ee98061f9300c3fea9885fd5310ff2a6217e54c43faa9885f55310fe2a6217c54c43fea7885fd4f10ff29e217e53c43faa7885f54f10fe29e217c53c43fe87887f90f10fea1e21fc43c43fea5887f94b10bf29621fd52c42faa5887f14b10be29621ff42c43fc85887f50b10fe21621ff32c43fc65887f4cb10fe19621ff41c43fc83887f50710fe20e21ff31c43fc63887f4c710fe18e21ff21c43fc43887f48710fe10e21ff40c43fc81887f50310fe20621ff30c43fc61887f4c310fe18621ff20c43fea9085fd5210ff2a4217e54843faa9085f55210fe2a4217c54843fea7085fd4e10ff29c217e53843faa7085f54e10fe29c217c53843fe87087f90e10fea1c21fc43843fea5085fd4a10ff294217e52843faa5085f54a10fe29421ff42843fc85087f50a10fe21421ff32843fc65087f4ca10fe194217d51843fe83087dd0610ff20c21fd41843f883087d10610ff98c21f731843fc63087f4c610fe18c21f431843fe43087dc8610ff10c21fd21843f843087d08610bf28421ff40843fc81087f50210fe20421ff30843fc61087f4c210fe18421ff20843fc41087fc4210fb88421fb10843fea8885fd5110dfaa2213f54443fca8885f95110feaa2217d54443f8a8885f15110de2a2213c54443fea6885fd4d10efa9a215f53443fca6885f94d10fea9a217d53443f8a6885f14d10ee29a215c53443fe86887f90d10fea1a21fc43443fea4885fd4910f7a92216f52443fca4885f94910fea92217d52443f8a4885f14910f6292216c52443fe84887f90910fea1221fc42443fe64887f8c910fe99221fc32443fe82887f90510fea0a21fc41443fe62887f8c510fe98a21fc31443fe42887f88510fe90a21fc21443fe80887f90110fea0221fc40443fe60887f8c110fe98221fc30443fe40887f88110fe90221ff10443f620887f84110fb08221ff54042fea8087f95010bf2a021fd54042faa8087f15010be2a021ff53042fea6087f94c10bf29821fd53042faa6087f14c10be29821ff43043fc86087f50c10fe21821ff52042fea4087f94810bf29021fd52042faa4087f14810be29021ff42043fc84087f50810fe21021ff32043fc64087f4c810fe190217e51043fe82087dd0410ff20821fd41043f882087d10410ff98821f731043fc62087f4c410fe18821f431043fe42087dc8410ff10821fd21043f842087d08410bf28021ff40043fc80087f50010fe20021ff30043fc60087f4c010fe18021ff20043fc40087f48010fe10021ff10043ee20087f84010fd08021fd10043ea20087e44010
  | 1 => 0xd500c6faa018ff14031ffaa4437f54887fca910df95221feaa4437d54887f8a910df15221ffa9c437f53887fca710df94e21fea9c437d53887f8a710df14e21ffa1c43fe43887fa8710ff10e21bea9443ff42887fc8510ff50a21fe21443ff32887fc6510ff4ca21fe194437e51887fe8310ff90621fea0c43fc41887fe6310ff8c621fe98c43fc31887fe4310fdc8621ffa8443fe50886fca110ff54221bea8443fc50887fea690dfd4d21ff29a437e53487faa690df54d21fe29a437c53487fc8690ff50d21fe21a43ff41487fc8290ff50521fe20a43ff31487fc6290ff4c521fe18a43fe21487dc4290ffd4121bfa8243fe50487faa090ff14121be28243ff53086fea610ff94c21bf29843fd53086faa610ff14c21be29843fe43087fa8610ff10c21bf28843ff41087fc8210ff50421fe20843ff31087fc6210ff4c421fe18843fe21087ec4210ff48421fa90843e521087fea010ff94021bf28043fd50086faa010ff14021ffaa661fe54cc2fca9987f55330beaa661fc54cc2f8a9987fd0f30ff21e61fd43cc3f887987fd4b30ff296617e52cc3faa5985f54b30fe29661ff42cc3fc85987f50b30fe21661ff32cc3fc65987f4cb30fe19661ff51cc3fca3985f94730fea8e617d51cc3f8a3987fd0730ff20e61fd41cc3f883987fcc730ff18e61fd31cc3f863987fc8730ff10e61fd21cc3f843987fd0330ffaa4617f548c3fca9185f95230feaa4617d548c3f8a9185f54e30ffa1c61df438c3fc87187f50e30fe21c61dc438c3fea5187f94a30bf29461fd528c2faa5187f14a30ffa1461fe428c3fa85187f10a30ff99461fe328c3bc65187f4ca30fe19461dc328c3fea3187f94630bf28c61fd518c2faa3187f14630ffa0c61fe418c3fa83187f10630ff98c61fe318c3bc63187f4c630fe18c61dc318c3fe43187f88630fe90c61fc218c2fca1187fd0230ff20461ff308c3be61187ecc230ffaa2617f544c37ea8984fd5130ff2a2617e544c3faa8985f55130fe2a2617c544c378a8984f15130ffa1a61fe434c3fa86987f10d30ffa92617f524c3dea4985bd4930ff29261fd524c3f8a4985f14930f6292616c524c3fe84987f90930fea1261fc424c3fe64987f8c930fe99261fc324c3fea2985fd4530fba8a6177514c3fca2987f54530fe28a617c514c3e8a2985d14530ffa0a61fe414c3fa82987f10530ff98a61fe314c3fa62987f0c530ff90a61fe214c3fa42987f08530ffa0261fe404c3fa80987fcc130fd98261fe304c3bc60987fd5030bfaa061fe540c2fca8187f55030beaa061fc540c2f8a8185f94c30ffa1861df430c3fc86187f50c30fe21861dc430c3fea4187f94830bf29061fd520c2faa4187f14830ffa1061fe420c3fa84187f10830ff99061fe320c3bc64187f4c830fe19061dc320c3fea2187f94430bf28
  | 2 => 0xffc86a1ef90d43ffa8a877f5150ffca2a1ff54543fe28a877c5150ffea0a1dfd4143ff28287fd5050ff8a0a1df14143bf29887fe4310fbc8621ff50c43eea18879d4310ffea221ff94443bf28887fd5110efaa221ff14443ffa8087fe5010efca021ff54043bea8087fc5010ffea7a0ff94f41bf29e83fd53d06faa7a0ff14f41ffa1e83fe43d07fa87a0ff10f41ffa9683fe52d06fca5a0ff54b41bea9683fc52d07fe65a0ffd4341ff286837e50d07faa1a0df54341fe286837d54907fea720ff94e41bf29c83fd53906faa720ff14e41ffa1c83fe43907fa8720ff10e41ffa9483fe52906fca520ff54a41bea9483fc52907fe6520ff8ca41bf28c83ff419077e8320fdd0641ffa8483fe50906fca120ff54241bea8483fc50907fea6a0dfd4d41ff29a83fd53507f8a6a0df14d41ffa1a83fe43507fa86a0ff10d41ffa92837f52507fca4a0ff54941fe292837c52507fe64a0ff8c941fe99283ff41507ee82a0ff90541df20a83ff50506fea0a0ff94141fea8283fc50506f8a0a0df95041ffa9883fe53106fca620ff54c41bea9883fc53107fe8620ff90c41fea1883fc43107fea420ff94841bf29083fd52106faa420ff14841ff99083fe32107fa6420ff0c841bf28883ff411077e8220ff90441fb20883fd411077a8220fd50441daa0883ff50107fca020df94041fea80837d50107f8a020ffd5331bfaa663fe54cc6fca998ff55331beaa663fc54cc6f8a998ffd0f31ff21e63fd43cc7f88798ffd4b31ff296637e52cc7faa598df54b31fe29663ff42cc7fe6598ff8cb31fe99663fc32cc7fe8398ff90731fea0e63fc41cc7fea198ff94331bf28663fd50cc6faa198ff14331ffaa4637f548c7fca918df95231feaa4637d548c7f8a918df15231bea9c63ff438c7fc8718ff50e31fe21c63ff528c7fca518df94a31fea94637d528c7f8a518ffd0a31ff21463ff328c7fc6518ff4ca31fe194637e518c7fe8318ff90631fea0c63fc418c7fe6318f7cc631fb98c63ff508c7fca118df94231fea84637d508c7f8a118ffd5131bfaa263fe544c6fca898ff55131beaa263fc544c6f8a898ffd0d31ff21a63fd434c7f88698ffd4931bfa9263fe524c7faa498ff14931be29263ff424c7fc8498ff50931ff99263fe324c7fa6498ff0c931ffa0a63fe414c7fa8298ff10531ff98a63f7314c7fc6298f78c531ffa82637f504c7fca098ff54131fe282637c504c7fea818dfd5031ff2a0637e540c7faa818df55031fe2a0637c540c6fca618ffd0c31ff21863fd430c7f88618ffd4831ff290637e520c7faa418df54831fe29063ff420c7fc8418ff50831fe21063ff320c7fc6418ff4c831fe190637e510c7fe8218ff90431fea0863fc410c7fe6218f7cc431ff18863f6310c7fa6218f74c431fa98863d5310c7fea018ff94031bf28063f
  | 3 => 0x1d100164800000000000000000000000000000000000000000002319ed5ecce047800001162ba937000adc005980000000000000000000000c660000000000015400719cb80011c800e5c71000108000002ba000dee0000000000000261aee0009a0b5c2e68400000264000908000000000032483162800354cba000000000000011e572bbc611318000000000035e800000cbb7f80000000000000c3e001add03a5c00000000000000006d51b80000000000000000334001adeaa0000014ac62d96001abc000150000000046f00093400000dfc00000000000002e30000000028914b0000008667f91a00000261c98000b66eade000000000cf800000000000444000007255b4000000015ed7a800264000000008880014d80000000199efa0000022c80000074000000000000000810000009e00007800000000000002f19830000000007a0d50c80013100000178dcec6400000000000a8400643000003418000000038691fad96405280038a000ec02e5ff8b8003610000000006500000000673c6a00000544dd20023c40383eb6ba341a95c0014c2a4000720000005538b2d1800196000000000000000000000152000000250000006862f4000003cc1c4000000000000000000006d460000000000000000000092db06f697d8a4000005b20026c00000083ade800c42f440000000074c0000000000000000000000000000000000016521a0039d80043a000006e829ec540000058d8ac0c800000000000000002d4003b8e880000000000000000000796e6000000000c7c000001980028a73e0000000065b00000000000e4a0000022c142000004a1001394000000019c1ae000c7600000000000000006ed0000000000000197400000000b9c00000516000006d641a0000000004000135001120000801410d0003202001000002420010000340061014134001101006111040430012052030001110111156083007203210410102000a103111000040131048110900120110012711001101000061000010012204010061231005010032013020110000801110900015024010a30056020010200101130605022100000103000011501000200100012711003003002c200100000018000000105520000016001022101a000410201200040200001000100000012000020120201400000200001110001330211100120012015211113010000011000020113002001450001000101110420030310102141020020210000001000000010300300100041010110010000005010020110000301000001040420001203120f0010120100000020000004000001220beaa4877e5390ffe8721f7d0e43ffa9487fe5290efca521ff54a43bea9487fc5290ffea321ff94643bf28c87fd5190efaa321ff14643ffa8487fe5090efca121ff54243bea8487fc509
  | 4 => 0x226a0000000000001e94f1001282f4571afa0021faed20a00000000afe000000000000000004b034001c98000013800000000000000000000bec0000000121da2000000d2d158610009cc00654292d7d2d1446a6000000000000016b0000000000000000000000000ab4880000000000000022f0d200000000000000000000014d80000078c00000597068ca8000f7e4fc18de8000009a4c5dfcc1e0000000000000398000056c660b84a00000140800e000000000025e000668000008feef800213a10bd8000260000000000042b8a800ca400142000000654e100000000000090b3e003206c5000e7b47553000003a15f9c5ee0ccd80000111400000bc340800000b2942a006b321e0000000d33a000000fa000000000005b80000000000036800000000000000001bc3d40000c000000000002b0000000000000000000000000000000000769d28001f0b5400000ad5b9800000811354fd80072e0036100000000087000000002f28003d36180000000000000000000000003f8000c7b4b0002c80000000000c0000000000000000000000000000000019640000000096c00000000000a6000b1c0038de710000024f8000000000024a4c4002ee9e1a3ceac002f446acc000045109a0800000bdcda7150e94cd6c8178000003740000000072704dc50017922750f0000000071a000000000000003b400741000002122e200000000247000000000d9000000000f600038c0062800009c00000000cda7b8008ce00000094e7b45699000a52a96b8000b603cc9548918800318800bf60026d800ce80037ec558f4678885c4000a400038bbb757400498598001d86aa0000000000000000000000001b4f93000000002520000000032700000024f7e232561c3c106b5635204000000000012a9a500000000634cf0258004419640017090300136800435dd9a4c7a5b30004e2c7800000000006300000000026e3f0002b40007fe000000000019f742a63a34728003e1b2b898004dd4920000000000000000000000000001c1d61a940036f4be5db79f1e4ee002f3f18001adb503aa534001e680096c000346a8000916eb694b180000052f0000000000000000000000cae0000000039c002ce1cf000000005ca356ca25f800b10a8c0000024c8f00000000000000000df000000000817bec0000000085000000e660020c96000000000000000002f880026d66800000c48e314f96d2e4f88b1800618088000000000000074000000226800000000600000000000035d4ba00200bda76c00000000000000001bf5bc000000ff000000001dba7c08d5b00080800000000762000003bd000000001780000000000000158c0000000000000000000000000007940000000000057a6bf2400011800000000000000000011b40000000000000
  | 5 => 0xa2800000000000f0397522d0000025b8001b60000014578752a1f000bf00a51380000000000000000000000000014580000011a6e4fc8006093fed200000089000000000001a3b739a6ec8003f6a0c39ad2800000000d38000002980030ba42078006600015f00000000000000000000000000003589b4006d700140400000000001d6a9501600000446001c10000000000006a73f0a816c000000019ca4d95b95e0027a0000000003e800000000000000000034528ec74002afeb484c181e10000009db4e80065bcd800000000000005c10000035c8000000000000000000075b8700000000000b7437c0028a238fdf01000a4450961b02b76002320000000034fab50003bc0022e232d180054f0016c4004c20ee2900000000149c152c00000000000000034000000000b22f01bb0000000040a9fa00000099b9800216000000000000000015d80080800000268d515fa0023f00000000000607166001f24df000598005de0000000043a1adb1c00000000000000000000000001486600135a91000f7000000000000613000006e80000000000000000000000001e30002180012500000000000000000004de000000000005116b400000a3b744000000000034d80000000000000000002280000013ec000000012762f0004a1c0800000000000000c10000030a343b140000000000000000717000cc40061828f2a121800000a980000000000000000001534000873b80000000000000000000000c74000000000000034830cb4aee0000014c400000908ed000000e64000000000a000340800000000000e8000a1819651000002d55bc00064679271d320000059e0000000000090657c002cf000000000000000015e000000000003d83e800000000000002ec80078800000000000000000000000027200069e64c00000000000000000000000065aa97b64006ac000000007372b93ac000007f8f5850000d860000027f00176800000746000000000000000048e00000000000000000000aa00044b58db5000ab4a7000000000b08002580000000010a0000049e000000002fcb360035e6ae00000000000000000bfd73000000000007fc000000000000012c8000007340000041800284800000930005e90000000000000000000000b040000059d0005580028c086000000000000032a800d49088c7df3d18000d772044a000000001b0000000005c600188000000000003d4d1e8c4ce5074b0000f396f000000000000000029dd200000000071d00000000279000002873a21f2454000001000000000079d5ca9800018600000000000ea4005a8d701b4000000019280000000000000000000000000001c800000000000000b4800700c98000001f6002400009dc870000000000023518d0007000b80000000000613000001f3000b32278
  | 6 => 0x72c000000000025a0005c000000000ad24004ab56cdc46c005a0000001e79985f3b04000002f39ac0006eb5e000000004152588b4b50001fc00000001b413848c0000034c000000e70000009b20036e000000000000005cd518000009de000001a200081e4a223000d544103b000f1cb8cbc57c000000002080010325c0000000000000018c00425c35402e80abddee29d252529a2e30bccb9d80004d51900000000000000000000000013b49380012f2b5eee038aed940070e8eee511b892001264001a41e09b0000000013fa9d0000000000000076600000000000001ba800001594000008b96b0000000002f00000000000000000000001af000000000004610000000003a00001400000000000000004e4000181de000001ef581da94b73b000af07dc00381924000004ab49dce0005f60000000000000000000000b909be1de410001e000000000001c4800000000000008e80000000000000000000000000000000000006bdfa00000090000aad55400000a8e0008f32c001ae9f38004f4d328853d0000027e3fa9760000000000000000000000003496a6a22000a0cc90004e800066000f5c00000a81350003a10002440000019e00000000000000002a80006f80049059cf243200000000187800001300c12cb35a574f80b77e055ce1800000000000007b200000000ba713c00000000000000000000000040c3c8001df0000000000000016400000000000550000004760039d00000000000073c840027d2f0000000000002d40000000000173c1f8000000033b80000000000000000000000005d000000000000000000000000009f80000000000000000000000003cb4fc3a8002ce001f1df028cbe160d6e0000000008cb680032f23000071800000adf54008ccfc1cee80000044d1680053c958001490006b00000000022e461ea8fc6a865d99470242000001300000028b9595079d5410008d01040000000000000000a9c001db800860000000eacda5f7330e7781ce6d35c700067db6713d2a2be609b417d7c98700000000000000000db5d000000112c0019a000000000004e93380043d00000000000434d2400579001990948000000011490700194c0007117a001c3000000a700000090b128000006e4318000000000012f1847a6000004546a400027e22d80000004b80009a969800000b1c000b600148e598008d200000341000000005ea0000000000000000000000000000005890001233d000000dc2a60008b7578000000000000000000175400680000000000000002b4001a60927838600000000294668192450001cc0000000000009c1bc0000000000000000000000000000000000010b00185731000000000002b100000000000000c5800000000000000000017d000000c09145850000002fe24000b6c001831f60000
  | 7 => 0x652000005ec3d80000000098e000000009ccd000041b302000000000000000004de22000000000017fc0044c0000005381248114876297400147978009054339a800e10c24002510000010c0002e682d3e800e380738b09c000003348000000000002d0000000000000000000000a39b29d3000a8600000000354000018000000000060d82cdd80033d00122123000000001e8000b71830812ca9c54a80000000000000000001b6db8ee48e4000000000000000000000000000000000000000000000021c000000000006200000000000000000000000973ab4006ded4e1680040f000000004e894f3200000055c7f800000000c82c196800000000000000000830009a501f5f000d90000000000000000044098a658000000018dceb0006d4e3e2f800152001cd8000000012b8000005b8000000000000000000158400000000000000000000000000060a3c800205952555108000000000000057e00000000db000000636678e10109d700000000000000000d8c660000000800025ceb00037c000000d000000000000307e3e7f0000d1676000002ec000000001f5001828000002fc0001e8004700001b80047a2b891800a10000003a700000000000000003948006dcfc80072a000ae800000c33330000002a7a88000008464f80000076a0000061c001036bd000e50002f5800d560000000072c000006bf99a4880049a000001ce800000001f47129d2bcc00296000000001b72e9299610000004ac003c500007f029b2532000001773e2d421521208f1d4000004f00000007ea3eac9bd8000000000033f427bc5818003bab35cd000000000000009c33e000000000f7eae000000000000005fc000000003a40016e800000000000000000e64573c86edfc0000049000000000000000000000001d29a71000188ca52dbcac174000001610802e45d0000000069e0000000000000000000000001688000000017240000000169f0041db22b611d50b62f8fd2980038e94a7507262400000241a7000000000ca0c040000000000000000001a70006e20000111f5a9000000c0526aae4d00056200000000443000323268000000000060b176dd0000008f600000244000000000000000008d0fea6600395bee00000000000001c520c000000001bc800000000000000d86143e13db7c6871c0000000021c8000000000000000000000000000001ab800aa400000000000e421e0001aa0000000000000000000c3d2c5720000016b80008e000df746c090001c000000b6eff66800000000000000000000004b0000000006910000034d000000000000000007c8000422e0024000009e6000003f45d2002eb9526ee000005fe00000026608000000000000000000000000000000000000000000250000a00000053c765cf800000ce8000000000000022800
  | 8 => 0xec4a000001e28d864b688006c6000000000a6a8000000000002f317c0000020a289e44c4c00000000000000000000000000000040591f34c360000000000099ec58b4d88d450080000000000190000000f400000075400000d96d6400000c89cc41c5050000003128dd2f3e4ea34e13000000000000002965f70000000061665e0000027e406002a2800bfa00000143000aa80000000119400000000000000000013d85100000000000000000c90220000000000000050e00000000000000772a2001920000000000000000000000016000572000002d16d0bbc004218240000041c00000000000b1a0000057e88400000000001b268200000000000000000fab3280080c0000000094a638c3dbf001254d1975114002398000000d400000000000003990000017b800001b1ac9cbd00058800000750d9104dd2000000fd0fd2a399cff800a260000049746800000265000000006eb0000016280000000385000000338a4000636001041dfb56000000ba00000000410ac00023000077e00000000c3aab000000000000002f2c02d6800000accb50003af26a9d6551a806663000000000aee2b0000009f000000001c840062d000c3400204b0a6f00000259287d428005d6cdc0052400191b22eb2d422c5c138eb0800070018000be8fe800000dac0000000000000000cd40000000000198d6254900015da6de28c40023700000020c00000000000000005af24c001a9000000000000000002b000000002f6800000000006120000039612d000000000009c71ff2c00041e650000000007a91b000000d1400000000000000008ec00000217805a1cc50d399514c00000000000000004369ec000000000033c8000000021a00000192c00000ab6a9c0015a0015ac200000007cc000000019f80000002c543706617900019c8009220000060600000029000001358000000000012a2940f20000036763800000216d107ac00000000000358000018f40033586dc8c00000000e2000000946000000a3da400000000a8397c00000a1a00000058272df800000000000004f0ac84740063c6cccac003e00014d40000007c000003fbd20abc0001d3dd750004f500000000000b800000042800000000000000000000006f58f91500042200000000c72000000000019ed9100000000000000360002b3800e5a2a0000000000000000000017800000001a8d30000000000000000000004d800d9c00190bc156960000000000000005cb00122c000000ce00000000000000000000000015e80000000000000000000001af1139bc0000000000000000000001f66cc0000024300000128a3e000630ee6a134ab720000000000000000000570002d0b85194000000000004eeec00000000000000000001ca826000001bc00083c164000004052700000000000000000
  | 9 => 0x12780013a00000325bea00000000000000d980042a6e0000000000000000043c22db1577000864006da000000000000011c400124001b3400000ab0a3dd72df67c84000000b86000000004ac00000627000620001e6ab3bd3458ac7ca09000000000001598000000000000000000000000000003083bbd9f91c0000053a2226e0000013100d800cd838400000001bc80007b000000690000000000000000000000000a374dc000f1000000cca22bdfbb80000082a00000000000b400000018e000005c2000002028000001d85c8000006d800000000000000
  | _ => 0
def gbK5 : Nat → Nat
  | 0 => 0xb31042f560cc4109fd96310427d658c410d794e310435d538c410bd98631042fa608c410be582310427f654c4109fd94310427d650c410d794c310435d530c410f54c431042fa600c410be5803104375650c4109d59431042f6640c410bd19031042f6630c410f598c3104377530c410f594c3104375530c410f554c3104355530c410bd98831043f2600c410bd58031043f1600c4109f59721042f565c8410dd59721042f664c8410bd19321042f663c8410bd18f210437752c8410dd54b21042f560c84109fd96210427d6588410db94a210436d5288410bd98621042fa6088410be582210427f65484109fd94210427d6508410db948210436d5208410f948421042fa6008410be580210437565084109d59421042f66408410bd19021042f66308410bd18c21042f66208410f998821043775208410f994821043755208410f954821043655208410fc98021042f56008410fc580210427e64940109f592500427e63940109f58e500427e62940109f58a500427d6194010ddd0650043744194010ddcc650043743194010ddc86500437421940109f597400427f65900109f596400433e5490010cf55240042f66190010bd58640043b441900109fd9540042df6350010b718d40042ef6250010bb18940042f76150010bd185400427f65100109f994400427d65100109f194400433e5410010cf55040042f66110010bd58440043b441100109f597300427f658c0109f596300435e538c010d754e30042f6618c010bd58630043d4318c0109fd9530042bf644c010af19130042ef624c010bb18930042f7614c010bd185300427f650c0109f994300427d650c0109f194300435e530c010d754c30042f6610c010bd58430043d4310c0109f597200427f65880109f596200436e5288010db54a20042f66188010bd58620043e421880109fd9520042bf6448010af19120042df6348010b718d20042f76148010bd185200427e65080109f594200427c6508010bd98420042f56108010f9084200437565c4010bd99310042f464c4010bd98f10042f463c4010bd98b10042f462c4010bd58610043765184010be596100437965840109e59610042f96184010de94610043f25184010fcd0610043f04184010fccc610043f03184010fcc8610043f021840109fd9510042bf6444010af19110042df6344010b718d10042ef6244010bb18910042f76544010ddd9510042776544010edd9110042f66444010bd19110043b46444010ad19110043d76344010bd98d10042f46344010f518d10042d46344010f9d8910042f66244010bd18910043e46244010b918910042f76044010dd94110042fb6544010ded95100427b6544010eed9110043b86444010f6d8d10043d86344010fad8910043e86244010bed8510043f36144010de94510043f25144010
  | 1 => 0x427d6294c109fd91530427c6454c10d7d8d530427f6254c109f189530427f6154c109f58553043746154c109fd81530427d6054c10af99053042bd6414c10d754c53042ee6214c10bb588530427e6414c10cf990530423e6414c109f590530433d6414c108f590530427e6314c10d798c530427e6214c10db988530426e6214c109f588530436d6214c109b588530427e6114c10dd984530427e6014c10de980530427f65d0c109f997430427d65d0c109f197430433e54d0c10cf55343042f661d0c10bd587430427f6590c109f996430427d6590c109f196430435e5390c10d754e43042f66190c10bd586430427f6550c109f995430427d6550c109f195430433e5450c10cf551430435e5350c10d754d43042f76150c10bd18543042fb6050c10be181430427f6510c109f994430427d6510c109f194430439d4310c109f993520427d64d48109f98f520427d63d4810dd987520437a60d48109f596520436f52948109f992520427d64948109f98e520427d63948109fd91520427c64548109fd8d520427c6354810dbd89520427f61548109f58552043746154810af99052042bd6414810b798c52042dd6314810db548520427e6314810d798c520425e63148109f58c520435d63148109758c520427e6114810dd984520427e6014810de980520427f65d08109f997420427d65d08109f197420433e54d0810cf55342042f661d0810bd587420427f65908109f996420427d6590810db94a420436d5290810bd98642042f561908109fd95420427e65508109f595420427c6550810cf951420433d5450810db949420436d5250810bdd8542042f46150810bed8142042f860508109fd94420427e65108109f59442043ad42108109fd97320427e65cc8109f597320427c65cc810d794f320435d53cc810bd98732042f561cc8109fd96320427e658c8109f596320427c658c810db94a320436d528c810bd98632042f5618c8109fd95320427e654c8109f595320427c654c810d794d320435d534c810db949320436d524c810bdd8532042f4614c810bed8132042f8604c8109fd94320427e650c8109f594320427c650c810f34c8320427e64944109f592510427e63944109f58e510427d62944109f59741042f565d0410dd597410437754d0410dd55341042f663d0410bd98b41042f560d04109fd96410427d6590410cf952410433d5490410bd98641042fa6090410be582410427f65504109fd94410427d6510410cf950410433d5410410ed50441042fa6010410be580410437565104109d59441042f66410410ed99041043775410410ed95041043755410410ed55041043355410410bd98c41042f66210410fc98041042f56010410fc580410427d65cc410bd597310437565cc410bd99331042f464cc410ddd4f310437553cc410bd98
  | 2 => 0x52c8510be98321442f960c85109f996214433f5488510cf152214435f5388510d714e214436f5288510db14a214433f5448510cf151214435f5348510d714d214436f5248510db14921442fb6048510be181214427e6508510cfd50214433c5408510d7d4c214435c5308510dbd4821443e521085109f997404433f54d0110cf153404435f53d0110d714f404436f52d0110db14b40442f661d0110bd587404427e6590110cfd52404433c5490110d7d4e404435c5390110dbd4a404436c52901109fd95404427d65501109f195404433f5450110cf15140442df6350110b718d404435f5350110d714d40442ef6250110bb189404436f5250110db14940442f76150110bd185404427e6510110cfd50404433c5410110d7d4c404435c5310110dbd48404436c52101109f997304433f54cc110cf153304435f53cc110d714f304436f52cc110db14b30442f661cc110bd587304427e658c110cfd52304433c548c110d7d4e304435c538c110dbd4a304436c528c1109fd95304427d654c1109f19530442bf644c110af191304433f544c110cf151304435f534c110d714d30442ef624c110bb189304436f524c110db14930442f7614c110bd185304427e650c110cfd50304433c540c110d7d4c304435c530c110dbd48304436c520c1109f997204433f54c8110cf153204435f53c8110d714f204436f52c8110db14b20442f661c8110bd587204433f5488110cf152204435f5388110d714e204436f5288110db14a204427d65481109f19520442df6348110b718d204435f5348110d714d20442f76148110bd185204433f54c4110cf153104435f53c4110d714f104436f52c4110db14b10443bb54c4110ee15310443db53c4110f614f10443eb52c4110fa14b104433f5484110cf152104435f5384110d714e104436f5284110db14a10443b75484110dd95210443745484110ed15210443345484110f5d4e10443765384110dd14e10443d45384110d514e10443e75284110dd94a10443745284110f914a10443645284110fcd42104427e63d50109f58f540427e62d50109f58b540427e61d5010dd987540427e60d5010de983540427d6595010cfd52540427e63950109f58e540427e62950109f58a540433f64550109fd8d540427c63550109fd89540427c62550109fd85540427d6155010dd185540433d5415010b798c54042dd6315010bb98854042ed62150109f990540433e64150109f98c540435e63150109798c540427d6315010d758c540425d63150109f988540436e62150109b988540427d6215010db588540426d62150109f984540437661150109f980540437a60150109f993530427d64d4c109f98b530427d62d4c109f987530437661d4c109f983530437a60d4c109f596530435f5394c109f992530427d6494c109f98a530
  | 3 => 0x910b7d8d52442dc6354910d7d4d524435c53549109fd8d524435f635491097d8d524427c6354910d718d524425c6354910ddd85524427f6054910ded81524427e6514910cfd50524433c5414910d7d4c524435c5314910db548524427e64149109f590524427e63149109f58c524436e62149109f18452442ee6514910db994524426e6514910dbd5052443af5414910cbd50524436e5414910db550524436c5414910eb150524432c5414910dbd4c52443cf5314910d3d4c524436e5314910db54c524436c5314910f314c524434c5314910dbd90524436e6414910db590524436c6414910dbd8c524436e6314910db58c524436c6314910dbd0c524436e4314910db50c524436c4314910dbd84524436f6014910db580524436d10149109f997424427d65d09109f197424433f54d0910cf153424435f53d0910d714f424436f52d0910db14b424427f65909109f996424427d65909109f196424433f5490910cf152424435f5390910d714e424436f5290910db14a424427f65509109f995424427c6550910cfd51424433c5450910d7d4d424435c5350910dbd49424436c52509109fd94424427e65109109f594424427c6510910cfd50424433c5410910d7d4c424435c5310910dbd48424436c5210910eb50842442f66110910bd584424427f65cc9109f997324427d65cc9109f197324433f54cc910cf153324435f53cc910d714f324436f52cc910db14b324427f658c9109f996324427d658c9109f196324433f548c910cf152324435f538c910d714e324436f528c910db14a324427f654c9109f995324427d654c9109f195324433f544c910cf151324435f534c910d714d324436f524c910db149324427f650c9109f994324427d650c9109f194324433f540c910cf150324435f530c910d714c324436f520c910db14832443cd320c910bd98432442f5610c9109f997414433f54d0510cf153414435f53d0510d714f414436f52d0510db14b41442fa60d0510be583414427e6590510cfd52414433c5490510d7d4e414435c5390510dbd4a414436c52905109f195414433f5450510cf151414435f5350510d714d414436f5250510db14941442fb6050510be181414427e6510510cfd50414433c5410510d7d4c414435c5310510dbd48414436c5210510ed504414427e65cc510cfd53314433c54cc510d7d4f314435c53cc510dbd4b314436c52cc510be98331442f960cc5109f996314433f548c510cf152314435f538c510d714e314436f528c510db14a314427c654c510cfd51314433c544c510d7d4d314435c534c510dbd49314436c524c510bed8131442f8604c5109f994314433f540c510cf150314435f530c510d714c314436f520c510db14831443d5310c510cfd53214433c54c8510d7d4f214435c53c8510dbd4b214436c
  | 4 => 0xf580544433d1015110cfd53534433c54d4d109f993534427d64d4d109f98b534427d62d4d10d7d53534439f54d4d10c7d53534435e54d4d10d7553534435c54d4d10e7153534431c54d4d10d7d93534435e64d4d10d7593534435c64d4d10d7d8b534435e62d4d10d758b534435c62d4d10d7d87534435d61d4d10d7d83534435d60d4d10af99253442bd6494d10cfd52534433c5494d10d7d4e53442ee6294d10bb58a534427e6494d10cf992534423e6494d109f592534433d6494d108f592534427e6394d109798e534427e6294d10db98a534426e6294d109f58a534436d6294d109b58a534427d6194d10dd586534427d6094d10de58253442bf6454d10af191534433f5454d10cf15153442ef6254d10bb189534427f6454d10cfd91534423f6454d109f191534433c6454d108f191534435f6354d109fd89534436f6254d109bd89534427c6254d10db189534426c6254d109fd8553443776154d109dd85534427f6054d10ded81534427e6514d10cfd50534433c5414d10d754c534427e6414d109f590534435e6314d109f988534427d6214d109f984534427c6114d109f980534427c6014d10b7994534435e6514d1097994534435f5414d10e7d50534431f5414d10d7950534435d5414d10d7150534439c5414d10c7150534435f6414d10d7990534435d6414d10d7190534435f6214d10d7988534435d6214d10d7188534435f6114d10d7584534435f6014d10d7580534435d1014d109fd97434427e65d0d109f597434427c65d0d10cfd53434433c54d0d10d7d4f434435c53d0d109fd96434427e6590d109f596434427c6590d10cfd52434433c5490d10d7d4e434435c5390d109fd95434427e6550d109f595434427c6550d10cfd51434433c5450d10d7d4d434435c5350d109fd94434427e6510d109f594434427c6510d10cfd50434433c5410d10d7d4c434435c5310d10e750c43442f66110d10bd584434433f54d4910cf153524435f53d4910d714f524427e64d49109f593524427e63d49109f58f524436f54d4910ebd53524432f54d4910db953524436d54d4910db15352443ac54d4910cb153524436f53d4910f3d4f524434f53d4910db94f524436d53d4910db14f52443cc53d4910d314f524436f64d4910db993524436d64d4910db193524436f63d4910db98f524436d63d4910db18f524436f43d4910db90f524436d43d4910db10f524436f61d4910db587524436f60d4910db58352442be6494910af592524433f5494910cf15252442de6394910b758e524435f5394910d714e524436f52949109f992524433e64949108f992524427d6494910cf592524423d64949109f98e524435e63949109798e524427d6394910d758e524425d6394910dd58652443796094910afd9152442bc6454910cfd51524433c5454
  | 5 => 0x418433d5450610bed8141842f86050610cfd50418433c5410610ed50441842f56510610dd59441843b66410610ddd5041843b75410610cdd5041843755410610ed15041842f66310610bd98841842f56010610d794f318435d53cc610be98331842f960cc610dd59731842f664cc610bd193318437753cc610f594f318437553cc610f554f31842f662cc610fc98331842f560cc610fc583318435f538c610d714e318435e534c610d754d31842fb604c610be181318435f530c610d714c31843d5310c610bd5943184375650c610bd99031842f4640c610f598c3184377530c610f5d4c3184357530c610dd54c31843d4530c610bd98831842f5600c610db94b218436d52c8610be98321842f960c8610bd99321842f464c8610bd98f21842f463c8610f994b218437552c8610f954b21843f260c8610bd58321843f160c8610dbd4a218436e5248610db54921842fb6048610be18121843e52108610bd59421843756508610bd99021842f46408610bd98c21842f46308610f998821843775208610f9d4821843675208610dd54821843e45208610bd580218433e5490210cf55240842f66190210bd58640843b44190210b7d8d40842dc6350210bbd8940842ec6250210bdd8540842f46150210cf950408433d5410210bd98440842f56110210ed104408435e538c210d754e30842f6618c210bd58630843d4318c210afd9130842bc644c210bbd8930842ec624c210bdd8530842f4614c210d794c308435d530c210bd98430842f5610c210f50c430842f66188210bd58620843e42188210bd597108437565c4210bd99310842f464c4210bd98f10842f463c4210bd98b10842f462c4210be597108437965c42109f98f544427d63d51109f98b544427d62d5110cfd8f544433e63d5110cf58f544433c63d5110cfd8b544433e62d5110cf58b544433c62d5110cfd87544433d61d5110cfd83544433d60d5110cfd5254442de6395110b758e54442ee6295110bb58a544427e64951108f992544427e6395110d798e544425e63951109f58e544435d63951109758e544427e6295110db98a544426e62951109f58a544436d62951109b58a544427d6195110dd586544427d6095110de58254442df6355110b718d54442ef6255110bb189544433f64551109fd8d544435f635511097d8d544427c6355110d718d544425c63551109fd89544436f62551109bd89544427c6255110db189544426c62551109fd85544437761551109dd85544427f6055110ded81544427e6515110cf550544433e64151109f98c544427d63151109f988544427d62151109f984544427c6115110af994544433e65151108f994544433f6315110cf98c544433d6315110cf18c544433f6215110cf988544433d6215110cf188544433f6115110cf584544433f6015110c
  | 6 => 0x27f650cb109f99432c427d650cb109f19432c435e530cb10d754c32c436e520cb10db54832c43cd320cb10bd98432c42f5610cb10cf95241c433d5490710be98241c42f96090710cf95041c433d5410710ed50441c42fa6010710be58041c435e538c710d754e31c42fa608c710be58231c435e530c710d754c31c43d5310c710be98031c42f9600c710db94a21c436d5288710be98221c42f96088710db94821c436d5208710f948421c42fa6008710be58021c433e54d0310cf55340c42f661d0310bd58740c433f5490310cf15240c433e5450310cf55140c42df6350310b718d40c42ef6250310bb18940c42f76150310bd18540c433f5410310cf15040c435e53cc310d754f30c42f661cc310bd58730c435f538c310d714e30c42bf644c310af19130c435e534c310d754d30c42ef624c310bb18930c42f7614c310bd18530c435f530c310d714c30c42f661c8310bd58720c427e63d52109f58f548427e62d52109f58b548437561d5210de983548433f54952109f98e548427d63952109f98a548427d6295210cfd91548427f63552109f18d548427f62552109f18954843776155210cf550548433e64152109f98c548427d63152109f988548427d6215210dd584548437a60152109f993538427d64d4e109f98b538427d62d4e10dd587538437a60d4e10d7d4e538427e6494e109f592538427e6294e109f58a538427f6454e109f191538435f6354e109fd89538427c6254e10ddd85538435d5314e109f990538427d6414e10d798c538427e6214e109f58853843756114e10de980538427f65d0e109f997438427d65d0e109f19743842f661d0e10bd587438427f6590e109f996438427d6590e109f19643842f66190e10bd586438427f6550e109f995438427d6550e109f19543842f76150e10bd185438427f6510e109f994438427d6510e109f194438439d4310e109f98f528427d63d4a10de983528436f5294a109f992528427d6494a109f98e528427d6394a109fd91528427c6454a109fd8d528427c6354a10dbd89528436d5214a109fd97428427e65d0a109f59742842f661d0a10bd587428427f6590a109f996428427d6590a10bd98642842f56190a109fd95428427d6550a109f19542842f76150a10bd185428427f6510a109f994428427d6510a10eb508428427f65cca109f997328427d65cca109f19732842f661cca10bd587328427f658ca109f996328427d658ca10bd98632842f5618ca109fd95328427e654ca109f595328427c654ca10bdd8532842f4614ca109fd94328427e650ca109f59432843cd320ca10cf953418433d54d0610be98341842f960d0610dd597418437754d0610ed953418437554d0610ed55341842f663d0610bd98b41843f260d0610bd58341843f160d0610cfd52418433c5490610cf951
  | 7 => 0x310030b758c400c39c4310030b7993300c2dc64cc030b798b300c2de61cc030b758e300c35e538c030be58e300c37a538c030f694e300c3db438c030f610e300c3da328c030f60ca300c3da318c030f60c6300c27f654c030afd91300c2bc644c030bbd89300c2ec624c030bdd85300c2f4614c030b7d95300c35f654c03097d95300c39f644c030b7991300c2dc644c030e7191300c29c644c030f3d89300c2dc624c030f3189300c2cc624c030f5d85300c2dc614c030f5185300c2d4614c030b7d81300c35e504c030bed95300c37b654c0309ed95300c3bb644c030ee191300c2fb634c030f6d8d300c37a534c030f694d300c3eb624c030fa189300c3f3614c030fc185300c2de63d5310b758f54c42ee62d5310bb58b54c427e63d5310d798f54c425e63d53109f58f54c435d63d53109758f54c427e62d5310db98b54c426e62d53109f58b54c436d62d53109b58b54c437661d5310de58354c433f54953109f98e54c427d63953109f98a54c427d6295310cfd9154c427f63553109f18d54c427f62553109f18954c433d5415310cf99054c427e63153109f58c54c427e62153109f58854c43766115310de58054c42be64d4f10af59353c42ee62d4f10bb58b53c427e64d4f10cf99353c423e64d4f109f59353c433d64d4f108f59353c427e62d4f10db98b53c426e62d4f109f58b53c436d62d4f109b58b53c437661d4f10de58353c435f5394f109f99253c427d6494f109f98a53c427d6294f109fd9153c427c6454f10d7d8d53c427f6254f109f18953c435d5314f109f99053c427d6414f10d798c53c427e6214f109f58853c43766114f10de58053c427f65d0f109f99743c427d65d0f109f19743c435e53d0f10d754f43c427f6590f109f99643c427d6590f109f19643c433e5490f10cf55243c427f6550f109f99543c427d6550f109f19543c42fb6050f10be18143c427f6510f109f99443c427d6510f109f19443c433e5410f10cf55043c435e5310f10d754c43c439d4310f10bd98443c42f56110f10af99352c42bd64d4b10b798f52c42dd63d4b10dbd4a52c427e6494b109f59252c427e6394b109f58e52c427f6454b109f19152c427f6354b109f18d52c436d5214b109f98c52c427d6314b10dd98452c43796014b109fd9742c427e65d0b109f59742c436e52d0b10db54b42c427f6590b109f99642c427d6590b10cf95242c433d5490b109fd9542c427d6550b109f19542c42fb6050b10be18142c427f6510b109f99442c427d6510b10cf95042c433d5410b10db94842c436d5210b10eb50842c42f66110b10bd58442c427f65ccb109f99732c427d65ccb10db94b32c436d52ccb109fd9632c427e658cb109f59632c427c658cb10d794e32c435d538cb109fd9532c427d654cb109f19532c42fb604cb10be18132c4
  | 8 => 0x30d7d50430c39e5410c30d7550430c39d5410c30c7550430c2de6210c30b7984430c3da6010c30b7580430c3d96010c30dbd4a520c27e64948309f592520c27e61948309f586520c27f64548309f191520c27f61548309f185520c2be6414830af590520c36d5214830bd984520c2f561148309fd97420c27e65d08309f597420c33e54d0830cf553420c2de63d0830b758f420c27f65908309f996420c27d6590830b798e420c2dd6390830db94a420c36d52908309fd95420c27d65508309f195420c33e5450830cf551420c2df6350830b718d420c36e5250830db549420c2fb6050830be181420c27f65108309f994420c27d6510830eb508420c36e52cc830db54b320c2fa60cc830be583320c27d658c830b7596320c35d658c830b7992320c2dc648c830b798a320c35d528c830b7986320c2dd608c8309fd95320c36e520c830db548320c3cd320c830be980320c2f9600c830b7990320c2dc640c830b7988320c3ce620c830f3948320c35d520c830f3548320c34d520c830b7984320c3da600c830b7580320c3d9600c830ddd46510c27e64944309f592510c27e62944309f58a510c27f64544309f191510c27f62544309f189510c2be6414430af590510c2ee6214430bb588510c37551144309fd97410c27e65d04309f597410c33e54d0430cf553410c2de63d0430b758f410c27f65904309f996410c27d6590430b798e410c2dd6390430dd946410c37551904309fd95410c27d65504309f195410c33e5450430cf551410c2df6350430b718d410c3765150430dd545410c2fb6050430be181410c27f65104309f994410c27d6510430ed504410c37651cc430dd547310c2fa60cc430be583310c27d658c430b7596310c35d658c430b7992310c2dc648c430b798a310c2de618c430d7546310c2dd608c4309fd95310c376510c430dd544310c3d5310c430be980310c2f9600c430b7990310c2dc640c430b7988310c2de610c430f5984310c3d6510c430d7544310c3d5510c430d5544310c3da600c430b7580310c3d9600c4309fd97210c27e65c84309f597210c2de63c8430b758f210c36e52c8430db54b210c27f65884309f996210c27d6588430b798e210c2dd6388430dd946210c37551884309fd95210c27d65484309f195210c2df6348430b718d210c36e5248430db549210c3765148430dd545210c2fb6048430be181210c27f65084309f994210c27d6508430b7d8c210c2dc6308430f9484210c27e64940309f592500c35f4394030d710e500c35e3294030d70ca500c35e3194030d70c6500c27d65d00309fd96400c27d6590030cf952400c33d5490030b798e400c2dd6390030e710e400c27f6550030b7d8d400c2dc6350030bbd89400c2ec6250030bdd85400c2f461500309f994400c27d65100309f194400c2de6
  | 9 => 0x996414c27d65905309f196414c33f5490530cf152414c36f5290530db14a414c3775190530dd146414c27f65505309f995414c27c6550530cfd51414c33c5450530dbd49414c36c5250530ddd45414c37451505309f994414c27d65105309f194414c33f5410530cf150414c2de6310530b758c414c36f5210530db148414c3775110530dd144414c3b541105309f997314c33f54cc530cf153314c36f52cc530db14b314c37451cc530cfd52314c33c548c530dbd4a314c36c528c530ddd46314c374518c530be982314c2f9608c530cfd51314c33c544c530dbd49314c36c524c530ddd45314c374514c530bed81314c2f8604c5309f994314c33f540c530cf150314c36f520c530db148314c377510c530f54c4314c27e65c85309f597214c27c65c8530cfd53214c33c54c8530dbd4b214c36c52c8530ddd47214c37451c85309f996214c27d65885309f196214c33f5488530cf152214c36f5288530db14a214c3775188530dd146214c27f65485309f995214c27c6548530cfd51214c33c5448530dbd49214c36c5248530ddd45214c37451485309f994214c27d65085309f194214c33f5408530cf150214c2de6308530b758c214c36f5208530db148214c3775108530dd144214c3e521085309f997404c33f54d0130cf153404c2de63d0130b758f404c36f52d0130db14b404c37751d0130dd147404c33f5490130cf152404c36f5290130db14a404c3775190130dd146404c27d65501309f195404c2df6350130b718d404c2f76150130bd185404c3775150130dd145404c33f54cc130cf153304c36f52cc130db14b304c37751cc130dd147304c3bb54cc130ee153304c3eb52cc130fa14b304c3f351cc130fc147304c33f548c130cf152304c36f528c130db14a304c377518c130dd146304c39f548c130d7952304c35c548c130e7152304c31c548c130f3d4a304c35c528c130f314a304c34c528c130f5d46304c35c518c130f5146304c354518c130f6d42304c35e63d50309f98b540c27d62d50309f987540c27d61d5030de983540c27d6595030cfd52540c27e62950309f58a540c27e61950309f586540c33f64550309fd8d540c27d6355030d718d540c27f62550309f189540c27f61550309f185540c33d5415030bb988540c2ed6215030bd984540c2f561150309f98c540c35e63150309f984540c37661150309d984540c27d6115030dd584540c27561150309f980540c37a60150309f592530c27d65d0c30b7597430c35d65d0c30d7d53430c35d54d0c30b798b430c2de61d0c30b7583430c27f6590c309f596430c33e5490c30cf552430c2de6390c30be982430c2f96090c309fd95430c27f6510c309f594430c33e5410c30cf550430c39d4310c30be980430c2f96010c30d7594430c25d6510c30b7990430c39e6410c
  | 10 => 0x24c2bf6454930af191524c33f5454930cf151524c2f76154930bd185524c33f5414930cf150524c36d52149309f990524c27d64149309f984524c27d6114930bb994524c36e6514930dbd50524c3af5414930cbd50524c36e5414930db550524c36c5414930eb150524c32c5414930dbd90524c36e6414930db590524c36c6414930dbd8c524c36f4314930db90c524c36d4314930db10c524c36f6114930db984524c36d6114930db184524c36f6014930db580524c36d30149309f997424c27d65d09309f197424c33f54d0930cf153424c36f52d0930db14b424c27e65909309f596424c27c6590930cfd52424c33c5490930dbd4a424c36c52909309fd95424c27e65509309f195424c33f5450930cf151424c36f5250930db149424c27e65109309f594424c27c6510930cfd50424c33c5410930b798c424c2dd6310930dbd48424c36c5210930eb508424c27e65cc930cfd53324c33c54cc930db14b324c33f548c930cf152324c36f528c930db14a324c2fa608c930be582324c33f544c930cf151324c36f524c930db149324c2fb604c930be181324c27e650c930cfd50324c33c540c930dbd48324c3cd320c930cfd53514c33c54d4530dbd4b514c36c52d45309f993514c27d64d45309f98b514c27d62d4530ddd53514c3b754d4530cdd53514c37654d4530dd553514c37454d4530ed153514c33454d4530ddd4b514c3e752d4530d9d4b514c37652d4530dd54b514c37452d4530f914b514c36452d4530ddd93514c37664d4530dd593514c37464d4530ddd8f514c37743d4530dd90f514c37543d4530dd10f514c37762d4530dd98b514c37562d4530dd18b514c37742d4530dd90b514c37542d4530dd10b514c37732d4530dd8cb514c37532d4530dd0cb514c37760d4530dd583514c2be6494530af592514c33f5494530cf152514c2ee6294530bb58a514c36f5294530db14a514c3775194530afd91514c2bc6454530cfd51514c33c5454530bbd89514c2ec6254530dbd49514c36c5254530cfd50514c33c5414530dbd48514c36c5214530dd544514c27e64145309f590514c27e62145309f588514c2f66514530dd994514c3775414530edd50514c3375414530dd950514c3755414530dd150514c3b45414530cd150514c3775214530f9d48514c3675214530dd948514c3755214530dd148514c3e45214530d9148514c3776414530dd990514c3756414530dd190514c3776314530ddd0c514c3764314530dd50c514c3744314530ddd88514c3766214530dd588514c3746214530ddd08514c3764214530dd508514c3744214530ddcc8514c3763214530dd4c8514c3743214530ddd80514c3756014530dd4c0514c27e65d05309f597414c27c65d0530cfd53414c33c54d0530dbd4b414c36c52d0530ddd47414c37451d05309f
  | 11 => 0xce620ca30f3d48328c35d520ca30f3148328c2de610ca30b7580328c37751946309f992518c27d64946309f98a518c27d62946309fd91518c27c64546309fd89518c27c6254630dd544518c27f65d06309f997418c27d65d0630b798f418c2dd63d06309fd96418c27e65906309f596418c2de6390630b758e418c27f65506309f595418c27c6550630b7d8d418c2dc63506309fd94418c27e65106309f594418c3b54110630dd946318c375518c630be982318c2f9608c630b7992318c2dc648c630b798a318c3d6518c630d7546318c3d5518c630f6982318c2dd608c630f6582318c376514c630dd545318c2fb604c630be181318c3d5310c630b7594318c35d650c630b7990318c2dc640c630b7988318c3d6610c630f5d44318c35d510c630f5144318c2dd600c6309fd97218c27e65c86309f597218c2de63c8630b758f218c27f65886309f996218c27d6588630b798e218c2dd63886309fd95218c27d65486309f195218c2df6348630b718d218c27f65086309f994218c27d6508630b7d8c218c2dc6308630f9484218c2de6390230b758e408c39c4390230b7597308c35d65cc230b7993308c2dc64cc230b798b308c2de61cc230be597308c37965cc2309f98b544c27d62d51309f987544c27d61d5130cfd8f544c33d63d5130cfd8b544c33e62d5130cf58b544c33c62d5130cfd87544c33e61d5130cf587544c33c61d5130cfd83544c33d60d5130cfd52544c2ee6295130bb58a544c2f66195130bd586544c35d63951309f98a544c36e62951309b98a544c27d6295130db58a544c26d62951309f986544c37661951309d986544c27d6195130dd586544c2756195130de582544c2ef6255130bb189544c2f76155130bd185544c35f63551309fd85544c37761551309dd85544c27c6155130dd185544c27461551309fd81544c37b60551309f994544c33d5415130cf990544c27c63151309f988544c27d62151309f984544c27d6115130af994544c33e65151308f994544c33f6315130cfd88544c33e6215130cf588544c33c6215130cfd84544c33e6115130cf584544c33c6115130cfd80544c33d6015130cf4c0544c33f54d0d30cf153434c2fa60d0d30be583434c27e6590d30cfd52434c33c5490d30cfd51434c33c5450d30bed81434c2f86050d309f994434c33f5410d30e750c434c33f54d4930cf153524c27e64d49309f593524c27e61d49309f587524c36f54d4930ebd53524c32f54d4930db953524c36d54d4930db153524c3ac54d4930cb153524c36f64d4930db993524c36d64d4930db193524c36f63d4930dbd0f524c36e43d4930db50f524c36c43d4930dbd87524c36e61d4930db587524c36c61d4930dbd83524c36d60d4930af992524c2bd6494930cfd52524c33c5494930dbd4a524c2f66194930bd5865
  | 12 => 0xd4b30bd98752cc2f561d4b30dbd4a52cc27e6494b309f59252cc27e6194b309f58652cc27f6454b309f19152cc27f6154b309f18552cc36d5214b309fd9742cc27e65d0b309f59742cc36e52d0b30db54b42cc27f6590b309f99642cc27d6590b30cf95242cc33d5490b309fd9542cc27d6550b309f19542cc2fb6050b30be18142cc27f6510b309f99442cc27d6510b30cf95042cc33d5410b30b798c42cc2dd6310b30db94842cc36d5210b30eb50842cc36e52ccb30db54b32cc2fa60ccb30be58332cc36e520cb30db54832cc3cd320cb30be98032cc2f9600cb30af99351cc2bd64d4730bb98b51cc2ed62d4730ddd4651cc27e64947309f59251cc27e62947309f58a51cc27f64547309f19151cc27f62547309f18951cc37551147309fd9741cc27e65d07309f59741cc37651d0730dd54741cc27f65907309f99641cc27d6590730cf95241cc33d54907309fd9541cc27d65507309f19541cc2fb6050730be18141cc27f65107309f99441cc27d6510730cf95041cc33d5410730b798c41cc2dd6310730dd94441cc3755110730ed50441cc37651cc730dd54731cc2fa60cc730be58331cc376510c730dd54431cc3d5310c730be98031cc2f9600c7309fd9721cc27e65c87309f59721cc37651c8730dd54721cc27f65887309f99621cc27d6588730db94a21cc36d52887309fd9521cc27d65487309f19521cc2fb6048730be18121cc27f65087309f99421cc27d6508730b798c21cc2dd6308730db94821cc36d5208730dd94421cc3755108730f948421cc2de63d0330b758f40cc27e61d52309f587548c37a60d5230cfd52548c27e62952309f58a548c27e61952309f586548c33f64552309fd89548c27c62552309fd85548c27c6155230cf550548c33e54d0e30cf553438c2fa60d0e30be583438c39e54d0e30d7553438c39d54d0e30b798b438c2de61d0e30f6983438c2dd60d0e30f6583438c33f5490e30cf951438c33d5450e30bed81438c2f86050e30e750c438c2dd6510e30d7594438c39e6410e30d7d50438c39f5410e30c7d50438c35d5410e30e7150438c2de6210e30b7984438c2dd6010e30dbd4a528c27e6494a309f592528c27e6194a309f586528c27f6454a309f191528c27f6154a309f185528c36d5214a309fd97428c27e65d0a309f597428c2de63d0a30b758f428c27f6590a309f996428c27d6590a30b798e428c2dd6390a309fd95428c27d6550a309f195428c2df6350a30b718d428c27f6510a309f994428c27d6510a30eb508428c36e528ca30db54a328c2fa608ca30be582328c2de648ca30b7192328c3ce528ca30d754a328c3cd528ca30b7986328c3da608ca30b7582328c3d9608ca30db949328c36d524ca30bed81328c2f8604ca30f34c8328c2dd650ca30d7594328c2de640ca30b7190328c3
  | 13 => 0x1cf15341486ee62d0521bb58b414867e65905219f195414873f5450521cf15141486ef6250521bb189414867e6510521ed504414867e65cc521d7d4f314875c53cc521bb98b31486ed62cc5219f996314867f654c5219f595314867c654c521d7d4d314875c534c521bbd8931486ec624c5219f99431487d5310c521f9d46214867e63d41219f58f504877b5094121b7d8d50486dc6354121de540504867e63141219f58c504876e2114121af99353086bd64d4c219f993530873e64d4c218f993530867d64d4c21cf593530863d64d4c219f98b530876e62d4c219f987530877661d4c219f983530867d60d4c219f596530875f5394c219f992530867d6494c219f982530867d6094c219fd91530867c6454c21d7d8d530867f6054c219f181530875d5314c219f990530867d6414c219f98c530875e6314c219f988530876e6214c219f98453087766114c219f980530867d6014c219fd96430867e6590c219f596430867c6590c21cf952430873d5490c219fd95430867e6550c219f595430867c6550c21bdd8543086f46150c219fd94430867e6510c219f594430867c6510c21d794c430875d5310c21e750c43086f66110c21bd584430867e64944219f592510867e63944219f58e510867d65d04219fd96410867d6590421cf952410873d5490421bb98a41086ed62904219fd95410867f65104219f594410873e5410421cf55041086ee6210421bb58841087b541104219f597310867f658c4219f596310875e538c421d754e31086ee628c421bb58a310867f654c4219fd94310867e650c4219f594310867c650c421d794c310875d530c421bb98831086ed620c421f54c431086f56288421b958a21087765288421f994a21086f660884219fd9521086f76548421ddd9521086776548421bdd8921087765248421f994921087e74248421f990921087e54248421f910921087e73248421f98c921087e53248421f90c921086f46048421f9d9521086e76548421d9d9521087e76348421f998d21087e56348421f918d21087e75348421f994d21087e55348421f914d21087e64348421f950d21087e44348421f9d8121087e66048421f958121087e46048421b918121087e521d4021f9486500877b50940219f98e500867d6394021b7d8d50086dc6354021f9485500867f6354021d7d8d500865f63540219f18d500875c63540219718d50086de6314021b758c50087e52114021de54050086ee62d5330bb58b54cc2f661d5330bd58754cc33f54953309f98a54cc27d62953309f98654cc27d61953309fd8954cc27c62553309fd8554cc27c6155330cf55054cc35e63153309f98454cc27d6115330de58054cc33e5490f30cf55243cc2fa6090f30be58243cc33e5410f30cf55043cc39d4310f30be98043cc2f96010f30af99352cc2bd64
  | 14 => 0x90500c6ee6214031bb588500c7d53114031de540500c67e63d52219f58f548876d62d5221dd987548867e60d52219f583548873f54952219f98e548867d63952219f982548867d6095221cfd91548867f63552219f18d548867f60552219f181548873d5415221b798c54886dd6315221cf990548867e6315221d798c548865e63152219f58c548875d63152219758c548876d6215221dd984548867e60152219f580548867e64d4e219f593538876d62d4e21dd987538867e60d4e219f583538875f5394e219f992538867d6494e219f982538867d6094e219fd91538867c6454e21d7d8d538867f6054e219f18153886be6414e21af590538875d5314e219f990538873e6414e218f990538867d6414e21cf590538863d6414e21d798c538876d6214e21dd984538867e6014e219f580538867f65d0e219f997438867d65d0e219f197438873e54d0e21cf55343886f661d0e21bd587438867f6590e219f996438867d6590e219f196438875e5390e21d754e43886f66190e21bd586438867f6550e219f995438867d6550e219f195438873e5450e21cf551438875e5350e21d754d43886ef6250e21bb189438867f6510e219f994438867d6510e219f194438879d4310e21bb98843886ed6210e21cf953428873d54d0a21bd98742886f561d0a21cf951428873d5450a21bdd8542886f46150a21eb508428875e53cca21d754f32886f661cca21bd587328875e534ca21d754d32886f7614ca21bd18532887cd320ca21cf952418873d5490621bb98a41886ed6290621cf950418873d5410621bb98841886ed6210621ed504418875e538c621d754e31886ee628c621bb58a318875e530c621d754c31886ee620c621bb58831887d5310c621bd597218877565c8621af99350886bd64d4221b798f50886dd63d4221ded42508867e64942219f592508867e63942219f58e508877721942219fd91508867c64542219fd8d508867c6354221de540508867e64d4d219f593534867e60d4d219f583534875f5394d219f992534867d6494d219f98e534867d6294d21db58a534867d6194d21dd586534867e6094d219f58253486bf6454d21af19153486fb6054d21be181534867f6454d21cfd91534863f6454d219f191534873c6454d218f191534875f6354d219fd89534876f6254d219fd8553487776154d219fd81534877b6054d219ed81534867c6054d21de18153486786054d219f994534875d5314d219f990534867d6414d21d798c534867e6014d219f580534867f6590d219f996434867d6590d219f196434873f5490d21cf15243486ee6290d21bb58a43486f66190d21bd586434867f6550d219f995434867d6550d219f195434867f6510d219f994434867d6510d219f194434875f5310d21d714c434879d4310d219f997414873f54d052
  | 15 => 0x4c6ef6254131bb189504c77950141319f990504c67d64141319f988504c67d6214131ddcc4504c75e3114131bb98b540c6ed62d50319f98f540c75e63d50319f98b540c76e62d50319b98b540c67d62d5031db58b540c66d62d50319f987540c77661d50319f983540c67d60d50319f596540c73f54950319f98a540c67d62950319f982540c67d6095031cfd91540c67f62550319f189540c67f60550319f181540c73d54150319f990540c73e64150319f98c540c75e63150319f988540c67d62150319f984540c77661150319f980540c67d60150319f992530c67d6494c319f597430c67f6590c319f596430c73e5490c31cf552430c6f66190c31bd586430c67f6550c319fd94430c67d6510c31cf950430c73d5410c31e750c430c6f66110c31bd584430c6be64d4831af593520c76f52948319f992520c67d64948319f982520c67d60948319fd91520c67c64548319fd81520c67c6054831db548520c67f65d08319f997420c67d65d0831db94b420c76d52d08319fd96420c67e65908319f596420c73e5490831cf552420c67f65508319f595420c67c6550831b7d8d420c6dc6350831bdd85420c6f461508319f994420c67d6510831b798c420c6dd6310831bd984420c6f56110831db94b320c76d52cc831bd987320c6f561cc8319f596320c67f654c831db948320c76d520c831f34c8320c6f6610c831bd584320c67e64944319f592510c67d65d04319fd96410c67d6590431cf952410c73d5490431b798e410c6dd63904319fd95410c67f65104319f994410c67d65104319f194410c73e5410431cf550410c6de6310431b758c410c7b54110431b7983310c6dd638c431d794e310c6f5638c431b558e310c776538c431f594e310c6f6608c4319fd95310c6df654c431d7d95310c65f654c431b7d85310c75e514c431f5d05310c7d6414c431f5505310c7d4414c431b7181310c6f7654c431ddd95310c677654c431bdd8d310c7d7634c431dd94d310c7d6534c431f5d0d310c7d6434c431f550d310c7d4434c431f5cc9310c7d6324c431f54c9310c7d4324c431bd181310c7d7654c431b5d95310c757654c431f5d91310c7d6644c431f5591310c7d4644c431f5d51310c7d6544c431f5551310c7d4544c431f5d89310c7d6624c431f5589310c7d4624c431f5d49310c7d6524c431f5549310c7d4524c431f5d09310c7d6424c431f5509310c7d4424c431f5d81310c7d6604c431f5581310c7d4604c431b5181310c7d531d4031f54c6500c77b50940319f992500c67d64940319f98a500c67d6294031afd91500c6bc6454031bbd89500c6ec6254031f54c5500c67f6454031cfd91500c63f64540319f191500c73c64540318f191500c67f6254031dbd89500c66f62540319f189500c76c62540319b189500c6be6414031af5
  | 16 => 0xe62952319f58a548c67e60952319f582548c73f64552319fd89548c67c62552319fd81548c67c6055231cf550548c6ee6215231bb588548c73e6415231d758c548c67e6215231db988548c66e62152319f588548c76d62152319b588548c77661152319f980548c67d6015231cf953438c73d54d0e31bd987438c6f561d0e31cf951438c73d5450e31bdd85438c6f46150e31e750c438c76f5294a319f992528c67d6494a319f982528c67d6094a319fd91528c67c6454a319fd81528c67c6054a31af990528c6bd6414a31db548528c67f65d0a319f997428c67d65d0a31cf953428c73d54d0a31bd987428c6f561d0a319f996428c67d6590a31bd986428c6f56190a31db94a328c76d528ca31bd986328c6f5618ca31db949328c76d524ca31bdd85328c6f4614ca31f34c8328c73e5490631cf552418c6de6390631b758e418c73e5410631cf550418c6de6310631b758c418c7b54110631b7597318c75d65cc631b7983318c6f565cc631dd597318c6be64d4231af593508c6ee62d4231bb58b508c77b50942319f992508c67d64942319f98a508c67d6294231ddcc6508c67f64542319f191508c67f62542319f189508c77950142319f98b544c67d62d51319f983544c67d60d5131cfd52544c67e64951319f58e544c75d63951319f98a544c67d62951319f586544c77561951319f982544c67d6095131bbd89544c6ec6255131bed81544c6f86055131cfd91544c67f6355131d7d8d544c67f6255131dbd89544c66f62551319f189544c76c62551319b189544c67f6155131ddd85544c67f6055131ded81544c67b60551319f181544c77860551319e181544c67e6515131cf550544c73e64151319f988544c67d62151319f980544c67d60151319f997434c73f54d0d31cf153434c6f661d0d31bd587434c67e6590d319f195434c73f5450d31cf151434c6f76150d31bd185434c67e6510d31e750c434c67e64d49319f593524c67e60d49319f583524c76f5294931afd91524c6bc6454931bed81524c6f86054931db548524c67e64149319f590524c67e60149319f580524c67e65d09319f597424c67c65d0931b798f424c6dd63d0931dbd4b424c76c52d0931bd987424c6f561d09319f996424c67d65909319f196424c73f5490931cf152424c6de6390931b758e424c6f66190931bd586424c67e65509319f195424c67e65cc931dbd4a324c76c528c931bd986324c6f5618c931dbd49324c76c524c931bdd85324c6f4614c9319f994324c7cd320c9319f997414c73f54d0531cf153414c6de63d0531b758f414c67e65905319fd95414c67d65505319f195414c73f5450531cf151414c6df6350531b718d414c67e6510531ed504414c7d7518c5319f993504c67d64d41319f98b504c67d62d4131ded42504c6bf6454131af19150
  | 17 => 0xc41bd58443106de63d4841b758f521076f52948419f98e521067d63948419f982521067d60948419fd8d521067c63548419fd81521067c6054841db548521067f65cc8419f997321067d65cc841db94b321076d52cc8419fd96321067e658c8419f596321075e538c841d754e321067f654c8419f595321067c654c841afd9132106bc644c841bdd8532106f4614c8419f994321067d650c841d794c321075d530c841bd98432106f5610c841af98341106bd6490441cf95241106f56490441ad59241107765490441ed95241106f660904419fd9541106bf6550441cfd95411063f6550441afd85411073e5150441af18141106f76550441ddd9541106776550441bdd9141107b76450441dd95141107b65450441edd0d41107b64350441ed50d41107b44350441bd18141107b76550441add9541107376550441edd8d41107b66350441ed58d41107b46350441edd4d41107b65350441ed54d41107b45350441edd8941107b66250441ed58941107b46250441edd4941107b65250441ed54941107b45250441edcc941107b63250441ed4c941107b43250441edd8141107b66050441ed58141107b46050441ad18141107b541d4041ed506501077b50940419f98e501067d63940419f98a501067d6294041b7d8d50106dc6354041bbd8950106ec6254041ed505501067f6354041d7d8d501065f63540419f18d501075c63540419718d501067f6254041dbd89501066f62540419f189501076c62540419b18950106de6314041b758c50106ee6214041bb58850107b54114041de540501075e63d53319f98b54cc67d62d5331dd58754cc67e60d53319f58354cc73f54953319f98a54cc67d62953319f98254cc67d6095331cfd9154cc67f62553319f18954cc67f60553319f18154cc73d5415331bb98854cc6ed6215331cf99054cc75e63153319f98854cc76e62153319b98854cc67d6215331db58854cc66d6215331dd58454cc67e60153319f58054cc73e5490f31cf55243cc6f66190f31bd58643cc73e5410f31cf55043cc79d4310f31bd98443cc6f56110f31dbd4a52cc67e6494b319f59252cc67e6094b319f58252cc67f6454b319f19152cc67f6054b319f18152cc6be6414b31af59052cc76d5214b319f99742cc67d65d0b31b798f42cc6dd63d0b31db94b32cc76d52ccb31bd98732cc6f561ccb31db94832cc76d520cb31f34c832cc6f6610cb31bd58432cc73e54d0731cf55341cc6de63d0731b758f41cc73e5450731cf55141cc6df6350731b718d41cc7b54110731af99350cc6bd64d4331bb98b50cc6ed62d4331ded4250cc67e64943319f59250cc67e62943319f58a50cc67f64543319f19150cc67f62543319f18950cc7795014331d758f548c67e62d52319f58b548c77661d52319f983548c67d60d5231cfd52548c67
  | 18 => 0xbd9845010ef56114043de5405010f5f5394f419f98a53d067d6294f419f98253d067d6094f419fd8953d067c6254f419fd8153d067c6054f41d754c53d06ee6214f41bb58853d075e53d0f41d754f43d06f661d0f41bd58743d075e5310f41d754c43d079d4310f41bd98443d06f56110f41dbd4a52d067e6394b419f58e52d067e6094b419f58252d067f6354b419f18d52d067f6054b419f18152d06de6314b41b758c52d076d5214b419f99732d067d65ccb41d794f32d075d53ccb41b798f50d06dd63d4341bb98b50d06ed62d4341ded4250d067e63943419f58e50d067e62943419f58a50d067f63543419f18d50d067f62543419f18950d07795014341d7d4e539067e6294e419f58a539067e6094e419f582539067f6254e419f189539067f6054e419f181539075d5314e41bb98853906ed6214e41d794e439075d5390e41bd98643906f56190e41d794d439075d5350e41bdd8543906f46150e41e750c439076f5294a419f98e529067d6394a419f982529067d6094a419fd8d529067c6354a419fd81529067c6054a41b798c52906dd6314a41db548529067f65cca419f997329067d65cca41d794f329075d53cca41bd98732906f561cca419f996329067d658ca41bd98632906f5618ca41af597419073d65d0641af98341906f565d0641dd59741906de63d4241b758f50906ee62d4241bb58b509077b50942419f98e509067d63942419f98a509067d6294241ddd06509067f63542419f18d509067f62542419f189509077950142419f98b535067d62d4d419f983535067d60d4d41d7d4e53506ef6254d41bb18953506fb6054d41be181535075d5314d419f988535067d6214d419f980535067d6014d419f997435075f5390d41d714e43506f66190d41bd586435075f5350d41d714d43506f76150d41bd185435067e6510d41e750c435067e63d49419f58f525067e60d49419f583525076f5294941b7d8d52506dc6354941bed8152506f86054941db548525067e63149419f58c525067e60149419f580525067e65cc9419f597325067c65cc941af99332506bd64cc941dbd4b325076c52cc941bd98732506f561cc9419f996325067d658c9419f19632506be648c941af592325075f538c941d714e32506f6618c941bd586325067e654c9419f19532507b751905419f98f505067d63d41419f98b505067d62d4141ded4250506df6354141b718d50506ef6254141bb189505077950141419f98c505067d63141419f988505067d6214141ddd04505073e4114141bb98b53106ed62d4c41d7d4e531067e6294c419f58a531067e6094c419f582531067f6254c419f189531067f6054c419f181531075d5314c41d794f431075d53d0c41bd98743106f561d0c419f596431067f6550c41d794c431075d5310c41e750c43106f6611
  | 19 => 0x80430d001400300084031008f06120830200100800a10001120400100240810058504020030600706800004281020c0820e0008b0228082000c40002200031660207000000000bc100060008b04341801808000060840002002843004080020000102002841010282120000000080000e20001020400500043800018580020068308040000e3c082000400300000010a0c384001800104000830a0460616080800204108000c0080a0000d0000008040448104081830e040890200306000400102000060210200000400006083010000181040c0020e005800004000083458100240030404101040c00002280050014283000c00500081000a0818206501010a0000302181800420081220801502041010018180001c0820204101001420114001000008200100c380000000200043000000101021408000300810654181023c1850000380041818d0e040800008100065c3050004500022c209040028100000003254384022808114200020614081021800108080822a0c00004040020000001040440b0e1828800001210404003040460308200000004006020040216000010200000004420106240000204500223c00100283090014503002808708001820222dd65d0e43d75974390f6f5294a439f9865290e7d6194a439f9825290e7d6094a439fd855290e7c6154a439fd815290e7c6054a43db5485290ef66114a43bd5845290f7751946439f98a5190e7d62946439f9825190e7d60946439fd895190e7c62546439fd815190e7c6054643bb9885190eed6214643dd5445190eee62d4243bb58b5090ef661d4243bd5875090f7b5094243d7d0e5090e7e62942439f58a5090e7e61942439f5865090e7f62542439f1895090e7f61542439f1855090f795014243e7d4e4350e7e62d45439f58b5150e7e60d45439f5835150f775194543bbd895150eec6254543bed815150ef86054543dd5445150e7e62145439f5885150e7e60145439f5805150e7e61d41439f5875050f7b5094143bdd855050ef46154143de5405050f3e43141439f9845050e7d6114143b75924310e9d6490c43d79524310f9e5490c43b79824310e7f6550c43b7d954310f5f6550c4397d954310edf6450c43d79514310f9e5450c43b71814310f9f6550c43a7d954310f1f6550c43e7d854310f9e6150c43e75854310f9c6150c43e7d814310f9e6050c43e75814310f9c6050c43a71814310f9d43d4443bb98b5110eed62d4443e750e5110f7751944439f98a5110e7d62944439f9825110e7d6094443e750d5110e7f62544439f1895110e7f60544439f1815110f9d4314443dd5445110f9d43d4043e750e5010f7b50940439f9865010e7d6194043e750d5010ef76154043bd1855010e7f6154043ddd855010e7761540439f1855010f7461540439d1855010f9d4314043
  | 20 => 0x10004001000200e00028c1000c4c002041838000000010400100120c08a040000102000010a240820008685020000100146060c447020c04000122c581000ca0b02001850c1c1071a240040a184800230004000000a0a0000700600020020485041c00a00082140634281000020012185001208881060808100002912a00001001480012005801420114020008000181812c0c5050a0038004341821e00580220c2012018d84001460800004030605b0300080900010183026008002040810000406080050300087120a003000400002020800300206040c0000100001060610000042800004000120234001000018a04383000020000004018300005830c000040e30c8004100820a04980080448002b408800005820204382340009a000800d022c1800050080000888706583800400285005c00c0804004000010d002c1830004000020000b1a0c08004084000e100010604000001020502040000810786086800000002103c0858506006800600905021040002180160a000803e386860034e800060902180c8803030000202c0000200080000c7830a283800000380000c2051e010840c0811b08280030410702180ca800e00380160028506003001c00003021c70610080071200102000028502000800010000060438204500031234700084818012087820808b821a0000100081816e108030404084020c2060a2400a04186911210001060838002182090a04b81100000202001030200007042c0001414083140470000087000a1818402040000204282060c0820404587080c2100c2400508700830c200000410289041008108140000c00282005c089001808706082010454002001408d060410112043010a044000000500000800102085000020280001c001000c3000024100021010006003022200286000800444141800400000000410300089801404205002418000080030618000100009f0200e000000a021a00003060cd8002048000c18180021868612000011600000020018502000820a000850034000260c4000a640800a00085020c300123400104040000008085061438002001000200187180c086080c0060020080000008500104000a145090224100300400000141000a0c007001400d060000a00240851c0000108140040a042010280000040c4800014100000c100001c2020004214002c0830401487202c00200000860400100060058f165c0000808281022018400002810404203260c300020008008200001400183001c00102040800004283060c0920000080020422c040000c020010006341011c2cb820000182063c2860c0808108382090034108040c083000000102082060a0c0070008082024c883002800300000810800182022808000000811400180022440102000820e3001002002001c180000c0c3820
  | 21 => 0x96000000000031d411480c8a781e60a530000fad9d5220b000067093230489274e6e2ca80000000000000049880000000cf837100006c30000ab7af4837e30e69d089da0418000000801214298281c483080018006cc100025000014100023a10e841204109001c681021818e66180190c0000002003814c106812c140020c100951e140840a0c1804c186000439680041401e04508033408507240c7861a080801400000001820c0654084000440b08040120a042862008212080402e2e4868302040a2780000814000990e0c18408000a01654080000c9847004080240c02b2810288287820f260400202900970028080001cc000a101815a0c2890808100020850204002050e201890c00080000c002003818500044860c404000800ba102081012c3430100001940064080000c182581440a1a1c1013800280128468926341021e141861400007000cd81141c500007420006001000260720061cb8b0200100000800f040808134400803000085041c38810003801a008253800438168c50306141003c2038100085883c04f831068104001c0182c081010c0893900401060c08402041c000143cd8140040821c40c80080c481040008206084840844085160800500042810260182022c082002c1a90638301020c00018000000005402022c3840e0041b0004987180800602383000014900024000100000101c044881c4820000080862218003120c5100004988000000a321cb8010001080c1c0060408089021c50902481310a0408004100800800300043c084440008110045100000e8d0004480480008404043870c0838200044020400501141c98000044000054784140c08d46246040a240140200c811c0cb010e08312621410010001800000018001808f0400001022001b0000580040068900680852c0c18618081860c05300121c0118a18283020400102000281e0000128240102e1890314200010218081040408d0434002020001b082018502183000a0008906280120074086121088200040070408400000c00228183011400a8606113020004181000008588100800c08008061400602042821c4c0020431900080438e000850b3e3008714581801404780000c0800208084181400c10c0000000410842042130a5c100021c00200001030a184841008000044400208301820a2000102500801e00c0b061c680124410100104863a78022020068134084000614418180020102d000102242042810e090004599020448010080820000385000058008041900018006081000d001828208180020c081803654018060c00104040831800981000020b06242800e00101023c0870c300030008205001000c0028203020810a08082030e1430022140801e0008304101821018200001400300000810030d0118403811618001020018f2658
  | 22 => 0x1a1be2fae30f24430c523a394de0000d640001f9c5992abacf2ba1eee3c136000000000007cc42e0f48e072b608ee21664b88162d369c740bf26db01424a06a8b1c06bc0c0c92a94a65d58b8e0001cd235421fe69f80003833fe44e98000e80854cad10000fe38a6e0003e6c00030a800026e873700003da02b6cad9f7a7b500007c2bcd470699160522d588a7342203fa4722da88004591c100002844000400a55980001629d8e9c9411817e80000000838e2580004a42e4200003600000b7e10121b7056b69ec718ad000000000000001049ada8000000000000000c0000010ca38e0000000000000085fb2a660900008a69c401513f262ee0a7445711d407c04ea658a9c40000cc20001310c64b9da0002696c9680009b23fd701b95680f100004f200006911ef0000000000035b068e41a4f7682fef49313c0003034c8302ae0410000255000000000001ee0b460178aba0002dc0d050000ac480009f291463062f9a5a2bbc400017cc14e00000003ee600000008d71220000197aaf6a8e400023ee00000000001a326f52f26000256621205946de800038b2c341ab9e320001f2e0000992ac10000ea90336000156234d202481d8b4049f93d220ca76478da0847b69dd40001f54000125c235212692e80009db0000c28934a0000000000000101c407c00017a23472198d118a04f5900007e193b0400064800e18627d9984e0848cc9026a98a50d800028514e826a0e9ae9d8d6a00a05e8e4cbcbc1e80000e598000f1100000001a4e0000f88c3e305a00027660003b38b2ab8060000c58e34b01078a8c7ad149cca3c684fa1c28000c9480000000000c0f047ca961b1e0000000000314600000004fdbf96965000092912d003a2face0626268331b0acc5926e531afcd02cb646ae1abee08bb92c1fcb242c37a8b631b3ebe05680000333d8c0fbb8e24b1800005c069c291402c000147ac239ea40001418704a69483b2226a71800049180000000d0ca1ab7c6bd41c06be532d4af1af68fe826f023e3578e4d834aacc9fb093e08cec75b32c86a0c56d631116df491e61ee9346784ac62784193e8bd17c28d40f9e0473b743ad15ac880410c0000000795868002bb3b45a99e64e41a9823b501940000000aec000000041d2919bf1600000000000c222a609a0000319c0001294000000036e80000000000f58800095300004652c200000000edf0000325b68892123e2c84821ab6e00d057ea82a4a2986ec6e94905e3120e680022611b14ca2c09dd2883a0e61ce8198d9740f2000017c740812e0000000c8eb96400000008b200000003d84f8787703d720f85260000ce60598819045a000196edfd1f3ece7057c506b0c6f0bad5277400006ecabfe000000077a00000000d8646d2518f61bd6848488f60e2107af2b00007ae8c92ceda3dc49012
  | 23 => 0xd052f28bc1e61c7a0003e9a1c5008207e0de4bf680000001fe49d42ef68f0ba3e08a1edcecdc0de9d23f482243fe6d52be66ee82d429862430ba49328cfd0ad8d28a03c094342e727c11406988e20f638f4c3c0000214000077d35aa000000000037d03b100000002c1622d00001b9000000000000000000e2400323f3331eee780000000abe0c4a5f24ab0b4a32f0080f8bb8984342bc41ba277836f0eaada42baa0003b2af512e100000e080000c160000000000014a427800000000009e08fa00003f2e82d8fb6000000000033c80001cba000000000000007d480000000000a5427d600000002deb9a47682dd40003136bdf800000000009fd00002598000bea82d8000000066700000000000000217c00000000001e389961036000200ec1badc8710bf32939b36c4501cd8441a5d82b33924bb31584318943074c8b58c4ea5f478c1c5a96582a479a9228f2b9c0c8bd92ab03c133a381171ec54a0867949038903987200007de725129c4a093da00011cabae254200010de000000000039f20002ac0f36000000007c6cfab2e436100000000000cee293a7778000000000000022249c980666718000c9b00001a48ffc0002978a7d8000000000000029887f43db6ed880004f5b09a5f7bcd267700000000fca0798000f8e9a6c00000009b633340002848197bf8c9e000003d6ac5a52b038e129090c00011c60000000493092cc09a1fa00000000000000ed62ed4000327a0002b260002d9400000000004044ecf223617505fcae40a200003768fbc9e28fd704c4df10000e8b0e960002c8822f9a14386b9b66f3800000000009f30276f952882c4f80000000000c680000eea1b5000031ce9681d9000000000002a9283aaa460b68000eb4000000013202374190f5b3c5e000146c0002c8c8ba2e9e5aa21a6176000001800001802b6874f80000000000ff5000000034b65ebb7cc08200007f78000e202a4400000000001e90792a8ce8c98000b54131b0441a5a0002fdcd3b000094300008543fe07511aacfc106a279d30226131788e452308d59260200017e2ed2aec6c21ab3e1063ce0d929d4a52a8a0c0002e80ede360a01e9b180003cec6618bb4a9536de2491a4a0000000a958000817800000026f20000000000000056713b4000000020c1c766e0000000000000000000000000063081901788000475800000000008aa80023a982a60000000d2827a8b5c0000da50000121a3c000008080a1062200a80002a8a57e0000000000000000006f0f47000073e14e02a1800017400000000000bdba32ecc88e8600000008e4aceafd135be00000000000448000116c00012badc00000d482afe00041381c7afe60134188f6f17ca8ec34bf05102f450f1a0a4eb9610c60000028d8000917000086f05d2629340a9b71392ec49d2ca82acdca
  | 24 => 0xd8e0002d00c763eec54b80009e51b720000df442f1514db80000cf938ac00000003b300000000000b8b098cecb2fea0002dd0d2323f8ff2bbeede806609a8b9c40000000c173b4499c8000470a6be0000476e698f70300000042e9f2c00028f630f90280001fd805b869a00000001e9049800007be5218000f963d9c5a3a5e64681d50000000000000000002fde0001a94220944c0001a8a0000000135035c2190000000023e00000000003f78000085e4088fe83a1184aa038bc400000010338000bdb0902000418c93c0a5ae5a800042896ec73424fe348228ca0e31fecd238b86f0273e8828998bba0442d952d285531ec0c5c1e5c4e6b63ec66034ebc1861087e2cb2f929a5038287363b03a000112b0862d892a6a0b38ae4e3f1c713417010a04bed4698910043d9200000009c8258451f84f200015a49de80b6000095a123800045294526aa2b9a00007c4c88235ae37260c0ba9f60466133821d213902d2f7b03527066a82378676adde17734ccf122a800e0b8309eb3e5653f2c0ed8e9330ebd8814872b044e601d12e17bb84e2200000002144000000000003b20000000000000000001aa6bc800000033a8aa613080003ae27b4800000000002b2000035c80002d500000000000000124200022cad7b99c80002b5aa43800002e9d6e0ed80006bf8000061a23e0002f6051ca96ab9e38ca9f88e38000418485a028c4f00302c36bb70e03ba6857b0000000372ef7b0000ffd00000000000d8a8672805a406e6c3e30fdd281843b80000000000efc1918cafb0361158dd0000000000000005fc80000000694000220ccd9809a035c02200000007ee1642ca73aa62cf9f4250304880e7acc44522d4c0000f6000035860000514d0e056816fb9af053b57a58d3a1c5548000f9baf66ccc843c8291d3cab1b9d800000008c580002d8066c319a8621ec395a571873441bb2d880abfeaf4c2272015850a030a8ec0000000bf11e920000ea857d3b8000012240493a9cf160000e0a8140d1a9e7e00009a685b9e143304074000000076080000001c0e000139400000000002600845bc7691abe920000000ff70a3a00008580001bcc0001a4627fbafe69c80000000000cdf1002c3e8000000010e8a1ab4aba6412e0001b0000616ae000037c0003e5c7e7b9b2d9380008223312ce39ec478100007f12974d2b801abd78000000000000034de33eb0ae000031600022fa33480000aa302077b976a9caa5fa884277682c37945ea9db6bb0053e74140e8000305800027aade30000f8638f6a65b79e000000019595aafcf00000000ff60001096000000000000002f6b372bc38000000000041922b4000135e000210400026ce30114b42a0a866000000000024160002cf09938000e11a4447183df2f3f827cd94b79c0000000b34000006a0dd20002
  | 25 => 0xe2d80006c714324780a5e5fd14b044a0b664ad1fdc5a6340c00014f6861000000016f8b1b8000e728ab25fdb80c92e1596000233c50d1feec87b9e40000000000000000018368b501b48308b342a20d663f40fdc8aa22e60000000b46800075aa886ebba8ca2cf20683b20f0ca3b845e40a8c7e8f5800000000008380c48dce000000000000001bfa0f09ff46733d1e5280000000000000023ae00022ae0000000000215a0ae82c4c800c2cedabbc64c92fa80002fba10e827af4ab4faa09b34226218206ca2dba97b00008ddc03e69600001050000b0e0000cbe02d400035fb00630b00000000f710000216b7aa8b7a7a000000000001e0cf818000000048cf86928450711521228cb80000000c6087560001d481dc800ea7aa92ada3236600022f8000000000018c80000000000000000040420000b000000000e5184460000740cbdbd7200000005011d1acf9903a66f0f58b500000df72784bed8664000000018e0e3064c1f3ae9b856cc769c920001bdf003baea4e220bed511b5c46012f0cd70192d6985aa8b580000002a82d1311bec298ae83103b32168a9a0000105ed4d80000000b26d4e00006b60001020410403c8274ef30000e35859c32fb8e676e80005b4a4960003584000109072f0000539000022e2c4cec6218a00010e860b800070080000000c6af2734ce88f33100000c3800013d000002b46ad344a00000000000000e1105b800003404f81776e188f02ac88e808fa11ba5fa134000000000002bf0b41bbdc000000066e0ce0000098e0001b26275206235eae6800006844dd269210c1ee02078000000063704abbce0e9b16c0000cca00021d40002262cca2f9252e05363eab7ac107b25903e0000ff6abfcd818000e7f0000000000048db74e4293cc258b0ef092a0aacc02052c371823c82996cc3959b62608a9d043195b4783a3f4563211ae8d2d8438b9012af2b71c1970ae086016d60000fbc44c00000001ba400000000000000bb680000003bf2b6480000001c83010199e588872a0000000000000000021024dab5d80000000df88e9504c15fe3d31d68b8100007a2bfb46cf22a60000000bc63dde449bf4e5f0000000031242791758685868e23803f4c53011400000009da83f67b39a244f197d2cd900006daa874000162e7061dec3fa9cf20000000ec9800030aa9ec16bb8fe63c3f566058000e5f80000003f30bfda3d28bf8960000416a8963e2a00015ca0ee8000e2c2fe436d08e600017504792cf400000000300000c48aaa400020522c2ae4e0f42fd05f228000001d2abec30b490695188b8800000000000002528000167600000000000000000000000033ac24e8e50858800000006cc00019f600006cad2b21ba8f1c0883f4ac903181d5c5730000070bdd80003926347805808b1e9467a3f08f7a0000
  | 26 => 0xa3080000000000000091a0000000487283eb28c19acb18000000040600034840001574000000099d00000001c868f107ca000139c91e000000028de000000000002660003e9000000002f1bfd801fae1200000006b08444ba4364c000019e73f98bcca20000171abbe881ad9c0ef90d40002f2a00011b6c2f3a6c000216000000000000000cd798964e0000000000004012a3e0000204000155a00041e2ea319aa7ba38c2ee620e8000016c1420000000309884400004d204780a8a9d48700f8e2a13b90da736240002da47292a84d4b2ccc00b82b878927cea119c5c1da0000000000000004a80003d88342886e0001e26cc186b856c368287a0000000099c3fc2b24509041c891149e409af8e9073114a320000000000000029b0e0f00009419318f1b8000d5d0ebea57bf06000281242200004218efed6bb050cf0b3aa9670c28f9397140001c8076909500d933dcd9820c0d1d1dfc00011bc00000006ca8f3a71380000a400000000000000314800028aa74a2b840000d8273ea384d732956658184457526ccf9f9536f030e260003c143bb06588c51114d5980005f62a2644123fcde000000002190cb2000059380000002ad00001b88000253e5230000b079206dcc0000000346c000000080b800000013c4c82000000000000003aba3d100002303eda0000000000000000000000000000e0435c00000e1ec97359013f29ca7c11d9485cc06c5420d325ed000000033183271270b381b2000037d632800000000000af8b510b87b224f302a8a2e78000000259800017900e52902d1385960002d860002eb400014cc9973cbee6508c60000d6e3ab2f964cb2cb0d0831640002662ae200000000000a4300000728bb00003e7c0003b5e00004c0495904901c8000f3a100cfcd38a6000000046719469ac338ce53a3e68ac9e8886715b6aed1e70074000039f418e00017c678eb62870ba422000000000017067ac8086000383a0001bb400022e067b9f14d5787380d78b74152867c3873e4ce3808b04db8000cd63f360002a02000078e1c91eac8493070be09a5e8668000c781640d0c29baf169b4a00000003d00000f7d04108522328eef9bd6d7c0aa845eaabed96000011984688e90000f6ca0daf8100000002f8ac07b286f68a5560001682fc78354b0a0b2470000005c410ce7cc037036611d0ba0b5ba73a9e9c53e8342000015274bbf42096a2c00483bfed8d35f81590552d56ac520a79d785ec2c0831083d6e3ba05c00000010649b8e0000c26d8681809e1a8faccf0fe0da38aaa3c703bc83f00003b480000000000d8100000003186d30b244e159c980000000ea1af76961a1c89470812b4309ce6ee0000680a2461babc382c1bd58068b8c6fb2a330adf9b908cd89e653740e08f83e32ed429fa0003c7eb7c0be6000000097300001c4
  | 27 => 0xbbf66db89588a10bea23538000227858e0001818e4a87feb60000083f827849aa65421cac6907633c60003280a5a0a64b363710ba302be2fe8000681aab8a1f3d600000000fce2c2d04393f892d80000000000a990000000226600000000000000000179eef90000aec837200000003f5800000040bc00000002e82128000358a1f4800103a8000000000000000000002f36c43282484d000000000000919ae4649078639b00009372ce2e23000000034125df8d42229a0d40000000552000000018280000828a2680004fe81a08e5b238b102d2e0002c460000000787bd228cb0000000000000021fc1cc9550a2b971800000006e8997e41413ee00009200a2af2872335420000000c8f9ab08063256b01a0ca69a000053b0000000000018c28580000000c978932a3d252cc5f00008b4366645d33820000088c1da79e5300000df90ddc1d3b6a039d80002970000b3e8000000000000000009b50000d68327e00010400000000abf00009d600000000000a8838da58a2a48000386eb09a99c791363c0001336ab09eb61b83eb200021521fc37646b541be66f80002e61ca6c1a9d00000256c69718f400000004ef0a300000000150ae86935857e0103ef800018a0eb20d5882a80006fa198ea72000070c0f0800000000002d3859b11f600000001438000aac3b1c0002d3600000000000000786bc6a022c064918800009b2526d1710ae0000000b7b341ca0703ae0000000f183d34336ad200001ff8473234006c1b445792a0037b00000001bb07668000d31bdca7edb15854032f27ad1604aa687a6082994e0000000358255cb67b66804693fc07732ae78d23fa00038c841a1a884e3af7303b097a909ad086d53f7a41897ac57007fcd2780006bd22eed499732a8f01448508000f40800069d08c244387e8827977027f18acf8597e6adeacded7717da7f8a8103513edce5023a30738000000219e00019fa0000000000297a30d0d96dabb0fe0002aeea67a49cc852792ded0af401aa5fefb497f01e500a4169ada2ad8a38655aad14536a2cc5cd988c26bb53484a96fe281b4349a0000082681f2170914e00000000002ececb6a56e14017fa92c275c0b980a6000030c7bd8000c449d6c1d49f6e1eb00006392216b08ba4c0000d5e887a2f0000000000000000003230ce43a203d7ad78a2d25ca6b1800102b8fd40b3266428f34320088c940000ee0128000106b3904609afee1bf8cd0894294a0002b8ad79830e57f01380003d380c7800000015824a93e000000000e0e082e4c01f9aafa8000586000000000000000000000000090019829a98000d3107542a98ae60002b6a3a2800000039e2d9688fa86d26fc4b001000003cee96b0000000028087639c69180000d6797829c594f2ac2b2eacd11ca8da48000594000029c156c0001dca000000
  | 28 => 0xb89d3a928a8db8c041536bb04f2ffa4cf09ccc55842a74924e227b8000fff0000cd03386a400164000238ae3396c200036389cc8000cb8c03031c1d160001922d8d89480000000fe71e085bbb9c87801fb400005e4f0a060ade1aa7a5572822bd013f260f3b8278f2cac15030403e1900b0662480000093cf6e89060003c12edbab346c12b30135a0a00000ee88e688684a7ac109301bee44ea9489591a7a5682ce617c31ea00028e0bbc1f7895503da7ab9cccc38800064b2df8c1cba0464d83e6736b0a413d3f94cb41eb0716000014d1cbe0002e26e51062e2ce333658dc00449127009a30666cfe9fb2e4797bcdfb0000000293606f18985d20000feb291600000009818f2f0059f2899a17d0a01c02a1aa99b29f9bf2ab0f0f10afd24bc43c8e344eb2ba85bcbb3e1fe8036e1a8484b8f359a0e180005a33cca41fb7bccc7350e00010fc00000006e58000000082438db300a9006bc1783f02406092eadc958e6a92fe2a2b0000fa23c749758a12904150a106bb280001c547e2a850cad3f2c70c8c9e1489468329bd9042c0c68f310000dd617b80000ea5018c19c9cf32a011a98ee9a1000041f3d1aee9b99eb44800047880002cba136de200000000000000389c0000000dd2ad6adc687c2000097e0000000f37091e000377800023903c1876a9baadcc43616940000000d75084447f2be02133bd26998dc8e8514585482e1cd34905278605c8c0e1bf24059e847a89a92c4bb16e7080b360003678cefbb22a4900000de058c27411ec4fb00000003ae6d06bcb8845000013b1d88c43b22aa1385e6e2f2b8c000000054a800080480000001b94000082697c0000d3abd56f2a8788000000023d31d233a80000001c447b580000000000636208af0c80000912f44f3a80000002f12000103e00002000001e0a00000000002420e7a0000000117e3758e5c84b80000002e080000000c44043e155a9140002e6a00000007648000c53800000000000000000cfb1102a0b24a61321f769ef11320e333a099e2ca417fb3600003f28e702828e26856a000124ecf11d22f8980000000a0e07f000082036b8a0cb0aa073a07800000003f98d6c00000000000000f18806ebc30000d1f8dc0f7fb7f09ec89aad50075ab98a7960189d0800001167f22a747a7af1ee1e167e00032020003a943d8ab065cbbf6243d24468150000d1dae24280922e59c000000013860000000cbb83b4580a24a82d34040000cf67a1b0badbd05b0dcf16de00011c4288b720c8180000000000a7380004978000000037e99f8dee007a4e03de308253d3e1c7f31d9cd9f0000c4d10fe728000000020c833980000000000d1c14c218180000000000000000000034e6000244cfb59122000000054c8d9c0002be8f4a20de8230000831a4c6ff4bd9a99f040e000383e000009006
  | 29 => 0xed148e52d8a247782c4a0c124ccfa3067648686d4e92040cf190f1ed60a6d29e32e969940d566af80000002bac02d403483381b8f399b46cb133804de9b105b631b84d81a4200022d89f41900bbf09eae9caffe0748c86c028be00000bce00000002228000000206c4a481e40001060d45000026c203439b800066d17b6a2e0db65ea03ea4f900000000000a1e000004b0000d42000000000010032b942b709c8000079a000000000032e80003d8a00026700003d96f01800068e846200016e6fe68000c638ab641d80fa000059a37eb2fe5dd0e02a6f00000389bf6000010800006d8d4eb2f00003aa8dd7090843935a2671000000041aaebc9a52000000000032903a7b66b00926c4d3a34a42fe3482e7e90730123f6886f8000000226e28725ae000000000041c6000415e000000063a8000ac0049e5049b4000039e000004a20000000bd60000b558000049a5eea94abc2000000000000000000e229da0294000000000000000000000157800037c0a4e000022000000003af0edca823a580000000000137c0002dc4e190000a6d98800002cfc6de0e0633d00aa8c1800000008a8391ba8a0ec21466eea77e000000059d419e5de91c05bc1692a022a4a509800078b9b66156957000040e61a60000fa980bc8d08000c280000b15a8c64079bacca69b7ebc8944e0000000b2bb5c42cabf7f05fbd203263cf65ae20eef04201e495060c00023eceac868a0003b5406080000000000427176266db61c00000000001c3c20d9f32e1c0d3a00000000002a7600000001048000105a08e73a19886f680002e98000000000000038140fa00000000000000000000000000000000f1e80000002c760000000ae080000000000b7e8ac0e8639a22d3181496788cc00035d0b17000000000006a430e4ba72e38e9e88229b88000db70000b6a8000db48cdefc039509b900005b697347b33aca5dc9d6070f800075f00003948c0a00037f800000000000000b86000000000000000000a6e00007e30000aa50dca00000000000000d0400000002df200036b40000000000108a0000e426f72c64d2e80b2a97beba00032aa6db88f045c0000a058000cee80000000c8a4388000ba100000c180004550632d0da25639222529d500007c39ad625600000003bae49cbe28eed80000000000deb8000d1f00000000000000119220093a40000000f600a1626faa1889b2e32e88800047a8e40c35b726ea11092add340061219c0cc800ec00040fce7b2be691b0000c0b99a0000113e19e8000ea780001248000f3ea202333a354000265615bab2c00018b493c8000bde2ab60000eda00000009bfadc257b870632a3a2a00016a436aa30aa22359c0003b5cfc92944d880cdc66c00005228000ea680001690000e09a7b8f9d8000d602eb09769c50b3d94baf2310f000035
  | 30 => 0x2bab7b800000002c60000d0080e400023c80000000ee592e60001cc89f9258a02a29980003b4d070378a0003ede9fb067eaaaaeac300c1e000031a63c60000d70c0c042d0000c9930ec9c21f90de1122c24d1e6e21c1cc40000000000072c18fbd66000000000000000000000000331a03d00008100000ac5b2500003a6235d8000a9cc058fdc0d9434e10fae6d210a2f78de8b1380002f2b916a341042871000013d80007e38000fb92f8cb6d00000003774eee077c3d5000054a2908fbd0c1451c375411d00010083b1a870beee1ea37e0f42a00ccce0000aba295867b000022b3c0200029fef450000000170a0000000000361000014f800031401f20000c509202ad509ac19e0000887275e3e90980678801c01d289ecdebb6600037be7028c10bc2b2e0e128602b5138605db0000f543f0c7500482c148000000265e000216478b34d0f1c0f28193070847a38d8bb226985128e601e7b75a79a41206503c4a3de9e0239f90ec81616482eb169ed9886688bf141400028d648f3b2e7702eee01221da47795d0ad0130ce3b22be8d2a51e58e9ae6304908000023da71b881000007e66ac8000879b2a20002490bb093c2c66b42a45aae30e3500000000000f0801f63b640d6b85283a9cc012ab0b85c06f639689250cc4bdd17fe5ff0e3a800aa102e4aff4b78114c57dbe604d5b388fc6a7c0f0634d428f8206c5515bcb76257422526150118eb80d8bae8f9e1e8c991943ac419c560c2b08a0000000b21000000039c200004220e732fa00533f00000000b04870c0000000c130d36499a8f2485a37e5781b32cab37a8cc13fd0a8335fc751b616344adfeb6c3e36f6b2bc02e8a1a01898248b202408000345a406b6ed06d3a46000271834aa93400000001f800000000a8a00031f6d5f30d8e0b0000e8e13feef0000000009b800025700003b943f131c8000000089090080000000d473014c33000000022e40000000be1969044411123e73d3a2c687667e880009d81b3e8bb2140000120a0b90000e1f8e2a5f11d0a89f00004b697020003d943eb80000000000c7107b4c9c8842654bc78c95414c8849870cf43fe8b0e8000223254a60d000087b000097a0000b620000000000032d8b12af6239400000001919e7cb9900000001f2a00000000003b8a000000000000000002eca0000cd400018facebac54fb180009a40b4ec4280002b080007a080005f8000000036ea0000000a482066e630a72d140c3c0002b420000000646967a000132e7dc3f7c00000005802fa25c8000099b000000000000002b80466b1f09ad890a2e0a4e8b6b80009e8a536ab10000c1816ce58fae72186822a2bb986cff12912855399c24400009d8985e8ea000067500000000000a3730781461de2ed0b6220000ed6ec1b2324d4bd42974172a0000d3c0b48db0e
  | 31 => 0x39120003a1a0000b6ed410d5400000006832b96000342c88d00001a800003e405f60000000000190a0001ae84f7323c100800073c000000017262bf1d64b9f8000000189a000247674daf30396000012ab67000000000000000f538000000243b033302a0000000b5c9dac13906da0000000cd31e4ec9d99d89f6339a5e180001a91dc6c7798a2fc887e40cd29d82ff8ef483620988a3b2d641b182c1b02734dcabcb50149162187b266cfa30c8d89ba3a0001bf031b9b02e7b816025d8a8cde605de7ce0000000352e0000000fec0000edd951e4280000e43ab9e96d87ea24c044a974800040c9aee0002b029ed800000009e8083153a00000003f0316610d800005500009378000149212c0000974000000083cbb6467aaba0d41b74649a22889b598b29aa98cca5c21e49929f7ce5f0000ca93fc851bbf520001c3a5003c8a9cb80000000000000114291f3a06ce9a3de9e99223075238c79db0d0fe016f6fe88c9ae13bd76eb723388da1368c6201580000f565ee80000002976d942e94a8a1e78a5fa9aa11e8a7c2182bb639eb0e8a3a9fce01a000000000000000d48960000000000003e027de000000038000000002e1af33bd4a48980004b4bde63ff8f7686c0000d1bacd2e77849665b0528c4cabf84caab487fc3172000000057107d700682e07599f24fea8000131a038fa78c203932590cdb90944d899a48db84daffb9882bbc80000000000d01800000009e0000129903f80006780000f853dce5b434540003abe0a20000c0c800000000000000000d8b000000000000000000000368a0000000000000006e8000be20000a8b08ea000080c6a33bcae1a1382b39266a0000000d1800000003d980002e4a3febb106a015de619280cbcf1586a93b976669849a91d0bc8e99188a739a15e0de9d8a0002ae09772ac8408332acd40000000261a0000000686aaf000016f4abaa0e460e18e063484000000000143195ada02c48000064000025ba7ff326a0003bda1938000a2282b2a24348044634a60000000a93003036a3842cf7b4e26e2a99a160a9e864e27c4fb439849ff24c49c0b6d691580000003d1081a92fa1f51f0c00036e404cb8f8963982a00027c24dcba0c46b800068133f821e000085dac44c7ba8e6650aa88a2728d2a470000399800000025c8888941ee6f33e200f1830cf536d8db53dc80a6ad7ef3f0f9839d209624f8146017303ae12000000031180000000000204a0000574f219a4c096242e556110a01f304620fad30e900000000000042c8000b9b8a2ab6b00000000000223a18c0003f9800000009390000a970bc0000000061d0000aa414646313ab00002cd40001d14da68000cdaacd60b88aa073f00003cf3cb67b29a3c92180000003e0a0000758000096a00000000001efebe98172bfe0000d26af80e5e8
  | 32 => 0xa5503cd01880003dc7052bddc00000000000000e0126347c9a6c2000073e294800064a279800000000002e480ea81c663881d439c80002519c3479521f6decbd04f171e5a8d834f80002accdfdbece2da1efc2f91d18c52992060024ac1e880003f900000001dcebeca1d05798000000000000000006870f0a575a29e00030c095e16807d3ad3c3402bce00027b4863ae2e5c738220003fa901714a2000246417b0df6504351edb020dc2de1d98000270e9bd00000000000000000000000000000000f4d8000d551ebc54e0000ff3803aee3207c0f500000ff3262391396cdbb8fba250976ebe6003e52a00008f32380d561c3657e10460001c48ffca31045e0f383461184c3d3f720003824000000000000002758dde95e8000c1f9eee1c129e235f804af54bc1c00021ace19acf28fc1df05b830dcc2000009998b28161800000000000cabdf6611a0323a7000046aa8fc00041ca6823e6436903ce9338000000281a67c0e200003e8e0000000000284c666000025b38f095ab59462a048000012880000000c2b000023f00005e90000d8780000000490be792b80003004000000055e3e0ee9a8318d7f893814c21cc6b225fced39794c5f8000d7385060000000a290b700000000b0c194903200000002d4ad51a6e106c92b2c4734870708f7cc45ad026109fa67481632ede8fdead93ac08433302a07945e10d000012526ae1f68008f9cac0445db4e0df7b67ed9107cee4b8d2cfd500000eb085c00000000000b860003bbc0000118c813e2080686d2311a6cac588000a63189e30bae9a7e9083c000069e0ffb7fa8c01ddaeaabc0e145b4664e80b20d6d351632b2010de9038465908d2e97bfc6e40ab8e71b33bccd6b062fb53448e3a28a8e7d9b642c391fa5969728000000047b800000000000af222e00031a8a982552fdb214ef7a800000015a25fe000000000000002a1600003920000000e170000d5cac94c38000041a8000a9a0000cb0a71e0003e42a15800000000000000254fbd8a6282b92a28460a76b1f217a40b185aa638000fb2000000000001613f88c12876236880001388000e642642b658000379b3e0eeaa73a8c4b22e75e8000000070e2c100840000000749b24000040a01a98a5878f90acba3903c00000008ba8000f9a000000000000001358be80000000166a909000000000001b080000002e36000254400010e6862254800000002e511b000000008d4b4788fa8000413bdb000000000003b4000000000000260c741f625470000000000000006d0218c0066950a267c600000000000eb396447d292e86ed871c6ffac3235006f28ff90b6d2a000000034447fc800033b80005ad000096940d00001332ec528b2b0da4f4aab80007f29f640002090bebb5dec9f000102c30940000670db2000000000000000000000101c
  | 33 => 0x88e600000001cac9d5ada70310000c9c0000e5300002322ee0ef98454ad98ea09be84e076e3d1288ca89816e9a2e9efbd007afa9044c700ce73b01da3f606ceb85ad1c55b80000003294c9d000022a80005b90000c792170f388000a360000000006c0a3b874cc935d2779b60813fa1aac8d8a0000002f0aaf000089789008488aec1be15346da1c7c581b4f400000006370000f1cacc87710000d728000000000000037560000fc20118000eb080004d41f20af59f568a086240003006dd03b9264d414604da9a8000000000040be539a59a0239cb84a18000acf191c4b59eaa56600000a71416303bdbef4c916e0000000000000000018de000294000000000003f46000000000041560000000756800033b0000e0d0000f4b8000366800092f8000000000000000001c8900eebc00002901134a1711f855c8ce407b38ea23281de46c96c4fa28db23e30000000192612b82eec4ac162000252059e39d6ce5ab1ca610d240000000eb300004c7995ca4b00000000000edfa74a7db0000d10912c000000098709f800000000001da6000000102eabd200009401602a9689241400000196b491768be4187a2ac1be092317a6ab4978ac6b246ea1680000001fbae3e8000d2714ff05403c8687a47a1f60000e578e986561e6cc0c3494d8b800037885480003f844b840f6cb3a5a8bd902b0000331400000006ea23a0c8d0000000119040d000050a0ec24dfaeaa2918000f8497be73d2fc02070a7a8af3a66251223ae42a8f8a8d18c661618e60003e3488839920003ee2abdab20a1d9b06540b6daa368000bb600004e5853c610107428e00000000caaa4610c200000001e080000000000000111a20eaa1c0001bc278885a0543262eb8f8cb2b30bbf62ab80005f38000234066eab2994a32125f86dd93ea0000ab49f72a06d8c800000000000000ff861519e40000000fb32d7600020b2000000000000007603c3a000000000023228ca80004b32a78c7700000002740314071671e26ec00000000000000e8c8000b3b8000c7980000000000335800000000009f4b8cc57721a47238f8239281763363fa400000000002cfee5cbd8268a8000c931f480003eaadcf83a469bb1be6d6bb0a000063a5ae96b20000000b1a980400000c4bb11aaa5c900b03860d26bfc16e297121de2dc9f6ab3a0fac00005eb0000000a2000000638000db98000d3617304bcb356ab9b9782d5a40a0000c64bcb2db200028702b280000003a2600028babb5be96bbd3f4c58200002edbfb6000194c08ea50a2a426c03ca9ea00002df400027f00000000a8e8f200e5be846fd1cd6dd31aa642637feda9bcde1942450afc947433cb42882f348e6cb902e0001e48fdbbcf88a43226000011ee60ae709859a30ded8000a7300000000af014080006c88ce2e4200006551cf680f
  | 34 => 0xc0d92344207e00000003dd09360000000ddc110000400000001bae0001f89041afec3e2aa6cdd4253abfa324906eaaa80ca1db010905c40000000000000077e2ad6cd4a502d90000000000000002bbcfaf12f8f1a181d0242d0ae0a2fa40001480ebe3f14ad3aad800038167d4000012c84d8d7a3a545c3bc2cc6941d1007199080d904cef084dc91c30be02b0000e9c1e660cb3f60dfc8000260b024000197cea89778ca394d22fb800096893be000234502539101f400000002cba494222a0003b2400003a800008c431d8000521014c84f077a0001672e73a1e00001df6000000070a000104680000001f36c34ad6e56b80000000c7c085a2042eeafca607888809b80000000000cd88000ce89f1c7e5322cb2f000081c18100003130ba8819c0000d88a1e96e801e0990e749dea0001c9ad78996a05a80000a1b3f2a4400004a8300c9490000bd8a29427001eaaa7be40ac43c3c257000032c00001d9079000000009ac80000f81e6283495d80000000000000034bb5ac18480000000000ff7912a000404c0ba00009360ad29a90fec1581a960000f9a0000f2cfaa24b41b8c1a251e00000000b1062a80000002a7c00027e800038544559cced160a5104084a699d8b621af80a23c3bd9ee638f22eaf05886729e9a5d989b2089385af9d2aac0db00768ae00008dc11247c78000e4c1a20419800000039a84d50000fbf3dcc0000a0a000000036f9abc000000000000006a1bffed8c2d4e0002b369cb000000009d20003424000000038cb3467c000000870000c870db8fa70a429b78688d0f83a030c36006631fe8a8a926014780269034174ce48d74a81116689d97d68db26ee00030f656e94d003c3922ee908f20001b9cf25bab693dae50c7e16887c8939eb1e0000a70010c0000ea2f07959aab730d4306bafcad619d0eb48e0e06cc03c5963e868e989d80000000fbf8352000000000041164d3800000002305853dd4f7909046cebbd800000009a808768d58000f8e214aa758cc618702a09562624e278afa58841547fd9ace0f33b7200024180003aed0428000fa0346869d8a18f213ac43ed00008a800006d8066af6b99a8a1526283fd1ea8cdd192a0003378c3a8e4e000024a00000007bb18681562fce47224386980e3eac38f36a7cbf1000021d600034f060f80000003e984f60c4c630163ce8c0000d35859e717ad6ccb3318a00000f8708b0b2252b10000004ca4ad969c00000000000618b9d0000d6614080001c96dc63894bb780000000000de9918e18b0b52000189422931388560134a1780006739326c630ac6114000060c9cde4c5ad487b888e8ec32c588eb123ac421fa800013b2ed20000705800034a36721bba5922fb06ecf833c92c730e28b9b00008dc80008f3bdfa213800054596b60000000e740000ace0000000016
  | 35 => 0xda898025440bf4000279a96c37ea09ab5bc0003a1650b32160000000a0d1438d53b394e2d072e000245adab175c89fb5e4e07b33ec17bfe27d608349e39556000157649e0ac4b7a0000dec2a9cb3e2edc2d43dd23cc9d564923bd03761ee40001b9aad48000d40026800000004b707f4ca592e400000006d48f4600013640003b1e98400000000000e66a2a4a90b0c40001be42cc96460003f3e03980001ab0000000237aa2508a200013cc57c800000014480b7a43cc1a409635303440028000000415800000005d1b3d800030ce0001cc6af31f1a13c0000daf198a1db14e20003a7800028147ef809cc30bc424d6844c25cbeb068b39dc00000000000000f78b6868d30c7200022da000252ed2d07429c7172c74d06c85d92130090b528835b9980000000192a37cca09c663a23a80e910fa2000082a9be1bd2e828d30583a62ce14159007b8000a5f3c0086bb95c33f8000722120c0b734c0ecd0d7cbed00000000abc90dae58f0c3174f460b48ad58234000033e000000000030884578000ee185b6376827e00000003d48bbcb028000516852e90b357e34508ae001a5e4fe98fda0003f188a012fc146a48280c31ae269000042a8000bc5a7ee675ad5457a3c403dabf58b033a7c0441f925e7133e85d249a307857a4380a8e43e000092494c8d5a90c03e10c08baa18e864c80000000000d4a9d7e93f2e40840118694c000000027f8dcb10da0001b080002ba45950000aad00000988000df0348a3f1904a000309c2bf88fe0842488496880621b2994847a1062709d428f437622e341b0b2d18860002c14456312cbc0000076126080000b3aaf7800067d00000000000000376a63da8cc000315c0262d8ef390e8c81c8a56c15a156657bfbcf1197801d78a6c17d23aa09c8c4ebf19eea00039d4f80a8fe578bccd0659808000000000008ee643000081120003ac00001441be63b40bb28d8a35ec6506a8dc11276a1f97eaac51f4c094853200034aa7790ba8d65af24df38a9a29ab2c0f8b37364b50000dd23958099124a00019ba000000018f00000000000a478001029165f015164c0000000df9bc3e164b2fc0b198fcdfb95260000000bcb80003db0000000255a000000104a2da0c68a8c0ec2254000017e47b21bfc0000852019398600000008e080003412e0e1028c5ebf0bc90cf381288f2a1f00000000000000048a80000000000000370aa68a5325c128b0e4830184659c52ea600001b1266edc880000cb9218000000000040140000000237800000000000001d309fe800000000000001708dbc2fd2000000053ba3b61b700001d10000000347a0fb32981dd842c0000000000000000023f206b000000000000001b706b78000dce87f82b58000801800000000004760000dd830641c699f2d7dbe5e55f024e76586b20002d22f9
  | 36 => 0x29d541edac9cb283bfc7d680343d9a5388dd38a8c5eb096843bc4e00000bee8b839ac482ae2cc2b8027a6360264ea604aeb8d80000000016d0b1c000033c6410d8a87d3ae00428a966ae8000c7a13aaa259bec00000007382f70912b20a000103018a0000000097c248a8f0000000015c37da900851c0000c3200003c61de3f7643327f2173045c0000e5a886a802088b6fcc7d00da0000000000000000040c30779506254a6c60001e46dcc80000000000000025e000283694f31aa0ab1a9a000000000015b8623a4140003d540000748f94c1420000000f26365e22c800061700004ed809702480000000dd46f12d5ac70875c0000366b6680001ad13a200037c200037428168000e288d3e00000000003084a1b0000a42bbd44d300007b61bc6e840baa3c496fad05b6caa581caae58b07c753a9be0002682dbfc1ae8bca892cec000080500000001c703ab800000025de5e380000002cb80003d0600000000000000f4b4100d5db24a00019de4dc2e7c00000005d0b53e8a48000f94000000000007e5ba6025a21d262e800025789280a482366b71d9e0001f7e0002f0478724d00003a740003cf507100009c500000002ff200000010178000a9a800000000000e8800035e0000000000000039420000000f682f2055907181a5a43ef9e9e42fce8fced3ba2850449cc200010bea48800009c00000000000d4c0000000000000000000000000b1b31960000000000099ecfd8a9e9350af88020000000077400000429788cfccf4874a0003c3484823586d30feec67ba8800035608adb4f600000008d38000f2800005d2a0f6027905c015000097d800073002323b797982e23858e7c142a8b3b30e00009f6de406620003b04fb10000000111c7193ae4000231e0fcb5c8157000000034bcd0980000ee19aecf68866004862a877090e0001914b7715ea86c800045c91600003d7ab1c000000000007c58d62cd2a6bc312ab9c2ff300031e393ac12157ed55b8d0847278805d29b2f4205624769376e082980936a01c32010ea83c2320f5c04ac7c4024070a89f2de39851052148241e0a68773222c02508049309ba67b42a700bb37762c5293eb88b07a11636aab7da32506e0000299a56800023d492b94ce1e599d2fd298780dd2428c9e36b6595a804e24b6420aaa5aa84e9686f2780008142eec90c800000000006bb00004c100002e9225c0000ca454fadc6bcd08b69ce3a4a00026a86b4b6f863e0000000377e6f28e12f4f000057680000000c360003ad600000003ac9fe09a714622e40ef2f293a5037a99929c43a96d6a3ca65bf3aacd7ca9261f000002f5819a2773daa96e00009d4b2b20d6b82e00015d24a6ad907fb3db833c3da69fab8deb9199fef98954a00014c44738000bff39f481ea6440e6329e5019456a772b98603189303900
  | 37 => 0xa920000000f78000000000000000746f578fb200000000002b92ba29d700004012d6d8bd48ae80009c1000000000000690a340001366cbd017a000105a0003c6c3a0b308fab844ebda8f2422718d405e28be000177cb0700000b3b8088c3bf869bd9f7282715540000000a9fa0f47eb3a8208e00000003f64fc83d400000a780000000535ab2a00000000d182fae23bbded0ebc500000baee9700006bf25149a680007da1c1ea6980009980000a5cbb6c8f6098a00000000000000de4800085aae66a190000c788000761800000037280001b9800039e60000000df29f0600001310651b6c0000c1d01e11369c2abc811c038a9a2b4fe2c784b400013b800022300003a28d83a4a2468c0b8078ad8200000007d700929e410c8647b4904e61a480c7388210222ac5f5358807a40dc514243439e296e10985540000000363000008600000c53b6000006f6f2ea1ee9fda49ef63b56e00000ee9f20000cb9800076f80000000eea0002728b570504268b3d6000000000000000003176da62ee4013bb3a76c9fd281598b838933a40b29740a02c178f5b9c4a26e881637324421540aa4a8e0000b41186000009fa7393aa00002f14770989c93492d8134a4b2bc723ba00028a207814d87f5927c90a915049eba4ebc235b2eb63ba28ecab285ce0d1a0ce0f720002e20a4f0ec67a380165d4800073880000f79b0e0003c16000018a00020fae580df2259104474e0a94fbc00000f880009b9c07a24600004c52992813000028b252aefd15247dd173eddf173a7cf21a2f70aebc00030544a38000a0f3ee0fa8118adaf833a496247e89500000003efac5e0000000000000017125d680000000000000000074700005ab000100e322800008927c22b4600029e615c80d813e0da00000000960bf9e0cc9e72569ad2c42a02d6c9b8000484285203527fea59bab42bca95a0003fbe0000000c24814e4b2000000000000000ce855e800000008542a700000e400005489970cdc30ee000000022800b8541151a26d1626416000000000001b1a2c2dba1b12000101000000003ea00006559d0c0000000000320e9920000e2107260000000a7b98cee62350221f80007eab0b60879ae2000000000024540000e68000000087a8bd2000000055392c4fc4b11aeb7ad3e44f10f6543ac24c580c742613fc2423bb9cc2436c261d800456a1ddc000000d06006446ae3bd61c012ee70e3330afb3ffae133518b0691ac00034b2f5d155e45699f8b57aa8ef152b2e401800000038fc0003b1600000004c28e54fd7b8a06cc0fc8e2900000000202c840b6cbf2383699302d0cd53db45e5b075058000025b80d2efa8000dc4800000000001ea8000c32a6d03cc00000000000000245e0000674ac61cb632b800072c0000842123018d35da9ae14eadd4b87c0001cd4665a8846
  | 38 => 0x970b68435c00721a0c0d83110000016800067f05a8be72d64b932192e06800000000004c491f09719f0200029464b2b7d8ffc03d2641a9f8d7580000000b220002fe00000000000345e00000006d380000002d2a485226041584bac47800000000008ef853a75c9b34dff3af400000000002cbeeab968461a80000da80000000ada8288000b8e9c682a48000c19c1bc153bfb8d22000091617dc0003b209d680002d70000689bbb2bb42eb6dcd2fbce2fafd63d9394a6a6301a6e18000e5d16626a38608e4607e20000000000000000013e8000013e0000000000078cef238f22068898000286e2f40986b1d260e000000107227bb0230000000000000000007e60330ec0aefe85727e00002274b6638aef0da3b4a7f00001b5b75e00000000000dc2987800000000004af349698eb9482b90000d85000005780000002ad487c9264b18290658e088626dabba3698000000000037396b00f900000001234e9f800000000000001efa93ac1b6de58beaa7c386c0a09ee6f5ab4b844ba96272b92a659a3f826438b969120880000000000024c846a000093ba7b019080006b30000000000000041da00011f2000000065a1a1852537669238000d4280000dd8000000167cea3c10833326ba63280004f290ca0001b7cf19802cd8480003422b0c0d420c4aa8b87aa64162505902f8be10000508b326144a298a99aba271f9dd8e148000000356211925e101d9cb25872c5e524936ccb700a084c8000000000063693a8d4902c23d41014000000000014b200000000003da40000000904a572000080e9df260a58681d6b0009ca0612a0e000301cb1caaa0137800000016c811c9f827ef05200001722ff001c43231a40c0fc05665d800028b800069e0e900c9800015e258c0002e06dbe8000d3704c28cfb7e846339340f0000000000000003a12f459a0e0701fae2451a34eeec18682a0590ad43a56000267a599960ce311a10f91b1260001ae000040a8b5f06209ab000011b93e6000000000000000000ca2175888428a000000000006cb2c186d79ea600000000001a22a989e58efa149c45106520001d07016800000000ca000000000000000003012460bea400035ec3ee1ca2000015cdbdb98a6e492be17394548e228d4eb18000994aa30301849d019a33475618ae21ebf91007a24e000174ed63a04e2a016527d109f4bb8b0025a809de592bc9a54f00245d30760c411a280000000cf00e64914b028e2cafbebbe2b3a9f51fa012e37081ec800000036ce000000047715b2709c068e553ad40001bbc000171697aaea4698bc08195092600007eeb9486b00000f04e89035800006de00003f8b4d000000000000f70c2400024ca00016dc0003552b463782f20370caacbb30957c11d04912c20001d5e000276e666bcd69440d5ccae1b82000239c0003
  | 39 => 0xa942266a7c67f01950eec0c3afa5000062980001e10000f5300000c907809e70712fba88d804e92cebcea36aef880003b280005a6a0acb630d9e0001ada7d7c16e98f81fe0000fb0d19000000000000000000e4a1b2400000000002a1400000003df800000000004358000c7b00008c119a2cda40c6d0602f6fe496bccb28000e83965ca7d0000fd400000003a425aa80eae94bbec0000000b7680006e128720000000f7f000034380007f53df0c579bc83b8abe40000000e7e0000b790b9a0004132426b71600000004abaeae0002830ccbb876d9e9a560001981069aa507d0273655115945fb322200000000001912000000075d800029f8000083800101800006048000b3005b305b00000000818d5c2d740da15424c39e066f43eb47bd000066500002100000c1b00000000000000030800000008ac0f426a10792434b3845082bfaf0905bca6b2e348f93b5600016608088ee4235b6a8c8600000000994fb007bc9101beaee2130600000002c3000069c08bcddb8bcc58c417af2c15c200000001d401f480e8000fba13900000bd885b274c60180009dd00e06ea9856824aafa11f98fea6d209468f80005828000cffa34643110a65e6ab4c04882c0bd50f163d297844cd19449701d0e5108156a469b42ec015307011c6a7119b5800011a40001d74ba8181a000000094016c62dd80000000c900000bdcc643ca81df93427bca33a58786b6e82262a3221612f2ca2c66442612a619f8421f0070913ae56e4036649582d8a00016d40000000d18938a5d50000dc18dfe6be315adc78000a6ba82ef250000a313744f3680000000fa6cfb9b56d7a80000002d3af523772768b1b4000034800005ee0000b6463b277089abd7e53506fcb80b9ba202a238271ba9074413d485e16be6798970f96ad68f02a04804f2b76b911a12278bcc8838821400031b034080002459a368c69972e000000c918000000000000000000000000000000079327721968000e4fa620b8280005580112e5b834c6b100003bf0000356a4facac3832000231c0002a320001bf800031f200017920000000000310248e13ce1d3225a1cf3568cb4800000034e400000000000ade000000000000002c5971a0001108000351241c278a94137a27213b5231721124e32a2f00215be000024caa3397027c000000000000000000000152c0000000e7f82f200034401dbaf5ca12919e3a49fda69a9da80000000b830c824620ff2d71b3fc00035e09c6a7da9d10000fd00001057391a809b5321f700005269b487270000f0680003858bbef4980005c001d83ae800106296ea573b01671cbf5a6148efb03d3bf8b51b04e9458000f1480000000000c93a30273b800090138ba797800005400006358f94f131302c7ea264dc91ffa72400009c895f0037036eabd002005f80001aea39e
  | 40 => 0x4cc000025c6aba95c8010b9cc610000f92000000000000000b2d054b6d10759168000128c000224c0000000772257600000000003b680001bbee218604e8d92b026f00000a60000bc0aa5a8718000000213ee6a81bee96a1e2efe85f281d000000040ac3c988daade0000c7f330c8c62dfcc10acb691a3676d9d06f4000000013a00000b208bac2e3522f8f1dfec4a2e5cc543cf27d19444000000000017a02f8800000015c8ab6ab7c0c820baa2811381398000000282051825221cc068cfc380000000000ddb3d5c000000000034987a59c2cadc00000001c622928e10a59197464f3ab839aa14c5a5c09cf3416a2a4e388af0aaa1252f85dadb18f9600000de0002fd4bb9bfeca3a2214fc2b33a3c0000075300009ad22181fb3d78d9580001a187ae000390c00003cad320000caa0000000180ef3c0000640b37ee4f32badc380005b0343c0000000cddb79a6e814468d20000474800051d8000bb4a0465038000b3b32ec000000000000006ad8f6e76300000000000e548000fab29def6a09621838a4c4bd0b42abc9db423b0e70bae8440000000104d0dac6342860dbcb64800000000000001012c1dce102630a748000000391c000000038f399702d946aaa1b66c1a4046105a2278f5f031086518b0354800053c000039780007880c8e4bb0bf062100002c20f4e0000000996b4f212f00004d12c500003408b00afb8abe0cb40000000a7080007f08000c729c141340fbeda900000000000000000000000009a1b77a0000000ee6ae5a6a7000000000000000000fe28af6bce000000026886e7800000024eccec8b5a517292e2b8800025580000000ace000000045f341e00000000000000ca32a1e7ae2cda525ad620003fae00039a00e0353cf8f98f217e17eebdf1b74a55089ab9d8000dac8000ac7bdd048100009752746da593ba00036cc00000002390000e73190876f309e315000000000000001e500c8a364341800003f00000000000420af1089ea840abb04ced24a2d2b5e8a1ad3289122f0a63889012ff0263cc6ac6a534f222f1a7a00052bf628a6f15a0202e01488487b2de95f1c089519e402e2816650b9d624f8a54e8a8b8e40d5c084d533fb2af71384469899646e094cb8a000048229e4d5734fcf09ab5c5d13b5a3f89c8a6ce249810e0ab889c18882d11402caf0ecedac2562f288000a230000ca10000fb09512a88973cc03b16acf30ef800006145c300000002932f88a51aadb961648f8b30dc52ca700ba48ab443e6a8b1175edf20ee707301b62fc8e1400040e2c6f000080b1984810a06047f85cab4cb956d2c2a2400003fa6c522088609867047b60c61f9ffe3bd8000c5a2d2627b13de4fc250e785ac9876a8a54a54b550d64ba3c659bdc0a2395803ada5b4eeb08204803ada0000050f7ba5bc00012deebe
  | 41 => 0x37f1edeca2b618000000000000002e1000000000003bb80007f1c028969bdd60001a64000000000000000000000000000010b81fa000406a000000000000006a78000ab3a63cd522a6ef1f404efeea51289a0000398a70cf5180002159df27e0000000000000000000aa9c172e6f8a1e1ca00000002b5eb6d80000000be800019ac16b0000ed19dfa25e0000f7e3d5a7cd2eea284000105db5f496fbe08247228af84269ec6d886ae02bc045294166af5356cc3f00000002e55060800070911f400038aa6e31280b9800000002ae4b80078ab6f00004480000000000000000000002c2a76ba9a4253ae88000159ef43ae5e32eb39e96c8d68ec3962a81ba1866c5a2969a3a332185c1a0990018c77594661e708964fd0a08ca4a7a497384ee80a1c1cf209d3a28c80002fd81c8b5806fac510f144d71378073111e0000000000241e0001ef86c680000c6aba60001ad0f893ff800012a800027ae00000000001a7c00000000000000a86959240900006b29978c0b409e271000000010dc0fc072000023f6b8aabd0364296c51f412c12c2196a4c0f92b9e8000378000000020b8c9a340e2df3c8ef4315401b9943e8c3334e5b2a3bcc23187cf913ed8423158a802c17c62fb81248c8576c6cb70294214aeaee3be029200000000000adb3fcc09580000000ad44bd966e5ec8702db12082d4335a4316b9ac5101ac010828e2bd3008c64bc1a8b5985469620000000176029837d4c9804b61fdc13a0000000c868b5ed15908400000003cf9d1e50280000000000dee800000021ce00021b88b72228bbe926c0000d2272d00000000dae000000
  | _ => 0
def gbK4 : Nat → Nat
  | 0 => 0x861d6458c520431ab24c2290219558e61148108bce632e840845d73197420423abacc3a102117dcd65508108b8e6b2a840845e73195420422eb98caa10214b1c95450810a58e8a92840847575185420431aaa0c2a1021995486150810c5ecaa10840862d6550842042d438284210210f9d065cc81087ae832e640847575987320421f3a0cb190210f5d0658c81087ee8b2a640843c74595320421f3a0ca990210f5d0654c810a98e4a9a640854c73549320423aba8c2990219554c614c810ccaa430a640847975181320421f3a0ca190210f5d0650c810c9eca990640864d654c832042e43826419021179cf65904108bae7b2c820846e72d964104236b96cb208214d5c55410410a6aeb320820853575950410423bbb2a8208214ddd95410410c6eecaa0820847775580410426a39ac020821391c960104108eaea32662084e672193310421f3a6cb188210f5d3658c4108dce5b2c620846d72d9631042aab8aa6188211d5d4640c410aaaeb31862085557594c310423bbb2a61882155dd9530c410caeeca98620847775580310425a3a2c018821391c9600c4108eaea32642084d673193210423aba8c7908212d9d063c841087ce9b2c420843d74d96210422f39ecb10821175cf6588410acae2a90420847575190210423aba8c610821595d66208410acaeb29042084777654821042b3bb2a41082199dd952084108eeeab0042084b474580210426a39ac0108210fdd16194010878e8b0ca00845f73586500422e39ac3280218d5526190010a6aea20c800863765106400423bb8ecaa0021179cc65100108bae6328800846e721944004236b90ca200214d5d44110010c6aca20880085b170104400432aa9cc318021555d4318c010caeca18c600847771d95300421f3a0ca180210f5d0650c0108dce4328600846d7219430042aaba8621802195594310c010ba2e01886008665529862004333b2843100211ddc765480108bce6328400845d731942004332b284210021785c021080108eaea32620084757518f100423aba8c5880211d5da51840108f2ed28c200863765d91100423abacc8880212d9d264440109ace732220084e672991100431bb28c88802195d976344010d28c9b1a20084757598d100425b3a4c688021359ce63440109cce531a20086576518d100434bb20c688021a51906344010ccecbb1220086a464d89100436231ec4880211d5d6624401096ce931220084d6739891004273394c48802199d946244010d4ec831220086a4641891004363b18c488021b118c6244010c68c92822008654639411004332314a0880218ed976444010c76ca322200865b65d8d100432db28c688021a61906344010cd6cbb12200866b651891004354320c488021b218c6244010d60c9b0a20086d063d851004370316c2880211e9da5144010
  | 1 => 0x40442373b6a4a02211b1db5250110c9ec7a92808864c63d4940442373b0a4a022193d8c5250110c98c6292808863454d85404432ba9ec2a02219514f6150110ccea5b0a808866452d85404431baa0c2a02218d1506150110caea630a8088654531854044333a90c2a0221991486150110c68a930e6088654539873044332294c3982218d15161cc110ca8a6b0e608866452587304421f3a6ca982210f5d3654c1108dae5b2a608843f74595304421e3a2ca982211bdc9654c11087cebb22608843e75191304421f3b6a8982210f1db544c11087cec2a2608843c76151304430fb26a69822187193534c110c3ec829a608861c6414d30442373aec4982218bd53624c110c58a9b12608864f53d89304432629ec4982211b9d4624c110c5ea8312608862c541893044327a98c4982219314c624c1108dceda92608846c76d493044317b26a4982218b193524c1108dcec292608862f641493044316320a4982218dd53614c110c68a9b0a608865453d853044333a96c2982219914b614c110c6ea830a608863454185304432ba98c2982219514c614c110ccea430a608866452185304431a2a4c3902219514e61c8110cc8a530e408863454587204432a29ac3902219914961c81108bee6b2a408845c73595204422f3aec69022187d5363481108bcea31a408861f5418d204430e2a0c690221179db53481108b8eda9a408861f64d4d204422f3b0a690221171d85348110c3ec829a408861c6414d204431baa6c2902218d1536148110caea7b0a408865453d85204431baa0c2902218d1506148110caea630a4088654531852044333a90c290221991486148110e30a829e20887285414b10443a4298a588221559ce5484110acce52a4208871454d4e104429b3a4a708221599ca5384110e2ea829c20887145414e10443922a6a508221d114f5284110a6ce929420885567394a1044393aa0a508221c91505284110e8ea629420887445314a104421fbb2a82a021875516315010c5aa8b10a80861e6458c540432731cc42a0219358e6215010c5cc8b10a80864e635885404326b1ac42a0219558e6115010ccac5308a80843f74581530421e3a2c0a982117dd95314c10c3ac8a98a60864d53588530430eb24c6298218b9926214c10c5ac9310a60862e645885304316b22c4298219398d6214c10c6ac9308a608665629845304237390cba18211b5c865d0c108eaeb30e860846e721964304236b90cb218211d5d66190c108dee4b2a860846c725954304237390caa18211b5c86550c10a38e6aa2860851c7454d430423aba8c2a18218d5506150c10caaa630a8608479751814304237390ca218211b5c86510c108ece2328860861f6550c430430eb2a8621821661c14310c108deeca90a40862d645485204326b1aa429021879926314810c3cc8b18a4
  | 2 => 0xa429221531cd5214910a5ce9310a48852d7498852442a739cc429221535ce6214910c5ccbaa0a48846d7695052442a739ca829221535ce54149108deecaa0a48854f7355052442a639aa8292218b9945414910c9ccba98a48870f54d4c52443862a6a6292211b5da5314910a5ce9298a48852d7494c5244237bb2a6292214bdd15314910a58e8a98a48864e6514c5244387aa0a629221c31505314910c5ac8320a488565711905244326b18c629221595c46314910e1a86218a4885667110c52442b2b8886292214bdd16014910a58e8b00a48854f7358052442a639ac0292214bdd11014910a58e8880a48854f7344052442a639a202922117dcd65d09108b8e6b2e848845e73d96424422eb9ecb2122117dcd65909108b8e6b2c848845e73d95424422eb9ecaa12214b9cb5450910a5ce9a92848845e73d94424422eb9eca2122117dcd65109108b8e6b28848852d721504244296ba0a4212214b9d54210910a58eaa10848862e65508424431632a8421221c3d4d4210910e18a6a10848847675984424431a2a4c2212219514e6110910cc8a5308848863454584424432a29ac22122199149611091087ce9b2e648843d74d97324421fba2cb992210f1d165cc91087ce9b2c648843d74d96324421fba2cb192210f1d1658c91087ce9b2a648843d74d95324421fba2ca992210f1d1654c9108f6e0b2a648854e72d4d32442a739ea4992210f9d3650c91087ae9b28648843f74594324421e3a2ca19221535c8530c910a9ae6290648854e754c832442a63aa641922193995320c910c98ca990648870f544c832443862a264192211d9d6610c910c68a93086488654539843244332294c2192218d151610c910ca8a6b08648866452584324431c2a4c1a0a219614f6050510cd0a5b02828863b54181414432c298c0a0a219a1486050510a68eaa08828871753504414438a29a8220a21c9d494110510e48a4a08828865853983314431c2a6c098a219a14b604c510c70a8302628865b531813144334290c098a21551d5310c510e2ea89886288714544c431443a3a926218a21d1149310c510cd0a5306428863854d81214432c29ec090a218e1506048510cb0a6302428866b521812144393aa24210a21c91512108510e8ea6908428874453484214431a2a4c3a02219514e61d0110cc8a530e808863454587404432a29ac3a02219914961d01108bce7b2a808845d73d954044236b96caa022117dcd65501108b8e6b2a808846f72595404422f3aec6a022187d536350110c38a9b1a808845e7518d404430faa0c6a02218715063501108bceda9a808845c76d4d404422f3b0a6a0221171d853501108dcebb12808862f54d8940443162a6c4a022193d4f6250110c98a7b12808846e751894044317aa0c4a02218b1506250110c9ea6312808864c53189
  | 3 => 0xc96015110a9ce52a6a68854d7295353442a7b92a9a9a21531c954d4d10c3ec9326a68864f6298b534428f3a6c1a9a21475d360d4d10a9ce5b06a68854d72d83534430f326a729a21875935394d10c5ea9314a68862c5498a5344327a9cc529a218bd516294d10c58a8b14a68864f5358a5344317324c529a218b5926294d10c5cc8b14a68862d6458a534431b322c329a21999896194d1087cedaa2a68843e761515344317aa6c4a9a218b1536254d10c5ea8312a68862c54189534430fb26c6a9a21871936354d10c5ec9b12a68862c64d895344327b1ec4a9a218bd906254d10c58c8312a68864f63189534431bb26c2a9a218d1936154d10ccec5b0aa68866462d85534431c326c0a9a219a18b6054d108beeca98a68851f7454c534428e3a2a629a2153dc95314d10a98e4a98a68851e7498c534428eba4c629a21539ca6314d10a9ae5318a68861e65d50534422ebb4a829a21539ca5414d10a9ae52a0a68845f7655053442a7b92a829a21531c95414d10c3cca2a0a68861d6419053442aab88c829a21935886214d10aaae2310a68851f74580534428e3a2c029a2153dc96014d10a98e4b00a68851f74440534428e3a22029a211b9cb65d0d108dae5b2e868847571d974344237b92cba1a211b1c965d0d108dce5b2c868846d72d96434423ab8ecb21a211bdc96590d108d8e4b2c868846e72d954344236b96caa1a211bdc96550d108d8e4b2a868847771595434423db82caa1a21479cf5450d10a3ce9a9a868846e72d944344236b96ca21a211bdc96510d108d8e4b28868847771594434428eb98a821a21475d05310d10a3ceaa18868851c7550c434430f32a8621a21871954310d108eceb308868863454984434432a29cc221a211d1d56110d10c68a8b0886886545358443442a739ca9a9221535ce54d4910a9ee6aa6a48854c735535244387aa6a7a9221c315353d4910a5ce929ea48852d7494f5244297ba2a7a92214b1d153d4910e1ea829ea48870c5414f5244317b24c9a922193d8e63d4910e1a8621ea48852e74d835244296ba6c1a9221539cf60d4910a9ae7b06a48861f5498e524430e2a4c72922187d516394910c38a8b1ca48861e64d4e524430eb26a729221879905394910c3ac829ca48862e64d4a5244316b26a5292219398f5294910c9ac7a94a48861e6498e524430eb24c729221879916394910c3ac8b1ca48863664586524432b31ac3292210f9db545491087cec2a2a48861f54d8d524430e2a6c6a922187d506354910c38a831aa48845e76d4d524430fb26a6a92218719353549108bcec29aa48861f6414d524430e320a6a922187d936354910c3ec831aa48861c6418d524431bb26c2a92218d1936154910caec7b0aa48865463d85524432c31ec0a92211bdd95214910a5ee8a90a48852c7454852442a7b9a
  | 4 => 0x9ce5b1aa78845f7654c53c4237390cba1e211b5c865d0f108dce432c878846d7219643c4237394caa1e211b5ca6550f108dce5b28878846d72d9443c4237394ca21e211b5ca6510f10a3ae72a0878851d7494c43c428fbaa8621e21475d54310f10b30e0a18878852e74d4a52c42a739ea5296211bdd95214b108bce7b28858845d73d9442c422f39cca21621175ce6510b10a5ae52a0858852d7494842c4297baa84216214b5d54210b10b50e0a10858843e7419632c421eba0cb196210f9d3650cb1087ae9b28658843e7499432c421eba4ca19621535ca530cb10a9ae7290658854f754c832c42a6baa6419621721c1320cb10a3ce7aa4818852e72d5240c421f3b4a8a0621879506350310c3aa831a818862e5418940c4316aa0c4a06218d9506150310c6aa830a818843d76d5040c428f39ea8206214b9cb5410310a3ce9a9c618854e72d4e30c422f3b4a69862187192534c310c38c8a9a618864e5318930c4326a98c4986219594c614c310caaa630a618845d76d4c30c428f3a6a618621539cb530c31087eecaa0a90845f7654c5384237396cba1c211b5cb65d0e108dce5b2c870846d72d964384237394caa1c211b5ca6550e108dce4328870846d721944384237bb2a429421179cf65d0a108bae7b2e850845e73d96428422eb9ecb214210f9d365cca1087ae9b2e650843e74d96328421eba6cb194210f9d2654ca1087ae932a650843e76951418421ebb6a820c211d5db541061096aedaa083085b270d50418429abb6a820c218d5db5410610e64e1aa083085b270150418426a39ac020c21391c960106109cce4326630845e7694d318422ebb6a618c211d5db530c6109aaeda9863085d270d4c31842aabb6a618c21955db530c610ea4e1a9863085d27014c318425a3a2c018c21391c9600c6109ace632643084b67418f218423abb6a410c21395db5208610bc4e1a90430856576d482184332bb6a410c21d89c35208610bc4e029043084b474580218426a39ac010c218d9516110210caca6b08610861f6398f5444317b14c5aa221479cf60d5110a3ae7b06a88852e72d835444296b96c1aa22187d526395110c3ea8b1ca88862f5498a5444317aa2c52a2219398e6295110c9ac7314a88864e6358a5444326b1ac52a2219598d6195110cccc4b0ca88861f64d8d544430fb20c6aa2218bd936255110c9ec7b12a88864c63d895444317b20c4aa22193d8c6255110c98c6312a88865763d85544432a31ec2aa22199d8b6155110cc8c5b0aa88865863d815444334316c0aa2210fdd95415110a3ee6aa0a88851c735505444297b92a82a2214b1c95415110a3ce7320a88851d739905444297394c82a2214b5ca6415110c3ac6318a8885357118c5444316b10c42a2214d5c46215110a3ee6b00a88851c735805444297b92c02a2214b1
  | 5 => 0x861c5418d404c23b3aec2a02618dd536150130c68a9b0a809866752d85404c23b3a8c2a02618dd506150130c68a830a809866752185404c332290c2a02611d9db5150130caec7a8a809865463d45404c333b16a2a02611d9d85150130caec628a809865463145404c333b10a2a0261991885150130e50a8296609873054147304c3b0290a398261539ca548c130aace32a4609870c54d4a304c387aa0a518261c3150528c130e28a9a8c609874452d46304c38baa0a318261c5150518c130e8ea428c609874452146304c21fbb2a82a0618b5516215030c6aa8b08a81866662984540c31b322c22a0619598d6115030cccc4b08a81866562584540c28eb9aa821861475d66410c30a3aeb2a0861845f76550430c28fbb2a82186187dd95410c308beeab0086184cc72580430c26a38ac0218611bdd95214830c5ac8a90a41866552584520c23bb8acaa10611d1c565508308ece232a841847571195420c296392a8a1061875506350830a58e8a92841864c63549420c317b2a84210618b5954210830b50e0a10841845d75192320c26b388c919061535d6620c830a9eeca90641864f76548320c24e3a2c019061351c5600c8308eeeca88a21863564544510c332b12a2288611bdc965504308d8e4b2a821846e72195410c236b90caa08614d1c55450430c3aa831a821853474545410c32a31aa2a08618dd954110430c6acaa0882185b070504410c22eba8c918861339c8648c430aaaeb308621855776544310c32bbb2a218861271d1600c430998e4b00621843f74595210c21e3a2ca908610f9d0654843087ae832a421864c63549210c2b238aa4908619518d5148430ac8e4a8a421845d75d8c210c24f3a6c61086199d952108430ccaca90842185e070484210c30eaa4c72006187d944390030c3aca21880185997010c400c22ebb4a7180611e5da538c030c3ecbb22601845d75991300c24f3a4c898061339ca644c0309ace3322601861f65191300c327b2ec498061a3193624c030c9eca312601868f64189300c346320c49806195d97614c030d28c9b0a60186c462d85300c32bb28c298061a5d90614c030d28c830a60186c762185300c362310c29806187192504c030c76cbb22601863b65191300c34c326c6980619ad97624c030cd6ca31260186a864189300c365b18c4980619cd97614c030ce6ca30a60186b064185300c369b18c298061b8188614c030c9cc7316a98864d6398b54c432731ac5aa6219358d62d5310cacc730ea9886556398754c4333314c3aa6219958a61d5310a3ce7aa4a98852e72d5254c428f39ec8aa6214b9cb645531087eecaa0a98862e6498b53c4316b24c5a9e218b99162d4f10c5ac8b16a7886366498753c431ab24c3a9e219998a61d4f10ccac530ea78851e74d4e53c42a7396a729e21479d36354f10a
  | 6 => 0x24c2963aa84212618b9954210930c58caa10849866852982324c31c2a6c0992618e150604c930cd6a4302649870f544c8324c3862a26419261599ca54d4530acae52a6a29856772553514c2b2392a9a8a61c9d5352d4530e48a9a96a2985367494b514c29aba4a5a8a614ddd152d4530a68e8a96a2987275414b514c3922a0a5a8a618dd9264d4530e2a8621ea2986676298b514c392a1085a8a61d14c832d4530a6ce9b06a29853574d83514c2b3396c1a8a61595cb60d4530c5ea9314a29862c5498a514c317aa2c528a618b1516294530c5cc9a94a29862d64d4a514c317320a528a618b5905294530c6cc9a8ca29863564d46514c333316a328a619958b519453087cedaa2a29843e76151514c317aa6c4a8a618b1536254530c5ea8312a29862c54189514c2373b6a4a8a618bd935254530c58c9a92a29846e76149514c317b20a4a8a618b19052545308eeeca88a29853774544514c29a3a2a228a6159dc95114530ac8e4a88a29863665d50514c23abb4a828a61599ca5414530acae52a0a29847776550514c2b3b92a828a61591c95414530c6cca2a0a29866665d48514c393aa6a428a61c915352145308eaed290a29853674948514c29aba4a428a611ddd95214530a6ee8a90a29853474548514c333328a428a61c9d505214530e48a8290a29863564190514c2aab98c828a615cdc14314530ae0e0a18a2987154310c514c2aab98c428a61995886214530aace6210a29855573108514c392a108428a615cdc13214530ae0e0990a298745320c8514c29bba2c028a614d1d16014530acee4b00a29856472580514c29bba26028a614d1d13014530acee4980a298564724c0514c237b92cba0a611b1c965d05308dee4b2c829846c72596414c237396caa0a611b5cb6550530a6ce3aa2829853674d45414c237b92ca20a611b1c96510530a6ae22a0829845e7598c414c30e2a4c620a61871516310530c9cc6290829864d63148414c29aba0a220a619598c5110530caac6288829853675504414c29a3aa8220a618d9954110530c68caa08829872752504414c3922928220a619c146608c530c70a9b02629866852d81314c31c2a0c098a619a148604c530ce6a23026298717544c4314c38a2a26218a61d1d49310c530e88a4988629843f74597214c21e3a2cb90a610fdd16588530878e8b2c429843e74d95214c21eba6ca90a61599c75248530acce5a8a429843f74594214c21e3a2ca10a61179d66308530c38a9318429861c5458c214c327318a410a619358c5208530acae2290429865663144214c32ab18a210a61595c85108530accea908429856475484214c33332a4210a61991952108530e4ea8908429872454484214c30e2a4c7a02618715163d0130c9cc6296809864d6314b404c32b318a3a02619558c51d0130c3ea831a809
  | 7 => 0x228e611b9cb65107308dae5b28839846e7299441cc236b94ca20e614d5c65410730a6ae928883985377550441cc29abaa8220e616c1c1411073087ce9b28439843d74d9421cc21f3a4ca10e610f5d26508730acae329043985657294421cc2b3baa4210e61595d52108730bc0e0908439843f76550548c22ebb6a821c61275db5410e30b34e1aa0871851d76d50438c30ebb6a821c61c69c35410e30b34e02a087184cc72580438c26a38ac021c611bdd95214a308ece3b2e851847571d97428c23b38ecb214611d5c76590a309ace232465184cd76d48328c2e5386a419461729c0520ca30938e8b0065184d471580328c23bbb2a228c611b9cb65d06308dae5b2e831846e72d96418c236b96cb20c61339c8648c6309aaeda8863185d270d44318c2e9380a218c61271d1600c630998e4b00631843e74d97218c21eba6cb90c610f9d3658863087ae9b2c431849e74d8c218c317b14c5aa2618dd8661d5130a5ce5b06a89852d72d83544c29b38ec1aa2614d5c760d5130c5ea9314a89862f5458a544c31baa4c32a2618dd516195130c9ac7314a89865563986544c333314c32a2619958a6195130cccc4b0ca89866562586544c31bb26c2aa26195d8f6155130ccec5b0aa89863764185544c32bb18c2aa26199d886155130cc8c430aa89867061d81544c21fbb2a82a2614bdc95415130a58e4aa0a89853771550544c29a38aa82a2614b9ca6415130a5ae5320a89853671990544c29ab8cc82a261475cc6215130c5ac4310a89851d73184544c31ab08c22a2614bdc96015130a58e4b00a89853771580544c29a38ac02a2618e15260d0d30c76a8302869856671953524c2b2b8ca9a926159dc554d4930ac8e2aa6a49862f64993524c386a1887a926199d8661d4930a5ce9b06a49852d74d83524c2b338ec1a9261595c760d4930c5cc9a94a49862d64d4a524c31baa4c3292618d1526194930ccea530ca49863754586524c31a2a2c32926199d49619493087cedaa2a49843e76151524c31baa6c2a92618d1536154930c6ea830aa49863454185524c237bb2a4292614bdd15214930a58e8a90a49856771548524c2b238aa4292618b99754149308daed2a0a49856671950524c2b2b8ca8292611bdd95414930acee2aa0a49856471550524c317328a8292618b5906414930a9ae6320a49856b7050c524c2b43828629261c350c4314930a9ae6308a49866561184524c297ba2c0292614b1d16014930acee2b00a49856471580524c297ba260292614b1d130149308eee2b2e849847471597424c23bb8acb212611d1c565909308ece3b2a849847571d95424c297396a8a12614b9d352509308eee2b28849847471594424c296b90a821261179d66310930c38a9318849861c5458c424c296ba0a4212619398c5210930c9ac6290849852e755084
  | 8 => 0x93154031ba0e098aa018e2f64d89500c716326c4a80638bd906254031c58c8312a018cd7764c4500c74b3226228063a55913114031d8cc4988a018ec5624c4500c63dbb2a0280639958a61d52218bee6b04a910c5c73582548861fbb2a82a443875516315221c3cc8b18a910e4e63588548872ab1cc22a4439958a6115221ccac530ea710c3f74582538861e3a2c129c4317dd95314e21c3ac8a98a710e1d6498c5388717322c429c438d5926114e21ccac5308a710c7a70995438863cb84caa1c43471cd5450e21a38e8a9a8710e1f6550c438870eb2a8621c438d5506150a21caaa630a6510e2e54588418872729ac418c431edd95014221c38c9b1aa690e2c64d89534871a326c2a9a438ed936054d21c70c9b02a690e3b64181534871c320c0a9a4396d8c6054d21cd6c4302a690e7361181534862fbb2a629a43471d15314d21ab0e0a98a690c3f74580534861e3a2c029a431e9c36590d218f2e1b2c8690c6c7558a434867238ac521a431d1d56190d219c8e4b0c8690c7771595434863db82caa1a431e1c16550d218eae3b288690c7b70594434863c382ca21a43475d05310d21a3ceaa188690d1c7550c43487162a2c5a0a439314d62cc52187ee8b2a6290c3c74595314863dbb2a028243561cd501412187ee8b18a090c3c7458c5048716b24c5a98438d59261d4c21a3ce9a9ca610d1e74d8d530862fbb2a6298430fdd16014c21878e8b00a610c6e72196430863b388cb218431edc16550c218f0e0b2a8610c75751854308672b90c2a18431e9c06510c218f2e03288610d1d7494c430868fbaa8621843475d54310c218eaeb3088610ce5729844308716aa4c520843179cf65104218bae7b288210e4d5398a310861f3a6ca188430f5d3650c42187ce93286210c3d74994310863abb4a510843995d765484219cce1b2a4210e6676d9521086b2bacc69084359dd56348421b4ee8b1a4210da47458d21086f1b82c690843781c16348421d8ac631a4210ce676d4d21086d33a6a690843695d353484219ccec29a4210f455314d21086b33ac8690843595d643484219ceeca1a4210ce47650d21086733b08690843395d84348421f0a8621a4210d657598121086b3baac09084371dcd6048421b88e6b024210ce77648750086723b24328043781c1219402187ee8b1ca010c3c7458e50086723b242a8043b1d8d2154021d88c690aa010de070485500870fb26c6a804387d906354021c38c831aa010ce776484500876331a4228043b158d21140218f6eca80a010d2e72d5254cc29b38ea92a6610fdd95415330a5ce9a94a59856671d4a52cc237bb2a4296611d9c76510b308eae3b2885984767199442cc23ab8cca216614b5ca5410b30a5ae9290859852f7550842cc296baa84216616a1c14210b30a6ce9a8ca39856672d4651cc23bbb2a
  | 9 => 0xa641928220d3575981411069bbaac0a088365dcd6050441b28e6b028220da77258141106d2392c0a08832ddd941d4041968eca0ca020db0705065010637b92c7280831b1c963940418bee6b14a020c5c7358a501065a3b282a8083a5d8d4154041d28c6a0aa020ea762505501075231282a80836c1c14154041c9ec7b12a020e4c63d895010727b18c4a80839318c625404196eeca08a020e9663504501074ab1a8228083a99894114041d4ac4a08a020c7b76540501072b31ac3aa6631bdc960953318d8e4b04a998c3f7655054cc716aa2c42a6638b9916215331c9cc6b10a998e566358454cc733312c22a6638d9516110f3187ee8b04a598c3c7458252cc637bb2a4296638b5915214b31c3aa831a8398c7b7654050cc72ab1cc3aa4631bdc960952318d8e4b04a918c3f76550548c716aa2c42a4639358e6215231c5cc8b10a918e5563984548c732b14c22a4638d5506150e3187ee8b04a518c3c74582528c637bb2a4294638b5915214a31c3ca8b188318c7b76540508c717b20c4aa26393d8c6255131cc8c5b0aa898e6b62d81544c734316c0aa2638ed906055131cb6c6302a898e6b62181544c734310c0aa2639cd84605513187eecaa0a898d2c72550544c69c382a82a2631bdc960151318d8e4b00a898e3454587434c637bb2a4292634b1d15214931ad0e0a90a498c3f74580524c61e3a2c029263351c563d09319a8e6b0e8498cd47158e424c66a39ac3212638715163d05318f6eca80a098d3874540504c6b4392a0282631bdc964141318d8e4b20a098c3f74588504c61e3a2c4282639398d62d5031ccac530ea818d2e72d52540c697396c8aa0630fdd954150318dee4b00a818c6c72580540c71aaa4c3218634b9d352948318deeca90a418c7b70595420c63c382caa1063355c463508319aae630a8418cd57198c420c66ab9cc2210638755263904318baed29c6218c757694e310c72abaeca98863359c3654c431cacedb2a6218d5575991310c6abbaac89886371dc9644c431b88e4b226218dd370591310c6e8382c898863a5590644c4319acedaa26218dc672d51310c6e2b96a898863359d8544c431e2aa82a26218d5575989310c6abbaac49886365dd1624c431b28e8b126218dd370589310c6e8382c498863b1588624c4319aceda926218d9674d49310c6caba6a498863359d8524c431e8aa42926218d5675d09310c6aabae8498863559d6424c431aaaeb2126218cd776509310c66a3b28498863359d8424c4319aaec2126218f8542109310c6aabacc09886355dd5604c431b2ee8b026218d9474581310c6e3b92c098863711c9604c4319aeec98ea018cd4764c6500c6e838263280631bdc964940318d8e4b24a018c3f7458a500c61e3a2c528063351d93154031d2ec898aa018e94644c5500c763b1262a8063b118
  | 10 => 0xc04000001410002400012e00080040050002541090004006063c8810000801061c10002201840404e9306102801264201000400202e4801020400308141860c101021205c01040841508083810004b800e0c180001c003001c480000049800c0104060c5940a043800814114220c088065c703002898d00040000000200040828d0c280000004100020410600046020020500321c68142023bb8ac1294871d1c56094a438deeca90a521e65525845290e37b92c128c871b1c960946438eeeca88a321e65625445190e3dbb2a0284871ddd95114543ac8e4a88a2a1d70705445150e37b92c028a871b1c960145438f6eca80a0a1d70715405050e37b92c2282871b1c961141438baed2a48621e1d75d954310e4f386caa1887879db6550c43a3aeb30a8621d1f755854310ec7b92c2a1887631c96150c43b36e0b0a8621d98705854310f4ab08c2a1887475d66050c43a3eeab028621d97715814310eca38ac0a188727dd943d4443d1a87316a221e8d4358b5110eb3396a32888727dd943144438eeeca88a221f15435445110e4fbb287a8087271d94394043b30e0a1ca021c6f725865010e36392c328087271d94354043b30e0a1aa021e9543d855010f4aa18c2a808799d8b6154043ccec430aa021e64621855010e4fbb28628087a550e6114043d2a86b08a021c7b765405010e37b92c129e831b1c96094f418beeca98a7a0e4d5358853d062fb9ac129683171cd6094b418deeca90a5a0e4d6354852d063dbb2a0286831bdc96094e418d8e4b04a720c5f7654c5390726a9ac429c8317dcd6094a418b8e6b04a520c6f765485290726b1aa4294831edd950142418beeca98a6a0d4c7254c53506ac382a629a831bdc96014d418d8e4b00a6a0c6f7654852506a639aa4292835a1c152149418bee6b00a4a0c5c73580525065a38ac9992832d1d161cc941968e2b2464a0cb474586325063dbb2a028283561cd5014141ad0e4a80a0a0c6f7258c5050636392c62828317dcd62141418b8e6b10a0a0d4e72d4e531062fbb2a629883539cf52948418deeca90a420c7b70595321063c382ca990832d5c4644c84196ae830a6420d4d7294c321065aba4c2190830f5da54904418eaed2a48220e3575d95411065b386caa08838d9db6550441a6aeb31a8220d377558d41106d3b92c6a0883691c96350441b66e0b1a8220db07058d411074ab18c6a08832d9db5350441b4ce5a9a8220da572d4d411065b3b0a6a0883c554c5350441a6aeb3128220d377558941106cbb9ac4a0883651cd6250441b66e0b128220db0705894110752b10c4a08832d9db5250441b2ce7a928220d9573d49411065b3b0a4a0883c95485250441a6ceb9928220d3575cc9411069b3ac64a08834d5d6325044196eec9928220cb4764c9411065b3b064a08832d5d83250441f0
  | 11 => 0xc4800016e618000b58d15889342b2279456026770d698c8a69d70e6887fd00029273c000000947c440008e4b6000074925c7a400089c860e0b0d15638308f4591c4c3d5787e2b0433d767e5cf565991060c9c22f3fabaca3e8aea9aa7e533633db76132890a20003d39371a00000004bc10239b000000000000ccb000000000000000cc80000005c900016d510048c005007c0441a203856801907163c300040d28502200e504580060600481061c18008116002000000842c2be2a09c01161019404007091e6c8850a00b02000958022045881200e830e3c8001600400047c81100085000c181a6187000d5e7498e300c1a924700810e22e031c742240e10880203c1051a14998203821a000c08f062031900241864218305000c88060188070658080001878008143858014ca4040c80b0018000020c2070a318073204100044c40a0830a8700103bd252822202041050c084a3167908012240000a00e882e0ca1204380902e5c58012381010030380085c1010c50303460150e2060284000018928081800204105022008920d0c021c5c101040000a18019000521108122150610080031810102060171902044000204e0662282000004301021800900000800e0c793000840200429030400101020428002900010a084982eac980023c281021c33718341801424905020468104404030238a0c00005863a000022c1c41310749010448c0b0c28002024c20000441ac0200700022c28606000000000a90280038b2a0c386060000c08042910400102260000e08140800e2818104104080e181210214880041460100080812605103229c2860a1508c1a2c016120000a0a505a220a038b0a18d8400000160018a040a1800a08443820614a00040188320800011a6410014d8001040c79010a410c3a180150034500080c10304108080018e8f04353006c041020000087182c58202080131004500004c8020000b801808000000d72222042022214086121c00c021c00b00706012e24c990001b010c6c180108800e048008138180050004b8230281000200007004c48c024840a000c580000441206740040a00706183c291002020004101010200393001c182060c18416b85810028001121c1808a042030004b041c24a010004000000c08700002811414e0302340815420000040488f001c204021c5810a00f0c000058508400050e00189400c68e08005000c0009d202408700546000800f800034281022008c02002070a7890e0a0c0260e3030208103800a443b426003030058182003c1802c0049d060c200060c1000014385026c30004100800c183820a4c31a20a8100000082f0210781004c71000042800098700000470004300000200022120400b00280000a000851200e010c1c419120010302008011a5428906001870210180100c2
  | 12 => 0x23e10e3b18641d2d4fb4ec41da79037820008970008d500000000044b4f559026b000227000000491000012000d5a000147000cb20b945100050f1142160000000000002c42146df00004197b000beb000000d35a24e17b8e0ba2bbc2b0e744da880001bc85694015a0001e95950004b60f1c5c1ea994548bb4cbb6b135aae8205aea9bc18ad1470ac581e1811c74cb40007020000009f600000000008fcdd000b3a000d5c84f0a90cf0dda8900054343000047c4ae8d700057a0002a63b4cf36d800021f50a000258000ae431ebda2e030c0acb6d7619a87fa766969ac4ca6ac2c6a00f6bf8c8bef53800082f9b738e8d227b7a7d70b5b000e264a724a73fc393c04497db79841029bb8c433daa452ce60aa59491aaa10311cb003aa90f30f588e55f37db84000677438601a4d8de762e06b52ba80d688c44a29dc733306cf4b93bc00000097f8aa000376cf26af4ccc3d835d09000c4d39a8f003c0f8acd00030b52d2c684e3be450da6d1003b3901bf000d072633402ab00000096a557b7a1bebd12b00ec77890fc377e696dbe655574d0cea84c9f5fa23a7674114ab0007311b68656585da134d4c606671375259000c182726e2ccf94c26fac6090475237144000029ca79c702351b9a7da2000e16348000000331a216890a033a19805260d5b03f400000092e4ea040ddd81b6a1c5fde90000005e10006e6000684000c930000000000004d08840000a38058360001e600048639900005765700000014e05f44315f2240002dbb7400000001ae070004e800098907a6cea02d897b80002d0cf715db655a00001ec000000b1bc9729a000561187000a74979aec1005f693bc2a8e2dfd0883551314ebb1637acda6d100033cb8f34e7a932d000000838b05c088860d7328b1cdd6c0346a98e5c060738c765c63639b791c55e3c36c804bbbd2919a460d92130003c9cfcd0210f000b5eb7f7535666cb000869cca0004ff78906854c9541a65f82618088b600020aa73aad000c68000dced120001c8c953aa7525e578fdd3a1b2215314de4a0855ae17e8196cd8b2030263a3107ce20088b8e811ac3576a030ced7cfd625ce20422b34635953be04a3fc29498c6110192dd288f23cb77d28390bd23c9656a423d8f8a086ea070009ba9cf9536c567c8cd8857560191f2631af0c3eb299d319512a1aa66ed9749378bb4877ad869498436200bdb89d809f100062a2777074ba4a40001da79b000ba609c1a71d8000a8e85fafa35f6f23650000b269b0494213797dd2eb000000000c6dc250005028c2804b6a1c4971b6204c14f27ab634849e13ef000000a5d649278000a80bb9d9800095fd72adc6b0b1fcdf7843a2848931b809a3ba94541716e74cb9296fa3c46850000c3a9b0003df5032cb00085bb9900085a0000009f44dd7c10007905fb00000
  | 13 => 0xa167207c0006c14074654c744fadf1fa0005400001b0000c5346d00083f69f0002c70000efb6909b1eb93358197de006cdd1b0001e300058a0009834cf68f883000aee0d5c4a1068e61d5b3170c49e000a92000d4a352000c1d4b8e026ba5c8cae0f2000985000a340008a27e370b5fdbc3862dac000ae6c05154e19af5133ca46345fc000c720005c5000000000000000000c0f000000000000d55000d5d0008e3000c5ddb2b0a000961d1ad92000000a06d3f8a63f77716d491e9140006b22bf4aa3eedcc00035b000cc0c9ad170000000000007f500000000018bc6ba2a0007f90009adcef000c5bde314b5f0bce71d86dcb6d99000c472f6c8802553d43b53a88d94260514cb191cc0004ad7216aa11e65251d8b30ae5be2ad71801d41d2764680c4957000d138dc000bb340057500ac824fb8af4fe509a6fcba8922d675b57352ecc726c81666f77b0009a586b915a8700000013200060a000a6ea62a2584a000d9519900000073b948a0c000c400004e672076d193add2a20000cc000000c3824e80db335bdbb200000000039d99ab670000005f301e8c751656cd0428bb082d4d9d000e09bbe1404a82994e2000000de0188000c77564c31a1223bb1015e4066b85932e4d5847168b36dc281f12c047ab4ba986837fe68c0c5c699b612daa61495f119194ddb50005080002ec61a69cb7e295744a1c40d9ae55d570319c6f9348956d300038d47907f0000df481b85af600000016b74c00052266c7c97de9e7217c046946e531f93a4746c89f2667dc17ae35e8b14afbfa8686a6442d035519c3bd49581c746689d9f86dc2020075aae0ad6365a034c65abcbb1ad76a50531860fab8d95c1673a4024e20a59bc8799000bff00067f800000d437430000009e8cd400062100000000000000054aba2dda5a4000dcbde8373b155d562ee249689c2417455b4512126a0971b7250233963682a6a394d063778908cb000704d810000b04ec3cdbea47311b499246aac3ad447a99462ab2b1a806c16cee3dac8188743f79245759b1e004bc98986d31624a1d2e7506daf3e53f83850475d2286a83a67770d4e2840334ef2806eca57a6d8fd378c50cdc57e29e750b5c18faa00da44e19a8cc3babab086d8cd946eb166cd975fa8b7c031571e3a557242dd52c224b24b3611da99fddd5bfeb445a9d74a19000e1421030443241ed05aafa16b87dc7135b6fad806abd522e63c000a3c89b906be2c92d85837a0b120553497aae0cdd8ead4dba0003b3c7b00004e82a05dadbd602dfd9ab38af9bf4cf9b5671c9702910adaff0000003fc65fcd7000000a90a85000b0c98c47fd187b253753200011000000096724303a5b5960c0a4e31697d360b3e35b29dcd6d84d7c8408c563692695df7756379d8cbc9e91605eca427b461b6f569650d19d4e1a601babba
  | 14 => 0x4b0000cf04d393024f0008f67ff8ff000000a68de20000000000006484e90007380003ff00091366d4458400f425f14501c0002d3b517547ad0ff2d20378f54ce622009a2b9744e54d500000000000036e000bed8f85006a07110004318ab52a98f2c145a45c0003cc06c80385e13f0003d28202f8cb507eca09ec48c8c56ab308aa81bd2ac5cb773bbb000306000000b64c94a286f01c9325cacb662ea3b5027a01cfeb244871a217443dade2ba2dada884257c00200027000030700087a00000051f000000d5199933d65b28d4953293d6d2c39f3417350001125b8000381bd3419d7306da360005464647eb0001b25f4d7d82b31bc2e26d7c70e26acd883de1f8a04b70c096dd3123a017f90523d8d9dfc0328cabd000061f5a720b000054a3d020000666000254827c30000000245223c90b4c1394c86e3389d458c0d5779a6d533ba31441a811f900058f97a9189a44e79ce000dbe0ea0006b7db4be074f8a80995b70006530bf38300041479fcf10005ef48f7080000592422e80140009b3646b2c0001dc04d8c900059f63f53f180db664c0008be4db000459231ad60006628db00000000073a000691067c232fc08430500016f34b27ccf5af251e000000c7c1cea384d7ab04b548adc06e412f1b960241f2282bcb92d0d673a652c8b0069a1db5f70004d242094f48e08d34d8bc190d20c206b4bdf692434baf0d28e78fb241a5305656b3504ca00012b576d7a9ac9dd2c5d5eb9ea773db99e97872bdd02a8aa2066e0c88a737000deb000ca233e7a095b0fdb7501308b000000ababcf46f00089900098dc0eb731229d50009763f981a000b0eb5327da5f30f71354e3e8426cad129654c070bb0009093f6d36cab87428cbd88c429f844da1cf40007282f15f2a1767bd2dd479fc3ce3e0b3f619000ad5a94df3817c78888055a96000d9f00059ab4904839c30d07d2b48410005d15af00017873d50c8e9cfa6fe87355b4802e1c6454b7ee6bc45fbf84bf19b3bd7b5a7159760eb573345299ee35699db1e45d6be3914d938417a7d000010b6600004700b5c43b21558cf666851a40cbd67d7dfa703c874a668edc6be34c6c1b83c483a8a686904bf6a378bb15c9ead0a7e2d507ca06970f3c1568b402a405b8333605716fb5e76f4476000878dfb9a9358111000000058000094091592403ae0d24000078725000000494000000240d413f15a8a2e33886378693252b58d1d62dc10dd7e0969556c36de7f762c13dbca651c0b7791521eeace80b2850760000000000000000001ef000caa2063180eb00038702d98806f21ce1287d18dcb7d5363d36cb78de6d82d1183edf91b103f30e6e018578c0000001c174a9a6881229382d69c7f1cd3577c493f5dc14366a94e927739a49485b72bc64bd71fb982c99b4b77a2d3a732aa2f2570006d0c
  | 15 => 0x62b5a7b0005db9878feb174f3b4fdaba0d85262d97c2e671a2a7858dd80003cf416d2100084638b82d2ae53ce27d1f34c8a3176d7646ebc14896c6c13d8da58c12a1e386bc4612534072179608a2624799592200017736b49d01bada0005ba9e05285ab8dd37fb55b96dec000000000c4571b000598ab658b038000849e2a5ea3a10fc41b3c80c10000008d36e9409c015ed656051e1567823c34938a065000cc900014a59dc0696ee28000a780000001c200023f000d1c0000001551b8c8c2de00066b93d000000000baa9cb68a0002d9000000bfc1f472d392000dfe6c78e5c1c9f33eb63ba869733376100e02cac0d0000000008fa8df08747d0005d700088fa4b7df0b392a13ac27156288cce586ba498b535a0f3a610c859a8d690938a8275db3079645bcd67f6a141bb68048bca31afd655a64c5b76317600b7d5964df980deeb4a5cc235a4c7680b6943a69211a6607309d907515772ae23471e8b0dc54990d6612465e49f42b95e822bc59e50e5130011db96c2730ac078ac5131da33a237e933286c5241a494a4480007ef000c5a000422000a05000000138b2799c2a182472c3d9153000c0c000cbf0000000000a4000000950ca500000000079140e7174568f3000366541c71625df6df07bd61e1d00000003c6e210000000000c2000bc00000000007d457890a687d9c604764a1081f4360001ff96f4be04fad1cff07be1f6f85e21c60005d38b4819363788a0352c0dc271000275b9b29700056e82322a65c000e1d741000d792f26eedbb5c2c892f92f0b8131373eb5d000bfbe11b9d490a11429924c178b22302188a939615b6bdbaed6785304291de236470001cf0002e36adbb03e10c60006407f217c861c2f3393744cd000aebc575125d9b135856750008ed8f709e109e180003a9bf31a9630de4795bf78c18ad3953648ef9170008ee733b399f700078e0009667d863ebe10b8921107c8655a96b1b3cc58452efd599f087ea61cc693cab9d6e252b83000119000b1d7d95802ee25ba1386699b1f7545cb9c705f91898776dbb18b88a7a80e1a379cc0019e793393372163c9b07993564dd46635ce1000296972a3243c89ec3f4dc9819e4d6ae1c00044636729048d7cccbdca9c3a7ed0001a16f6d080003ae36fa202ccb128dac2619c6f7c7a000cb162680187281354f1acbf58d142ada43e480a4e41419bd8e10c04da000000e0e322726d0b3c29b917b76e2b177774b11c8c306e0e47327a390802b60f0000be00000000000067a670440a5b7b316282e38f7b95991423f549b77f8a40002f58f95741fd77e3ec00083100027400000057f847a0e082bb8ad3b329b1b42219b2a0000a5000000000c2d08a000a40bad000c4e0000000180081943355500007be000000807000d3c85091c0002ed62b8f100075a71000
  | 16 => 0xda4a254996cacbe084a3000000000d00539116249641000c11c4b000d6cbb62b2000000123d56b90d44c0255e05cb5f7609b8a4e3b29027159fb13e87ba93d78650d6f74e6c92a55051c3b5a3718b7c1e0004a1000000074209bb70e1a309ed00020ecf8af80000000005de4fa0004670f97e4bf96a4c8d4638790fe00009f428ba75c44789939014f10007f116c026dd43e2000000d300006f1b47984517939a27b712fd00000082c000075664be8c3c92c314115a516f300000000000064f2b3cb3000d8a584780a5a0004f87fb1ad3bf18100068d8b9cfd35d0005674c16cc8670ab0cac8b0d47abbdb354a8f18356919719f9772f321ba543b9005cc32648bd45e0d85c3dcda398d654269e3d4bf226200c7a8854496945871c190e3c59da062709ae1edf700e5ffc6676c248951cde02cce536a2981e2d3436289f7e7700521bf02a31abbbf0950008e00c915835c000d5fafea4f253616abecaf91132ed918145adc9e28200003d00001f6369db2fadf85236d9577882acc00db3e000c5549c0edd2bdae8969c9d835142793b02c32bdc67a72a754694533701a56a9712045c10d93dc84f72f43f23dd42c9447c2343000723a3b3010006423e600071600057d964000751ab72cf000000000a48e1a956000c8f000435afb31c5b4b2fda3234000000cd317e0008b06a3825891000be76e16aec4228e4fc294c75870b8652567428700049abee26676f00041a4130000009ef56f0000003450000006ed4c3b250005bf0000009c156d00092f9527e1b50d2581e0dbaaa2a079dbe9d3a1dec3247e81cddc9c09ab996dad7198a5d8450702e5c79d23ed0007a2000a63c7d028bc97a10369d9582db358c02212ca640cbdb8b9c797c4f6b36ca2bed484c055c5c11266699aac6e64bd1d1825369d0000e1064e13622500018e99f321b934e0d196170c8826d167ba6d24f6326dffe25cd26593c3d2e3ea8c6cea76983ab5954dc797424f926540492524484b3fba7f8091d16e87bc6b624d02aa7c876552d77ba300016483b000ce09c607700000024b7097b74d8af4815bbdab432f589bcd0000000004ed1035bc00000012527e8d8a0964a4f45e41e541c8cf9a10004722220007222e20000000ee6ea655747220000000520a2c812b2d000998dd2a2900026e3ab010ba0e13c6ca182d80009416150000931dd4772f70839e37465ae00005a000a525e90001840000fb0002e983d00003551100000072aded84c015000000cfba5c00000017227fbfd63816ad9e000a6cce33ac05ec5e0000000009268989e60007349f90004371f003e0c7000da5064ad0000000127900000b0b5cd000513a47268b231480004059cc000559b8a071758398d33c46d3eaa420800000044c8ea6c4d0c609b7b554a4a3b816576392b7815ee00042579eb9a5d8acab14
  | 17 => 0x80000000009bf0000002d75837da128d3bd1ece27ac40a693893e227e57b61d7d497d287c46100021d745c8e00000000000000097e0002510a191000000000000000000051991b681a767af6d74f2c625620e6a568bf8809b20004f000060c9fe00008e0006f90af113b9f556d7b24c104bdc1d41b537c72e7141e70001df000740000b8baf3000644a9cc2c20fdde7fcd010000160004d62072d5000000000c4925e3bb4eead9000bd731608cd872e55e800b76b588cb81ca2602b716169550e173dbcc15000a1f00050b0392fe7e000061caf700000042729cd6800000038040bd39de186a0000008d40f6000000000080000000a15ab8327000bc2000488000000000cdb61d40f000000118757000324547000ce9d960b49c47c5ccc697834b4da7d482b28ac90e8e2912e997d7f661729ddf4589be7ecdca0006a287f57b3ca0002aade73a3353070c3b53e273320be4c219462cd42e629146000c33a000002a90000006fc0002dd9829164c22b8bb54b1311361b68117c7ead28a7db075caef4c98fca9e25da50de520d7f0923089d4d1fe2034921376439af8324029d64185acdbf992ba53d05c6bf13f0d8b0009659207a5000645d75a35c34000d26ccdce767d415000699d0e00039ea955eb3979ff04643ec1f2c2df2c8432bc9104acbe13c5d0db121e5791a87bf676a22d38a3a6a859ed5bc1abec9f577462f5b9b04000000c767ea6c04b4614ba10008d0b469faa5e0d3000000000bcbcc1a8c3a80005b1851a91b6c29381d0980000004fd0bc7d6000000d4200037e5dd32c58e9cd6a7c604122558ebce81f63332367067363b751c0001683b685c25ab6b1fc4c446005038828a9ca2328183d89626236b5d2acc2b36dc28b5b2e86f0f066510a11d4a56bb58763298a80cb3c30a22c91fb615e028f9b0759226081159755504300a0a1ae0a7017444ac87272fba1a7a6bbc0000e96037242815b6b7c00472f18c00046c00000037b46b2ce7c631a7f4cecb022af00042f0920000b134ac9d6ef303821d90748157000c14170000c99df48753510001d33f30a680293e215828894000aa7cc40002b6000bcc810ce4d324ac0000008393097aae1bafcc856b9b82b06a7917d77ca6b34f85d1058a1d618bad40a440443d1af1b943c525690d20cc24a709a05b322d7d1501c520009bb00033643947b1c02388ac2d1cd13af90c9a20001b4b347050003c7b919d10005275a20009da000ca86285260620001f39c8d2fb950005e68b8000cd094b7f800000021a000df5b6e959000c83dea000bdd67900095d4a90215ca75e6d60005d6d3790e0009d4cb04d16631925bb1759eb10811f5fed3d0a8857dc49751503e7d643230005183e99c57dcbd9000afdbc700000054400095a4b77f3d54d7180f4248ce13bb261e4cd5ceb000a08d6b0de6
  | 18 => 0x239085a559b5912000000d2934402f0008ecd4b936b5433f3dc7b0000e0d0d02122b9ae300089a000d7cb970005f50003fe368aed4d42ff0000000005300007760f700082900000065dd9b59c43aacfd220000009e2000d275d49de7cbbde52f92
  | _ => 0
def gbK3 : Nat → Nat
  | 0 => 0x269c00000002000000640800000000490000d1201128a06adcb80510804644ec319663980058023800e0000000000000034200000c2c8000000000d003f160250042f000c706000000027ae00000000020f3a3a6c000720002d5e0000000000000001200000000013013006d2c0aa27327000001f00149c0000002180a00002900540000000a008a58780000003d6f01130001200221111000320a84825846150c43a90805846150c43a908050c6154043a848258c6350441a908058c6350441a84835886250441aa08058862504418b0805d83250441a84864c83250441c90631c14154041ca0621c14154041a8482590644c431a9080590644c431a8484588624c431ac080588624c4318d0805d8424c431a8486508424c431c90641c13154031cc0621c13154031918805d54310c21a848458c6348421ac08058c63484218e0805d84348421a848650c4348421cc0631c12154021c19769c35410e30c29651c14210830c31651c14110430c61651c12108430990815c04310030c31769c35410610c51769c3530c610c61769c35208610c19651c14310c10c29651c14210810c49651c1320c810990835c041100109a0825c04110010990845c0310c0109c0825c0310c0109c0835c02108010
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 8 => 1
  | 7 => 22
  | 6 => 932
  | 5 => 4217
  | 4 => 1814
  | 3 => 41
  | _ => 0
def gbR (k i : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (i*5) 5
  | 7 => packedAt gbK7 (i*16) 16
  | 6 => packedAt gbK6 (i*27) 27
  | 5 => packedAt gbK5 (i*38) 38
  | 4 => packedAt gbK4 (i*49) 49
  | 3 => packedAt gbK3 (i*60) 60
  | _ => 0
def gbI (k h : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (6+((h/1+packedAt gbK8 (5+(h % 1)*1) 1) % 2)*1) 1
  | 7 => packedAt gbK7 (404+((h/13+packedAt gbK7 (352+(h % 13)*4) 4) % 66)*6) 6
  | 6 => packedAt gbK6 (27564+((h/600+packedAt gbK6 (25164+(h % 600)*4) 4) % 4354)*11) 11
  | 5 => packedAt gbK5 (179685+((h/2777+packedAt gbK5 (160246+(h % 2777)*7) 7) % 11498)*14) 14
  | 4 => packedAt gbK4 (97160+((h/1182+packedAt gbK4 (88886+(h % 1182)*7) 7) % 4256)*12) 12
  | 3 => packedAt gbK3 (2560+((h/25+packedAt gbK3 (2460+(h % 25)*4) 4) % 162)*7) 7
  | _ => 0
def gbPos : Nat → Bits
  | 0 => 0xffffffffffffffffc0fffffffffffffc3fffff
  | 1 => 0xfc07f01fff80ffffff03f07e0ffe0fffd11e3f
  | 2 => 0x7ffe03fff01fffffc007ff07ff07fe1e3c7
  | 3 => 0xfff800003ffffe03ffffff80007fff83fe03f8
  | 4 => 0xffffffffc0000003ffffffffff800003fffc00
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => 0x430114280922448002cb09610961084066cdb
  | 1 => 0xa952a4c5190e4891cb01542a8d2a8d69d1162d
  | 2 => 0xa2a4c289aa241d22d554084da44da472e1a346
  | 3 => 0x30c68b163448903b669a6d010871ce237a03b0
  | 4 => 0xc3070c183870e1c3b8e38e71ce010843bdd800
  | _ => 0
def gbAtlas : Atlas := ⟨8,rawDecor 31 gbPos gbNeg, 0xeaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880eaa8a880, gbN, gbR, (fun _ _ => 0), gbI⟩
end PEqualNP.Outside.L_meta_93363
namespace PEqualNP.Outside.L_meta_93363
open PEqualNP.Outside.L_meta_93363.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_8_0 : Interval gbAtlas 8 0 1 := block_range (n:=1) (by decide +kernel)
theorem allgb_8 : Interval gbAtlas 8 0 1 := bgb_8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_0 : Interval gbAtlas 7 0 22 := block_range (n:=22) (by decide +kernel)
theorem allgb_7 : Interval gbAtlas 7 0 22 := bgb_7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_0 : Interval gbAtlas 6 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_32 : Interval gbAtlas 6 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_64 : Interval gbAtlas 6 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_96 : Interval gbAtlas 6 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_128 : Interval gbAtlas 6 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_160 : Interval gbAtlas 6 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_192 : Interval gbAtlas 6 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_224 : Interval gbAtlas 6 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_256 : Interval gbAtlas 6 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_288 : Interval gbAtlas 6 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_320 : Interval gbAtlas 6 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_352 : Interval gbAtlas 6 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_384 : Interval gbAtlas 6 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_416 : Interval gbAtlas 6 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_448 : Interval gbAtlas 6 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_480 : Interval gbAtlas 6 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_512 : Interval gbAtlas 6 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_544 : Interval gbAtlas 6 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_576 : Interval gbAtlas 6 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_608 : Interval gbAtlas 6 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_640 : Interval gbAtlas 6 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_672 : Interval gbAtlas 6 672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_704 : Interval gbAtlas 6 704 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_736 : Interval gbAtlas 6 736 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_768 : Interval gbAtlas 6 768 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_800 : Interval gbAtlas 6 800 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_832 : Interval gbAtlas 6 832 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_864 : Interval gbAtlas 6 864 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_896 : Interval gbAtlas 6 896 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_928 : Interval gbAtlas 6 928 4 := block_range (n:=4) (by decide +kernel)
theorem allgb_6 : Interval gbAtlas 6 0 932 := (concat (concat (concat (concat bgb_6_0 (concat bgb_6_32 bgb_6_64)) (concat (concat bgb_6_96 bgb_6_128) (concat bgb_6_160 bgb_6_192))) (concat (concat (concat bgb_6_224 bgb_6_256) (concat bgb_6_288 bgb_6_320)) (concat (concat bgb_6_352 bgb_6_384) (concat bgb_6_416 bgb_6_448)))) (concat (concat (concat bgb_6_480 (concat bgb_6_512 bgb_6_544)) (concat (concat bgb_6_576 bgb_6_608) (concat bgb_6_640 bgb_6_672))) (concat (concat (concat bgb_6_704 bgb_6_736) (concat bgb_6_768 bgb_6_800)) (concat (concat bgb_6_832 bgb_6_864) (concat bgb_6_896 bgb_6_928)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_0 : Interval gbAtlas 5 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_32 : Interval gbAtlas 5 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_64 : Interval gbAtlas 5 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_96 : Interval gbAtlas 5 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_128 : Interval gbAtlas 5 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_160 : Interval gbAtlas 5 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_192 : Interval gbAtlas 5 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_224 : Interval gbAtlas 5 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_256 : Interval gbAtlas 5 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_288 : Interval gbAtlas 5 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_320 : Interval gbAtlas 5 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_352 : Interval gbAtlas 5 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_384 : Interval gbAtlas 5 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_416 : Interval gbAtlas 5 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_448 : Interval gbAtlas 5 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_480 : Interval gbAtlas 5 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_512 : Interval gbAtlas 5 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_544 : Interval gbAtlas 5 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_576 : Interval gbAtlas 5 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_608 : Interval gbAtlas 5 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_640 : Interval gbAtlas 5 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_672 : Interval gbAtlas 5 672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_704 : Interval gbAtlas 5 704 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_736 : Interval gbAtlas 5 736 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_768 : Interval gbAtlas 5 768 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_800 : Interval gbAtlas 5 800 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_832 : Interval gbAtlas 5 832 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_864 : Interval gbAtlas 5 864 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_896 : Interval gbAtlas 5 896 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_928 : Interval gbAtlas 5 928 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_960 : Interval gbAtlas 5 960 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_992 : Interval gbAtlas 5 992 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1024 : Interval gbAtlas 5 1024 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1056 : Interval gbAtlas 5 1056 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1088 : Interval gbAtlas 5 1088 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1120 : Interval gbAtlas 5 1120 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1152 : Interval gbAtlas 5 1152 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1184 : Interval gbAtlas 5 1184 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1216 : Interval gbAtlas 5 1216 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1248 : Interval gbAtlas 5 1248 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1280 : Interval gbAtlas 5 1280 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1312 : Interval gbAtlas 5 1312 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1344 : Interval gbAtlas 5 1344 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1376 : Interval gbAtlas 5 1376 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1408 : Interval gbAtlas 5 1408 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1440 : Interval gbAtlas 5 1440 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1472 : Interval gbAtlas 5 1472 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1504 : Interval gbAtlas 5 1504 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1536 : Interval gbAtlas 5 1536 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1568 : Interval gbAtlas 5 1568 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1600 : Interval gbAtlas 5 1600 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1632 : Interval gbAtlas 5 1632 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1664 : Interval gbAtlas 5 1664 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1696 : Interval gbAtlas 5 1696 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1728 : Interval gbAtlas 5 1728 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1760 : Interval gbAtlas 5 1760 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1792 : Interval gbAtlas 5 1792 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1824 : Interval gbAtlas 5 1824 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1856 : Interval gbAtlas 5 1856 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1888 : Interval gbAtlas 5 1888 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1920 : Interval gbAtlas 5 1920 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1952 : Interval gbAtlas 5 1952 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_1984 : Interval gbAtlas 5 1984 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2016 : Interval gbAtlas 5 2016 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2048 : Interval gbAtlas 5 2048 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2080 : Interval gbAtlas 5 2080 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2112 : Interval gbAtlas 5 2112 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2144 : Interval gbAtlas 5 2144 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2176 : Interval gbAtlas 5 2176 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2208 : Interval gbAtlas 5 2208 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2240 : Interval gbAtlas 5 2240 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2272 : Interval gbAtlas 5 2272 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2304 : Interval gbAtlas 5 2304 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2336 : Interval gbAtlas 5 2336 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2368 : Interval gbAtlas 5 2368 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2400 : Interval gbAtlas 5 2400 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2432 : Interval gbAtlas 5 2432 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2464 : Interval gbAtlas 5 2464 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2496 : Interval gbAtlas 5 2496 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2528 : Interval gbAtlas 5 2528 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2560 : Interval gbAtlas 5 2560 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2592 : Interval gbAtlas 5 2592 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2624 : Interval gbAtlas 5 2624 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2656 : Interval gbAtlas 5 2656 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2688 : Interval gbAtlas 5 2688 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2720 : Interval gbAtlas 5 2720 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2752 : Interval gbAtlas 5 2752 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2784 : Interval gbAtlas 5 2784 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2816 : Interval gbAtlas 5 2816 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2848 : Interval gbAtlas 5 2848 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2880 : Interval gbAtlas 5 2880 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2912 : Interval gbAtlas 5 2912 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2944 : Interval gbAtlas 5 2944 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_2976 : Interval gbAtlas 5 2976 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3008 : Interval gbAtlas 5 3008 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3040 : Interval gbAtlas 5 3040 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3072 : Interval gbAtlas 5 3072 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3104 : Interval gbAtlas 5 3104 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3136 : Interval gbAtlas 5 3136 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3168 : Interval gbAtlas 5 3168 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3200 : Interval gbAtlas 5 3200 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3232 : Interval gbAtlas 5 3232 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3264 : Interval gbAtlas 5 3264 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3296 : Interval gbAtlas 5 3296 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3328 : Interval gbAtlas 5 3328 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3360 : Interval gbAtlas 5 3360 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3392 : Interval gbAtlas 5 3392 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3424 : Interval gbAtlas 5 3424 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3456 : Interval gbAtlas 5 3456 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3488 : Interval gbAtlas 5 3488 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3520 : Interval gbAtlas 5 3520 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3552 : Interval gbAtlas 5 3552 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3584 : Interval gbAtlas 5 3584 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3616 : Interval gbAtlas 5 3616 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3648 : Interval gbAtlas 5 3648 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3680 : Interval gbAtlas 5 3680 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3712 : Interval gbAtlas 5 3712 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3744 : Interval gbAtlas 5 3744 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3776 : Interval gbAtlas 5 3776 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3808 : Interval gbAtlas 5 3808 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3840 : Interval gbAtlas 5 3840 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3872 : Interval gbAtlas 5 3872 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3904 : Interval gbAtlas 5 3904 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3936 : Interval gbAtlas 5 3936 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_3968 : Interval gbAtlas 5 3968 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4000 : Interval gbAtlas 5 4000 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4032 : Interval gbAtlas 5 4032 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4064 : Interval gbAtlas 5 4064 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4096 : Interval gbAtlas 5 4096 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4128 : Interval gbAtlas 5 4128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4160 : Interval gbAtlas 5 4160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_4192 : Interval gbAtlas 5 4192 25 := block_range (n:=25) (by decide +kernel)
theorem allgb_5 : Interval gbAtlas 5 0 4217 := (concat (concat (concat (concat (concat (concat (concat bgb_5_0 bgb_5_32) (concat bgb_5_64 bgb_5_96)) (concat (concat bgb_5_128 bgb_5_160) (concat bgb_5_192 bgb_5_224))) (concat (concat (concat bgb_5_256 bgb_5_288) (concat bgb_5_320 bgb_5_352)) (concat (concat bgb_5_384 bgb_5_416) (concat bgb_5_448 bgb_5_480)))) (concat (concat (concat (concat bgb_5_512 bgb_5_544) (concat bgb_5_576 bgb_5_608)) (concat (concat bgb_5_640 bgb_5_672) (concat bgb_5_704 bgb_5_736))) (concat (concat (concat bgb_5_768 bgb_5_800) (concat bgb_5_832 bgb_5_864)) (concat (concat bgb_5_896 bgb_5_928) (concat bgb_5_960 (concat bgb_5_992 bgb_5_1024)))))) (concat (concat (concat (concat (concat bgb_5_1056 bgb_5_1088) (concat bgb_5_1120 bgb_5_1152)) (concat (concat bgb_5_1184 bgb_5_1216) (concat bgb_5_1248 bgb_5_1280))) (concat (concat (concat bgb_5_1312 bgb_5_1344) (concat bgb_5_1376 bgb_5_1408)) (concat (concat bgb_5_1440 bgb_5_1472) (concat bgb_5_1504 bgb_5_1536)))) (concat (concat (concat (concat bgb_5_1568 bgb_5_1600) (concat bgb_5_1632 bgb_5_1664)) (concat (concat bgb_5_1696 bgb_5_1728) (concat bgb_5_1760 bgb_5_1792))) (concat (concat (concat bgb_5_1824 bgb_5_1856) (concat bgb_5_1888 bgb_5_1920)) (concat (concat bgb_5_1952 bgb_5_1984) (concat bgb_5_2016 (concat bgb_5_2048 bgb_5_2080))))))) (concat (concat (concat (concat (concat (concat bgb_5_2112 bgb_5_2144) (concat bgb_5_2176 bgb_5_2208)) (concat (concat bgb_5_2240 bgb_5_2272) (concat bgb_5_2304 bgb_5_2336))) (concat (concat (concat bgb_5_2368 bgb_5_2400) (concat bgb_5_2432 bgb_5_2464)) (concat (concat bgb_5_2496 bgb_5_2528) (concat bgb_5_2560 bgb_5_2592)))) (concat (concat (concat (concat bgb_5_2624 bgb_5_2656) (concat bgb_5_2688 bgb_5_2720)) (concat (concat bgb_5_2752 bgb_5_2784) (concat bgb_5_2816 bgb_5_2848))) (concat (concat (concat bgb_5_2880 bgb_5_2912) (concat bgb_5_2944 bgb_5_2976)) (concat (concat bgb_5_3008 bgb_5_3040) (concat bgb_5_3072 (concat bgb_5_3104 bgb_5_3136)))))) (concat (concat (concat (concat (concat bgb_5_3168 bgb_5_3200) (concat bgb_5_3232 bgb_5_3264)) (concat (concat bgb_5_3296 bgb_5_3328) (concat bgb_5_3360 bgb_5_3392))) (concat (concat (concat bgb_5_3424 bgb_5_3456) (concat bgb_5_3488 bgb_5_3520)) (concat (concat bgb_5_3552 bgb_5_3584) (concat bgb_5_3616 bgb_5_3648)))) (concat (concat (concat (concat bgb_5_3680 bgb_5_3712) (concat bgb_5_3744 bgb_5_3776)) (concat (concat bgb_5_3808 bgb_5_3840) (concat bgb_5_3872 bgb_5_3904))) (concat (concat (concat bgb_5_3936 bgb_5_3968) (concat bgb_5_4000 bgb_5_4032)) (concat (concat bgb_5_4064 bgb_5_4096) (concat bgb_5_4128 (concat bgb_5_4160 bgb_5_4192))))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_0 : Interval gbAtlas 4 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_32 : Interval gbAtlas 4 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_64 : Interval gbAtlas 4 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_96 : Interval gbAtlas 4 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_128 : Interval gbAtlas 4 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_160 : Interval gbAtlas 4 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_192 : Interval gbAtlas 4 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_224 : Interval gbAtlas 4 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_256 : Interval gbAtlas 4 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_288 : Interval gbAtlas 4 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_320 : Interval gbAtlas 4 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_352 : Interval gbAtlas 4 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_384 : Interval gbAtlas 4 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_416 : Interval gbAtlas 4 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_448 : Interval gbAtlas 4 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_480 : Interval gbAtlas 4 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_512 : Interval gbAtlas 4 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_544 : Interval gbAtlas 4 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_576 : Interval gbAtlas 4 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_608 : Interval gbAtlas 4 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_640 : Interval gbAtlas 4 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_672 : Interval gbAtlas 4 672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_704 : Interval gbAtlas 4 704 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_736 : Interval gbAtlas 4 736 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_768 : Interval gbAtlas 4 768 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_800 : Interval gbAtlas 4 800 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_832 : Interval gbAtlas 4 832 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_864 : Interval gbAtlas 4 864 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_896 : Interval gbAtlas 4 896 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_928 : Interval gbAtlas 4 928 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_960 : Interval gbAtlas 4 960 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_992 : Interval gbAtlas 4 992 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1024 : Interval gbAtlas 4 1024 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1056 : Interval gbAtlas 4 1056 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1088 : Interval gbAtlas 4 1088 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1120 : Interval gbAtlas 4 1120 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1152 : Interval gbAtlas 4 1152 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1184 : Interval gbAtlas 4 1184 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1216 : Interval gbAtlas 4 1216 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1248 : Interval gbAtlas 4 1248 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1280 : Interval gbAtlas 4 1280 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1312 : Interval gbAtlas 4 1312 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1344 : Interval gbAtlas 4 1344 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1376 : Interval gbAtlas 4 1376 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1408 : Interval gbAtlas 4 1408 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1440 : Interval gbAtlas 4 1440 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1472 : Interval gbAtlas 4 1472 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1504 : Interval gbAtlas 4 1504 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1536 : Interval gbAtlas 4 1536 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1568 : Interval gbAtlas 4 1568 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1600 : Interval gbAtlas 4 1600 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1632 : Interval gbAtlas 4 1632 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1664 : Interval gbAtlas 4 1664 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1696 : Interval gbAtlas 4 1696 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1728 : Interval gbAtlas 4 1728 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1760 : Interval gbAtlas 4 1760 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_1792 : Interval gbAtlas 4 1792 22 := block_range (n:=22) (by decide +kernel)
theorem allgb_4 : Interval gbAtlas 4 0 1814 := (concat (concat (concat (concat (concat bgb_4_0 (concat bgb_4_32 bgb_4_64)) (concat (concat bgb_4_96 bgb_4_128) (concat bgb_4_160 bgb_4_192))) (concat (concat bgb_4_224 (concat bgb_4_256 bgb_4_288)) (concat (concat bgb_4_320 bgb_4_352) (concat bgb_4_384 bgb_4_416)))) (concat (concat (concat bgb_4_448 (concat bgb_4_480 bgb_4_512)) (concat (concat bgb_4_544 bgb_4_576) (concat bgb_4_608 bgb_4_640))) (concat (concat bgb_4_672 (concat bgb_4_704 bgb_4_736)) (concat (concat bgb_4_768 bgb_4_800) (concat bgb_4_832 bgb_4_864))))) (concat (concat (concat (concat bgb_4_896 (concat bgb_4_928 bgb_4_960)) (concat (concat bgb_4_992 bgb_4_1024) (concat bgb_4_1056 bgb_4_1088))) (concat (concat bgb_4_1120 (concat bgb_4_1152 bgb_4_1184)) (concat (concat bgb_4_1216 bgb_4_1248) (concat bgb_4_1280 bgb_4_1312)))) (concat (concat (concat bgb_4_1344 (concat bgb_4_1376 bgb_4_1408)) (concat (concat bgb_4_1440 bgb_4_1472) (concat bgb_4_1504 bgb_4_1536))) (concat (concat (concat bgb_4_1568 bgb_4_1600) (concat bgb_4_1632 bgb_4_1664)) (concat (concat bgb_4_1696 bgb_4_1728) (concat bgb_4_1760 bgb_4_1792))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_0 : Interval gbAtlas 3 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_32 : Interval gbAtlas 3 32 9 := block_range (n:=9) (by decide +kernel)
theorem allgb_3 : Interval gbAtlas 3 0 41 := (concat bgb_3_0 bgb_3_32)
theorem allgb : ∀ k ≤ 8, ∀ i < count gbAtlas k, checkRow gbAtlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact allgb_3 i (by omega) hi
  · exact allgb_4 i (by omega) hi
  · exact allgb_5 i (by omega) hi
  · exact allgb_6 i (by omega) hi
  · exact allgb_7 i (by omega) hi
  · exact allgb_8 i (by omega) hi
def Complete (g : Atlas) := ∀ k ≤ top g, ∀ i < count g k, checkRow g k i = true
theorem frozen {g : Atlas} {p n} (ready : Ready g p n) (complete : Complete g)
    (atRoot : vals g (top g) 0 = roots g) (row : 0 < count g (top g))
    (xs : List (Sig × Row × Row)) (pr : proper (target g))
    (test : checkEssential (target g) (roots g) xs=true) (names : xs.map Prod.fst=roots g) :
    Lower true (roots g) (target g) (top g+1) := by
  apply lower_impossible pr (essential_plain test).1 (essential_plain test).2
  · intro a ha
    exact essential_ok test a (List.mem_toFinset.mpr (names ▸ ha))
  · rw [←atRoot]
    exact checked ready _ complete 0 row

theorem boundgb (cert : Complete gbAtlas) : Lower true (roots gbAtlas) (target gbAtlas) 9 := by
  have ready : Ready gbAtlas (asRow gbPos) (asRow gbNeg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 6, 7),(inputs.getD 1 zero, 5, 7),(inputs.getD 2 zero, 3, 7),(inputs.getD 3 zero, 3, 11),(inputs.getD 4 zero, 3, 19)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
def fullRoots : List Sig := [inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 3 zero,inputs.getD 5 zero,inputs.getD 4 zero]
def fullWord : Sig := 0xeae8eae8eaa8a880eae8eae8eaa8a880eae8eae8eaa8a880eae8eae8eaa8a880eae8eae8eaa8a880eae8eae8eaa8a880eae8eae8eaa8a880eae8eae8eaa8a880
theorem fullBound (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 10 := by
  have low := boundgb certgb
  have lift := lift_ok (u:=true) (ms:=fixRows 32 0) (raw:=fullRoots) (T:=fullWord) (xs:=[(inputs.getD 5 zero,3,35)]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([(inputs.getD 5 zero,3,35)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 1 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (3941132968 * 2 ^ 32 + 3941116032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sample6 (r : Row) (i : Fin 6) := bit r (fullRoots.getD i.val zero)
theorem table6 : ∀ r, posted (sample6 r) = bit r fullWord := by decide +kernel
theorem raw6 : List.ofFn (fun i : Fin 6 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval6 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample6 r) = fullRoots.map (bit r) := by rw [←raw6,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample6 r)).trans (table6 r)
theorem binaryLower (low : Lower true fullRoots fullWord 10)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 10 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_93363.Model.Repr at out
  rw [nrm_id (by decide +kernel : bit 0 fullWord=false)] at out
  obtain ⟨k,S,hk,run,sub⟩ := extractPlan gs fullRoots legal (by simp) pg (out.resolve_right (fun h => h pg))
  rw [nrm_map (by decide +kernel : fullRoots.all plainWord=true)] at sub
  have rr := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have supplied : supply true (fullRoots.map observe) (S.toList.map observe) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q,B,hr,hit,hq⟩ := contraction (observe_proper pg) rr _ Reach.start supplied
  have bound := low q B hr hit
  omega

def mono : List Gate := [⟨.or,[0,4]⟩,⟨.and,[1,2]⟩,⟨.or,[1,2]⟩,⟨.and,[8,6]⟩,⟨.or,[4,5]⟩,⟨.and,[3,10]⟩,⟨.or,[9,11]⟩,⟨.or,[3,10]⟩,⟨.and,[0,13]⟩,⟨.or,[14,7]⟩,⟨.and,[15,12]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [mono, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem monoEval : ∀ x, Circuit.eval ⟨mono,16⟩ (List.ofFn x) = posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord 10) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132968 * 2 ^ 32 + 3941116032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3941116032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  obtain ⟨⟨gs, o⟩, legal, hsize, correct⟩ := hs
  by_cases clean : ∀ g ∈ gs, g.op ≠ GateOp.not
  · refine ⟨⟨gs, o⟩, ?_, hsize, correct⟩
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    refine ⟨?_, len⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op ⊢
    exact op.elim Or.inl (fun h => Or.inr (h.resolve_right (clean g hg)))
  · push Not at clean
    obtain ⟨a, ha, hop⟩ := clean
    have lo := binaryLower low gs o legal (fun x => correct x)
    have less : gs.countP (fun g => !isNot g) < gs.length := by
      by_contra! bad
      have e := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot, hop] at e
    refine ⟨⟨mono, 16⟩, monoShape, ?_, fun x => monoEval x⟩
    change mono.length ≤ s
    have hm : mono.length = 11 := rfl
    change gs.length ≤ s at hsize
    omega
end PEqualNP.Outside.L_meta_93363

open PEqualNP.Outside.L_meta_93363 in
theorem PEqualNP.Outside.L_meta_93363 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132968 * 2 ^ 32 + 3941116032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3941116032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  solve (fullBound allgb)

