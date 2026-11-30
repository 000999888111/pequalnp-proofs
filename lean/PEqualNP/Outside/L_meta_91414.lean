import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91414_aux

-- The signed live-wire search, its checker and the input-fixing lift are the ones of the merged L_meta_15895 (same repository,
-- Apache-2.0), which copies them from the merged L_meta_10856, following L_meta_8453 and L_meta_1667.
namespace Model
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

-- The nine input words of the source, written without long numerals: `wide c` repeats the 64-bit table c eight times.
def wide (c : Nat) : Sig := BitVec.ofNat 512 (c * ((2 ^ 64 + 1) * (2 ^ 128 + 1) * (2 ^ 256 + 1)))
def inputs : List Sig := [wide 0xaaaaaaaaaaaaaaaa,wide 0xcccccccccccccccc,wide 0xf0f0f0f0f0f0f0f0,wide 0xff00ff00ff00ff00,wide 0xffff0000ffff0000,wide 0xffffffff00000000,BitVec.ofNat 512 ((2 ^ 64 - 1) * 2 ^ 64 * ((2 ^ 128 + 1) * (2 ^ 256 + 1))),BitVec.ofNat 512 ((2 ^ 128 - 1) * 2 ^ 128 * (2 ^ 256 + 1)),BitVec.ofNat 512 ((2 ^ 256 - 1) * 2 ^ 256)]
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


end Model

open Model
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

def mirrorSteps : List Move := []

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

-- New here: the tables of the search (the states with k gates left, each as the gates that lead to it from the inputs, and a
-- perfect hash from the key of a state to its row), kept in words of 64 bits; the sample pairs; the lift; the AND/OR circuit.
def join (l : List Nat) : Nat := l.foldr (fun w acc => w + 0x10000000000000000 * acc) 0
def gbK7w0 : Nat := join [0x1f]
def gbK7 : Nat → Nat
  | 0 => gbK7w0
  | _ => 0
def gbK6w0 : Nat := join [0xff10fe10fd10fc10,0xff20fe20fd20fc20,0xff30fe30fd30fc30,0xff40fe40fd40fc40,0xff21fe21fd21fc21,0xff31fe31fd31fc31,0xff41fe41fd41fc41,0xff32fe32fd32fc32,0xfe42fd42bd42fc42,0xbd43fc43ff42bf42,0xff43bf43fe43fd43,0x3266f003004a0680,0xa70600f80002001b,0x5080001c59a56749,0x85c00c3844496503,0x93c41180009470f4,0x3000050000085512,0x80c120c041000aa9,0x14]
def gbK6 : Nat → Nat
  | 0 => gbK6w0
  | _ => 0
def gbK5w0 : Nat := join [0x43ea20087c44010,0xc4010fd08021f910,0x17e51042fca0087d,0x4086fd0810dea102,0xea90216d52042f8a,0x42dca4087b54810b,0x4810f7290217e520,0xbf430437a86085fd,0x85754c10be29821,0x29821dd53042faa6,0x3bca6085f94c10af,0x10be2a0217f5304,0xd54042faa8084f55,0x85f950109f2a021b,0x82217f540437ca80,0xf240887ec4110fb0,0x10fc98221fa20443,0x40443f280887e8c1,0x7d88510fa90a21fa,0xa21f631443ea6288,0xa84887d90510faa0,0xbe29221bf424437,0x2442fca4885f5491,0xfd0d10dea1a217f5,0x217d53442f8a6886,0xa8885fd4d10bf29a,0xde2a2217c5444278,0x442fca8885f55110,0xd5110bfaa2213f54,0x1fb10843ee21086f,0x1087e88210fc9042,0xca0421fa30843f26,0x42fca1087e90210f,0xa10dea14217d518,0x7d52842f8a5086fd,0x85fd4a10bf29421,0x29c21bf438437a87,0x2fca7085f54e10be,0x210be2a4217f5384,0xf54842fca9085f55,0x87d88710fa90e217,0xe21f631c43ea638,0x7a85887d90710faa,0x10be29621bf42c43,0x52c42fca5885f54b,0x6fd0f10dea1e217f,0xe217d53c42f8a788,0x8a9885fd4f10bf29,0xbf2a6217d54c42f,0x83da40105fd531,0xbc8020fd10041f92,0x417551082fca0107,0xa2107d54420bea88,0xfb288417e51082ec,0x837e84106f50820,0xd0c20dea18417e52,0x15d53082f8a6106f,0x6107754c20bea984,0xf298417e53082bca,0x82f8a8105fd4c20e,0x5020beaa0413d540,0x7e540827ca8106f5,0x905fd5020df2a041,0x98241fb20483dc40,0x3da42907e8c120fc,0x520be28a41ef2148,0xe32483da64905fd4,0x6f50920d6a1241e,0x1241ee42483da849,0x7e86906f50d20dfa,0x20bea9a417c53483,0x54482fea6905f94d,0x5f95120beaa2417c,0x441ef20882fea890,0x461107e4c220fd90,0xbea8c417e50883f,0x28837a85105f9462,0xf50e20bea9441bf4,0x417c538837e87106,0xa7105f94e20bea9c,0xbeaa4417c54882fe,0xc82fea9105f95220,0x54720f790e41ed21,0x1ed32c82fca3905f,0x5906b50b20f71964,0x721641ed42c837a8,0x837a87906fd0b20f,0x4f20be29e41bf43c,0x7f53c82fca7905f5,0x904f55320be2a641,0x2a641bd54c82faa9,0x37ca9905f953209f,0x30ee980617f54c8,0xf300c3f460187e4c,0x85d54430bf28061d,0x8861f5510c2faa21,0xeca2185f94430bb2,0x30dfa1061bd420c3,0x520c2faa4185b548,0x5f94830b729061ed,0x861bd430c3dca418,0x8a8185f94c30dfa1,0xbeaa0613d540c2f,0x40c27ca8186f5503,0xfd5030df2a0617e5,0x61fb304c3bc60985,0xa29877cc530ee98a,0xee992617f514c2f8,0x4c37a849877cc930,0xd4930be29261bf42,0x1bd434c33a86985f,0x6987790d30eea1a6,0xeaa2617c544c37e8,0xc2fea8985f95130b,0x4230fd98461df308,0x7e518c2faa3185f9,0x186fd0a30dea1461,0xa1c617e528c2faa5,0x2faa7186fd0e30de,0x230beaa4617c548c,0xd31cc2fea9185f95,0x85f54730ef98e61d,0x9661dd32cc2fca39,0x7e85986f50b30ef9,0x30bf296617d52cc3,0x43cc37a87986750f,0x6fd0f30ef21e61dd,0x6613d54cc2f8a998]
def gbK5w1 : Nat := join [0xca9986f55330beaa,0xdf2a6617e54cc27,0x1037a80205fd533,0xfd0040fd20081f94,0x81bc41102fca0206,0xa2205d54440df208,0xbb28881f551102fa,0x103eca2205f94440,0x54840dfa1081bd42,0x1ed52102faa4205b,0x4205f94840b72908,0xfa1881bd43103dca,0x2faa6205754c40d,0x4c40af29881dd531,0x7e54103bca6205f9,0xa07ed0140df20281,0x28a81bf415037a82,0x37a84a05fd4540be,0x940be29281bf4250,0xf435037a86a05fd4,0x5fd4d40be29a81b,0x8481fb409037e812,0x7c83206f10640bf2,0x40bf28c817d51903,0x529037e85206f50a,0x6f50e40bf294817d,0xc817d539037e8720,0xa83a05f55240bf29,0xbea8e81bf41d037,0x2d037a85a05f9474,0xf94b40bea9681bf4,0x81bf43d037a87a05,0xa010df94f40bea9e,0xfca80437d50086f2,0x86fca010de94021,0x48421f690843fa50,0x3ef21087ec4210fd,0x410ef50821bf2884,0xea18437e520877e8,0x86f8a610efd0c21d,0x4c21bea98435d530,0x7e53086bca610f75,0x10dfd4c21ef29843,0xaa0433d54086f8a8,0x67ca810ef55021be,0x21df2a0437e5408,0xf50486f8a090dfd5,0xfdc8521f710a437,0x9243f631487ea629,0x5a8490fb8c921f69,0x21f6a1243bd42487,0x434877e8490fb909,0xdf14d21dfa1a43bd,0xa437e53486faa690,0xaa890df15121bfa9,0x1bfaa2437e54486f,0x1886fca110df5422,0xd4c621fb90c43ef2,0x437e51887ec6310f,0xa510efd0a21dea14,0xdfa1c43bd43886fa,0x886faa710df14e21,0x15221bfa9c437e53,0x37e54886faa910df,0x190df54321bfaa44,0x719643ed32c86fca,0x877a8590eb50b21f,0xb21f721643ed42c,0xbf43c877a8790efd,0x90df54f21be29e43,0x2a6437f53c86fca7,0x6faa990cf55321be,0x3219f2a643bd54c8,0xf54c877ca990df95,0x8df54031bca80637,0x80637a500c7f2a01,0xba6218fe94031bf2,0x31fb18863f5310c7,0x420c6fca218f7cc4,0xdb54831dfa1063bd,0x63ed520c6faa418,0xca418df94831b729,0x1dfa1863bd430c7d,0x40c6f8a818df94c3,0xf55031beaa0633d5,0x637e540c67ca818e,0xa098dfd5031df2a0,0xef18a637f504c6f8,0x4c7ba6498fdcc531,0xd0931dea1263df32,0x37f524c6f8a498ef,0x698ef50d31cea1a6,0xfa1a63de434c7ba8,0xc6faa898df15131d,0x4231bfaa2637e544,0xdf318c6fca118df5,0x18df94631fb98c63,0xa9463bf428c77a85,0x77a8718df94a31be,0x231bea9c63bf438c,0xe548c6faa918df15,0x8df54331bfaa4637,0x9663dd32cc6fca19,0x7e8598ef50b31ef9,0x31bf296637d52cc7,0x43cc77a8798e750f,0xefd0f31ef21e63dd,0x6633d54cc6f8a998,0xca998ef55331beaa,0x1df2a6637e54cc67,0x106f2a020dfd533,0xe94041fca80837d5,0x83fa50106fca020d,0x8220fd50441dea08,0xbf28883bf41107ec,0x1077e8420ef50841,0x54841bea90836d52,0x37e52106dca420fb,0x620ef50c41f72908,0xea98835d531077e8,0x6bca620f754c41b,0x5041ef298837e531,0x7f50506f8a0a0df9,0xa0fdd0541df20a83,0x29283bf425077a84,0x77a86a0dfd4941be,0xd41be29a83bf4350,0xe50906faa120dfd4]
def gbK5w2 : Nat := join [0xfdd0641dfa0c837,0x1483bd42906fca32,0xfca520df54a41dfa,0x41dfa1c83bd43906,0x54906fca720df54e,0xdf94341bea86837d,0x683bf42d077a85a0,0xa87a0df94b41bea9,0x1bea9e83bf43d077,0xcaf2a0195f94f4,0xe94032fca80657d5,0x65fa500cafca0195,0xa2195f54432baa88,0xbf2886576510cbea,0xcb9a64197d94432,0x8c832f699065dd32,0x5ad420cbbe64197b,0x4197b50832dea106,0xf29065bf420cbdc8,0xcb7a86196750c32b,0xc32ef21865dd430,0x7c540cafca6196fd,0x195f550329eaa065,0x2a0653e540cb7aa8,0xafea8196f95032bf,0x532bfa82657c504c,0xe324cafea2995f14,0x96f50932f799265d,0x1a65bd434cb7e849,0x7aa8995f15132dfa,0x32deaa2657d544ca,0x544cafca8994f951,0x5f54232bfaa265be,0xc657d518cafca119,0xe651977cca32bf28,0x2dfa1465bd428cbd,0x38cb3a87195f94a3,0x790e32eea1c65bd4,0x657d538cb7e87197,0xa9194f55232be2a4,0x9f2a465bd548cafa,0x8cb7ca9195f95232,0x94332bea86657f54,0x57e51ccafaa3995f,0x5996f50b32d6a166,0xfa1665ee42ccbda8,0xcb7e87996f50f32d,0x53329eaa6657c54c,0x3e54ccb7aa9995f5,0x996f95332bf2a665,0x280857d5010afea9,0xafca2215f54442bf,0x842f6a1085bd4210,0xe5210b7e84217b90,0x16fd0c42dea18857,0xa0857e5310afaa62,0x78a0a15f950429f2,0x42df28285bd5050b,0x5150b78a2a16fd41,0x6fd4542df28a85bd,0xa85bf5250b5ea4a1,0xca6a16f54d42de29,0x2dfa9a853f5350b7,0x150afea0a15f1414,0xf90942bfa8a857c5,0x85bc4350bde84a16,0x86a16f90d42dea1a,0xbfa9a857c5350b7e,0x90afca1215f54242,0xd0a42bf28c857d51,0x57e5290bde85216f,0x7216fd0e42dea1c8,0xeaa4857e5390afaa,0xb78a1a15f552429,0x4342df28685bd50d,0xbd51d0b78a3a16fd,0xa16fd4742df28e85,0xa9e851d53d0b78a7,0xb7aa7a16754f429e,0xf42df29e859e53d0,0xe50d0afaa1a16fd4,0x15f94742bea8e857,0x1e85bd43d0b7887a,0xbaa7a16fd0f42df2,0x42eea9e857d53d0a,0x53d0afca7a15794f,0xdf94043bea8087de,0x877e5110efaa221,0xa8621df94843bea9,0x3ef21887dd4310f7,0x410efca621efd0c4,0xf14143bf2a0873e5,0x87be5050f7aa0a1e,0xa2a1ef14543dfa82,0xdfa8a87be5150f7a,0x50f7aa4a1ef14943,0xd49439fa9287be52,0x7bf5350f3ea6a1ef,0x2a1dfd4143be2828,0xe292877f5150ef8a,0xf7c86a1dfd4943b,0x4243bea8487df435,0x7e5190efaa321df9,0x21df94a43bea9487,0x29c87df4390f7e87,0xefaa921cf55243bf,0x343dea8687bc50d0,0xc51d0f7ea1a1ef94,0x1ef94743dea8e87b,0x9687bc52d0f7ea3a,0x5aa5a1cf54b4396a,0x43d729687bd52d0f,0x50d0f7ea5a1ef94b,0xdf54743bf286877d,0x6876d52d0efca3a1,0xca5a1fb54b43bea9,0xf7296877e52d0ed,0x200104120001,0x18e020e0008f0c20,0xa0000b000830132,0x10804016064810a,0xc2003e101004c080,0x2043800c04001061,0x2000001a682090,0xa1654307023c90,0x1400100009000020,0x14d8780024c08000,0xe080040004080]
def gbK5w3 : Nat := join [0x22a0421b042cd,0x3800404e09040,0xc0004284200038b0,0x2850a0c03400c808,0x30a04000100c,0x320078c00601810a,0x8904001830208d09,0xc1801e4410436181,0x398041c00f063,0xa22343861009c870,0x880000296080c29,0x1839402100020000,0x24300280001740,0x102001000ea4f06,0x88c0c00eb104000,0x4180924801917021,0xe002852f022d5800,0x48206042171c6400,0xc09a14081003210,0x47c001c80400416,0x89870200900,0x87d36c3b869cc108,0x372850000f537ad2,0x941b82884d4390d8,0xeb000184000,0xa2215d67e19b98b0,0x6d41a8005d4d586,0x1854e4000000eb00,0x32c864b3,0x4000000000000106,0xeaa26000000eb9,0x122e4cc002950000,0xc838001549541f90,0x61c0003a2614c810,0x1640a0017fab6,0x1cc000950948c4,0xb0006860000031c0,0xc0e00032647c408f,0xa4427e000e009d4a,0x908110ee584000cd,0x1b5f849d8395314a,0x228000000003,0x2690064000250000,0x5690d2000d98e486,0x2e4c8c0015237e71,0x569236069c4beb59,0xb887c30b40178a95,0xfb2b25accc002076,0xc3fc0004468816c4,0x349cd5e,0xa41a9b6450000000,0x7d2a200038283576,0xdd8821c21a000002,0x67a0013aa9b28cb,0x91f8000204800f00,0x1387c4e80004bec7,0x2fc0ddab800,0xd4001979a6000d04,0x1e450c03c000ab3,0x42b8540a40001b40,0xa7847a1e41619a57,0x918d096218cb054,0xd9352c48631ee5a2,0x395ab2537cd38f58,0xc6b62383612f0723,0x8ca0472e6b89700d,0x5fa228b18561d0af,0x9215840400111a9f,0x367bc00116386b35,0x594131e0012ea762,0x43840028d00015d8,0x2a7000901b392b3c,0x6c8001e100032123,0x8204d5e6,0x2c07e8000,0xd3d89047e87c5020,0xd670e02e86b55eae,0x588000f0000b8,0x193532a58002d6,0xfeb1d8c80b4f2000,0x990000,0x65d57d8275863f00,0x20c0004e4602b04e,0x2d16f86b2ac000b8,0x6d225c118cd2a8,0xf57497744e77d570,0x42ecbd4598750aa4,0x4984621478d661c,0x4b4000848fb43018,0xa4b3200039115889,0x222bd1,0xe12631c3d1311e60,0xcc299caa832a2789,0xa0a0d4878439f445,0xbe91da5416ac85aa,0x52518611912331e6,0x99ad2633425a8d13,0x16c0c3c532ec330b,0xc7c9d33ba7a4f39c,0x290b04000e308029,0x9b0526702d89b9e0,0x288bdb30000000,0x124a80eca1b0,0x748001ba2847280,0x2ae0bc001c200,0xa858c00000007400,0xdb6e400149a593d0,0x187b971000000d98,0x5000ae0a1b650004,0xfa7400e454d704,0x15a124bfac046aa1,0x698ed3e6994f28df,0x6e491490f6398838,0x25c358d35459a34,0x6d44b632542f80,0x8004a6021809ab00,0xc50000770000006a,0x2550a001af878000,0x54881fc18e9fc371,0xe07a2c44300059ec,0x91c33a4f85a1552d,0x19676cd294d2388e,0xad00000000125ab1,0x2e7456e34b45ad40,0x93020009417413e3,0x435d2480060a0005,0xae54f6b28acae146,0x3159b169698000db]
def gbK5w4 : Nat := join [0x7e0007d4159f746c,0xfc000000a2c44002,0x43e418ccf0fe128c,0x80022a17a9ac9122,0x840cd06a6c20a97,0x1de5e485c00000,0x8a000d50002b8b4c,0x7a1554c001018004,0xed19aa00048e161a,0xa9c09c83ce410362,0x26c5b80060043d12,0xa310858480cf142,0x11c800408001048,0x1af65a0,0x9b12d930e4d0aa80,0x668751b58003005e,0x3586bc6194783b,0x406250ea4804c200,0x100055e99db780e6,0x44ca61450000011,0x24c5680852500000,0x2880002e475,0x939a1081000,0x4002600e2ac95b8,0x546ca88a0003688,0x19d8ec000d756300,0x3960003798320000,0x6b00011eaccbc800,0x3982e00061a948,0xf2f80ce8c0000000,0x604fd8001f09bd9,0x8000be6640100000,0x39c000000000000a,0xc5608640e7b0c25c,0x1468947060dcca5a,0x56d4690650685b6d,0x8b58124dab5c0000,0x426209218360a6c1,0x64a915f26749d316,0x168000c11e074a79,0xb82a170634148c11,0x2a5d08ac40680193,0x8e223e57d721a86e,0x7e4682a26629b928,0xd55e000133031216,0xf0000005fc649102,0xc15e7f40016d242a,0x4000f15b01209617,0x2bc4e126a7a14010,0x2d24f420d1cff178,0x648d000131294000,0xe8013769a0d890e0,0x65384d1da5a871c6,0x1a2100319700014,0x1740016400096c00,0x292a00000031d338,0x450922f36c5b8003,0xb4d4a1c8c8e54580,0x44681451c000de07,0x681954a9a2764a,0x3f0c413237800313,0x120010d2a417e5bc,0x1d20003d20b0,0xa44800064176a280,0x99f6a2000001c62b,0x4416c3605859a,0x8c00005c3e8f24b0,0x505d36d3400008d1,0x84e056d849493e0a,0x984c0962c03b02,0x7fd4eb6864e00,0x9e11d47821056000,0x303696d020192dc1,0x39d809e000000001,0x245411ed0a84617,0xa985904c02c96500,0xae4c8aac6dc95db0,0x661180f0e71675ba,0xa44285005a628660,0x400030d1481c5569,0x832aef0bc0b8a780,0x5a0ca15fa0863ebb,0x65af107c3bc06800,0xc21]
def gbK5 : Nat → Nat
  | 0 => gbK5w0
  | 1 => gbK5w1
  | 2 => gbK5w2
  | 3 => gbK5w3
  | 4 => gbK5w4
  | _ => 0
def gbK4w0 : Nat := join [0x910043b14244010,0x43615244010ecd,0x3e15244010dc5491,0x5244010f89491004,0x4010ec50d1004373,0xd454d10043b3434,0x54d1004371534401,0x10043d25344010f4,0x43315444010dcd4d,0x15444010dc551100,0x44010ec95110043b,0x10ec191100437354,0xcd9510043b364440,0x910043736544010b,0x43555344010d954,0x776544010cd55110,0x344010da54910042,0x10ce55110043595,0xbc586100427b6544,0x4e10043695284010,0x43395484010d65,0x36552c40109e5961,0x54c4010d554f1004,0x810cb5494204335,0xc754d420432e525,0x595420431e535081,0x420423f65508108f,0x432e52d0810cb54b,0xe53d0810c754f420,0xd0810a758f420431,0x108fd97420423d65,0xd984520427a60148,0xc520426e62148109,0x425e63148109758,0x3e64148108f59052,0x354810cb50d52042,0x810cb591520432f4,0xd354d520432e6454,0x51520434e5354810,0x20432e5454810cb5,0x32f4394810cb50e5,0x6494810cb5925204,0x48108f592520432e,0xd354e520423e649,0x552520434e539481,0x520432e5494810cb,0x425d63d48109b596,0xd64d48109798f520,0x50c108f993520423,0x10c794d430431d53,0xfd95430423d6550c,0xf43042ad62d0c108,0x431e53d0c10c754,0x3f65d0c108f59743,0x114c109e98053042,0xc109b58853042766,0x9798c530426e6214,0x90530423d6414c10,0x30431d6454c108f9,0x31d5454c10c79915,0x6494c10c79515304,0x4c10c7992530431d,0x8f992530423d649,0x952530431d5494c1,0x530425d6594c10c7,0x426e62d4c109b58b,0xe64d4c108f593530,0x150109e980540423,0x109b588540427661,0x758c540426e62150,0x540425e63150109,0x423f62550108f99,0x3d62950108fd8d54,0x5950108f58e54042,0x109b58b540423d6,0x9758f540426e62d5,0x85204425e63d5010,0x442f06148110f84,0x2786548110ea5092,0x614c110f44c53044,0xc110e650d30442f0,0xec5054044278654,0x19540442f0615011,0x40443b241901109e,0x42f06048510ce152,0x46548510e9509214,0x4c510bc181314427,0x109d195314439543,0xd19541442f060505,0x9424433454905109,0x4432e5250910cb54,0x3e65509108f19542,0x5d0910a758f42442,0x9108f997424423c6,0x9798c524425d6314,0x90524423d6414910,0x24425c63549108f9,0x23c645491097d8d5,0x64949108fd915244,0xd108f992524423d,0xc794d434431d535,0x995434423c6550d1,0x43442ad62d0d108f,0x423e65d0d108f197,0xe6214d109b588534,0x14d108f590534426,0x109b189534423e64,0xf191534426f6254d,0x2534423f6454d108,0x4423e6494d108f59,0x356115110ce58054,0x2151108b58854443,0x110cb588544423d6,0x8758c544432e6215,0x8c544423d6315110,0x44431e6315110c75,0x26e62151109b5885,0x63151109758c5444,0x5110ab588544425e,0x8f994544429d631,0x58b544423e649511,0x208423d63d51108f,0x4399434c210ea509,0xe5250a10cb549428,0x14a10a758f428432,0x109798c528425d63,0xf990528423d6414a,0x2528423d6494a108]
def gbK4w1 : Nat := join [0x8431d5350e108f99,0xad62d0e10c794d43,0x214e109b58853842,0xe108f590538426e6,0x8f592538423e6414,0x88548423e6494e10,0x48426e62152109b5,0x25e63152109758c5,0x434c710e950921c4,0xb10cb54942c4395,0xa758f42c432e525,0x98c52c425d6314b1,0x52c423d6414b1097,0x423d6494b108f990,0xd5350f108f99252c,0xd0f10c794d43c431,0x109b58853c42ad62,0xf59053c426e6214f,0x253c423e6414f108,0xc423e6494f108f59,0x6e62153109b58854,0x3153109758c54c42,0x20d9545200825e6,0xcb551200834d5348,0x45200826f6548020,0x83ab4248020dc5,0x27b6548020d654d2,0x5388020dc5462008,0x8020d95472008359,0xcb553200834d53c,0xd095108335425442,0x51083354354420cd,0x83555354420cdd0d,0x55454420d594d510,0x94420cd951510833,0x20cdd0a510833542,0xdd0e510833543944,0xe51083555394420c,0x83355494420d594,0x2e5250820cd95251,0x350820c754d42083,0x8208fd95420831e5,0xc794f420831d53d0,0x97420829d63d0820,0x20823d64948208f5,0x31d5350c208f9925,0x6550c20c794d4308,0xc208fd95430823d,0xc754f43082ad62d,0x597430831e53d0c2,0x530823f65d0c208f,0x82756114c209e980,0xe6214c209d984530,0x14c209798c530826,0x208f990530823d64,0x7991530831d6454c,0x1530831d5454c20c,0x831d6494c20c795,0x3d6494c20c799253,0x494c208f99253082,0xc20c7952530831d5,0x9d587530825d6594,0x93530827661d4c20,0x40823e64d4c208f5,0x27661150209d5845,0x63150209b9885408,0x50209798c540825d,0x8f589540823e641,0xd8d540823f625502,0x540823d63950208f,0x827561d50208f596,0xd63d50209d987540,0xc81209798f540825,0x20f24c930483a942,0x650d30483a9424c1,0xa3048278654c120e,0x482ad64c8520ea50,0x5e63145209758c51,0x4145208f59051482,0x920cb50b514823e6,0xab591324834c534c,0xe324826c654c920,0x2482ad648c920e35,0x3ab6050920ea1814,0x5350920cb14d4248,0x920abd8d424832e,0xcbd95424832c655,0x19542482e8605092,0x42482ad64909209b,0x831c5350d20a758f,0xd62d0d20c7d4d434,0x14d209d58453482a,0x208f590534827661,0xf592534823e6414d,0xe544823e6494d208,0x8825e63951209758,0x3c6454620e650d30,0x3d0a208fd9151882,0xe20c754d438829d6,0xab58b438831e5350,0x8453882756114e20,0x38823d6414e209d9,0x23d6494e208f9905,0x61152208f9925388,0x52209d9845488275,0x9798c548825d631,0x55321c832d544872,0x51c82ad64c8720cb,0x834c534cb20cb509,0xd438cb20ab59132c,0x50b20ab59232c838,0x20cb94d42c832c53,0xbd9542c82af6350b,0x142c832f6550b20a,0xc829d63d0b20cb95,0x1f5350f20c714d43,0x550f208f59543c83,0xf20ab58b43c823f6,0x8fd9743c823d65d0,0x8453c82756114f20,0x3c823d6414f209d9,0x23d6494f208f9905,0x64d4f208f99253c8,0x53208f99353c823d,0xcb98a54c823f635,0x58e54c821d639532,0x54c831d63953208f,0x825d6395320c798e]
def gbK4w2 : Nat := join [0xd63953209798e54c,0x4c030d5545300c29,0x30c7551300c34d52,0xc545300c25f654c0,0xd300c369524c030d,0xc27b654c030e6d0,0x69528c030dc54630,0x2cc030d5547300c3,0x430c7553300c34d5,0xcdd09510c3354254,0xd510c3354354430,0x10c3655254430cdd,0x3355454430d99495,0x4294430cd951510c,0x4430cdd0a510c335,0xcdd0e510c335439,0x94a510c365529443,0x510c3355494430d9,0xc32d5250830cd952,0xd6550830cb949420,0xd08308fd95420c23,0x30cb94b420c32d52,0xf597420c29d63d08,0xd520c23f65d08308,0xc32f4354830cb50,0x2e6454830cb59152,0x454830cb551520c3,0x830cb50e520c32e5,0xcb592520c32f4394,0x92520c32e6494830,0x20c23e64948308f5,0x32e5494830cb5525,0x6550c30c794d430c,0xc30ab58b430c23f,0x8f592530c23d65d,0x584540c23e6494c3,0x540c27661150309d,0xc26e62150309b588,0xe64150309798c540,0x550308fd89540c23,0x308fd8d540c23d63,0xf596540c23d62950,0x7540c27561d50308,0xc26d62d50309d98,0x9943cc1309b98b54,0x214530a7593314c3,0x5309b988514c26d6,0x8f990514c23d6414,0x49324c31d43d4530,0x24c29d644c930d31,0x29d64cc930e350b3,0x5250930cb149424c,0x4930a758f424c32f,0x9d984524c275611,0x590524c31d431493,0x434c23e64149308f,0xc39b6050d30e6181,0xc6550d30a7d89434,0x50d30c7d95434c31,0x3097195434c2d860,0xb58b434c29d6490d,0xa544c26d6295130a,0x8c23c64546309b98,0x2d5250a308fd9151,0x3d0a30cb949428c3,0xa308f592528c29d6,0xab58b438c23e6494,0x84548c2756115230,0x48c26d62152309d9,0x31d544c7309b9885,0x64cc730c755331cc,0xcb30c750d51cc29d,0xe350b32cc29d644,0x59542cc29d64ccb3,0x42cc23f6550b308f,0xc23d65d0b30a758f,0xd4394b308fd9742c,0x94b308f59252cc31,0x30a7d8943cc23e64,0x7d9543cc29f6550f,0xb43cc31e5450f30c,0xcc23f6255330ab58,0x3d62953308b58a54,0x295330cb58a54cc2,0x330c798e54cc32e6,0x9b98a54cc26d6295,0x4540102ad6295330,0x1032d5250040cd5,0x23f6550040c754d4,0x6550040dc5454010,0x40dc546401027b,0xcb54b401033551d,0x580411031d53d004,0x41103355110440ae,0x2ad6210440cb548,0xd6310440c754c411,0x90440cd546411029,0x40c754e411032d52,0xd509511023d65904,0xd51103374254440c,0x103374354440cd50,0x665254440d954951,0x354440d554d51103,0x440cd50a51103565,0xcd50e51103374294,0x4a51103374394440,0x1103665294440d95,0x3565394440d554e5,0x5350840cb9494210,0x840c794d421031d,0xc754f421032d52d,0x58f421031e53d084,0x521032d4354840a7,0x32e6454840cbd0d,0xe5354840d354d521,0x94840cb50e521034,0x40d354e521032f43,0x794d431034e53948,0xf43102ad62d0c40c,0x5031e6454c40c754,0x6d62145408f99741,0x3145409b98851502,0x9409798c515025d6,0xa758f425032f5250,0x8b435031f5350d40,0x1902b96010640ab5,0x29d6310640ab5884,0x5250a40cb5494290]
def gbK4w3 : Nat := join [0xe40a758f429032e,0xc794d439031d535,0x54b42d02ad62d0e4,0x43d029d63d0b40cb,0x871d53d0f40ab58b,0x12154021da485500,0x54021dc885500877,0x21ce509500876b21,0xe50d500873b42540,0xd500873b4354021c,0x875a5354021d654,0x3a5454021ce55150,0x294021ce50a50087,0x21ce50e500873b4,0xd654e500873b4394,0x52500875a5394021,0x10873a5494021ce5,0x72d5448421d354d2,0x42484219bd952108,0x8421d554d21087a7,0x1d554e2108677654,0x553210874d53c842,0x420872e5250821cb,0x871e5350821c754d,0xd53d08218fd95420,0xd0821c794f420871,0x218f597420869d63,0xf992520863d64948,0xd430871d5350c218,0x863d6550c21c794,0xad62d0c218fd9543,0x3d0c21c754f43086,0xc218f597430871e5,0x9e580530863f65d0,0x84530867a6014c21,0x30866e6214c219d9,0x63d6414c219798c5,0x6454c218f9905308,0x4c21c7991530871d,0x1c7951530871d545,0x992530871d6494c2,0x530863d6494c21c7,0x871d5494c218f992,0xd6594c21c7952530,0xd4c219e583530865,0x218f593530867a60,0xe580540863e64d4c,0x8540867a60150219,0x865d63150219b98,0x3e64150219798c54,0x3950218fd8d54086,0x218f596540863d6,0x9e983540867960d5,0x8f540865d63d5021,0x4865d6314121979,0x63d64141219798c5,0x42d41218f9905048,0xc521e950b214872d,0x1e950931487c5324,0x1953148795434c52,0x32487a5428c5219d,0x86ad644c921d314d,0xd438c9219b195324,0x50921ab592324878,0x21e9d8542487a461,0xb94d424872c53509,0x542486af6350921c,0x4872f6550921cb19,0x6c6550921b918542,0x3d0921ab59242486,0xd21c714d434869d6,0xab58b434871f5350,0x8053486796014d21,0x34863d6414d219e9,0x63d6494d218f9905,0x63951218f9925348,0x42219798e544865d,0x18fd91508863c645,0x58f4288795434c62,0x438871d5350e21a7,0x86ad62d0e21c794d,0xa6014e219e580538,0x14e218f590538867,0x218f592538863e64,0xe580548863e6494e,0xc548867a60152219,0xc865e63152219758,0x4c534cb21cb50950,0x38cb21ab59132c87,0xb21ab59232c878d4,0xcb94d42c872c5350,0x9542c86af6350b21,0x2c872f6550b21abd,0x69d63d0b21cb9514,0x5350f21c714d43c8,0xf218f59543c871f,0x1ab58b43c863f655,0xd9743c863d65d0f2,0x53c86796014f218f,0x863d6414f219e980,0xd6494f218f99053c,0xd4f218f99253c863,0x218f99353c863d64,0xb98a54c863f63553,0xe54c861d6395321c,0xc871d63953218f58,0x5d6395321c798e54,0x3953219798e54c86,0x31d64c5500c69d6,0xdc8c5500c7713154,0x9500c75b3154031,0xc73b4254031ce5,0x73b4354031ce50d5,0x5254031da549500c,0x4031ce551500c76a,0x1ce50a500c73a545,0x50e500c73b429403,0x500c73b4394031ce,0xc76a5294031da54a,0xa5494031ce552500,0x4c431d3549310c73,0x3197d95310c71d54,0x5d0d310c765524c4,0xa310c677654c431e,0xc74d52cc431d954,0x2d5250831c755331,0x550831cb949420c7,0x8318fd95420c63d6]
def gbK4w4 : Nat := join [0xcb94b420c72d52d0,0x97420c69d63d0831,0x20c63f65d08318f5,0x72f4354831cb50d5,0x6454831cb591520c,0x4831cb551520c72e,0x1cb50e520c72e545,0x592520c72f439483,0x520c72e6494831cb,0xc63e64948318f592,0xe5494831cb552520,0x50c31c794d430c72,0x31ab58b430c63f65,0xf592530c63d65d0c,0x540c63e6494c318,0xc67a60150319e58,0x6e62150319b58854,0x4150319798c540c6,0x318fd89540c63e6,0x8f596540c63d6295,0x83540c67960d5031,0x40c66d62d50319e9,0x66d62141319b98b5,0x64141319b988504c,0x41318f990504c63d,0x1e550f314c71d43d,0x591324c74c524c93,0x324c78d42cc931a7,0xc72c5250931a7593,0xd63d0931cbd49424,0x149319e580524c69,0x31c750c524c67a60,0xf990524c63d64149,0x5434c7946150d318,0x4c69f6250d31e5d8,0x1f6550d31c719543,0x550d31b5185434c7,0xd31a7592434c65c6,0x9b58a544c6ad62d0,0x91508c66e6295131,0x28c63f64542318f1,0x72e5250a31cb5494,0x6494a31a758f428c,0xe318f992528c63d,0x19e580548c6ad62d,0x588548c67a601523,0x50cc66e62152319b,0xc69d644cb31c750d,0xd64ccb31e350b32c,0x50b318f59542cc69,0x31a758f42cc63f65,0xfd9742cc63d65d0b,0x252cc71d4394b318,0xcc63e6494b318f59,0x9f6550f31a7d8943,0x450f31c7d9543cc6,0x331ab58b43cc71e5,0x8b58a54cc63f6255,0x8a54cc63d6295331,0x4cc72e6295331cb5,0x66d6295331c798e5,0x62953319b98a54cc,0x4041ce50550106ad,0x1dc9055010771415,0x509501073b415404,0x501073b4254041ce,0x73b4354041ce50d,0xa5254041da549501,0x54041d654d501076,0x41ce50a501075a53,0xe50e501073b42940,0xa501073b4394041c,0x1076a5294041da54,0x5a5394041d654e50,0x350441cb54941107,0x4418fd95411071d5,0xcb54b41106776550,0x49421071d53d0441,0x21071d5350841cb9,0x72d52d0841c794d4,0x53d0841c754f4210,0x4841a758f421071e,0x1cbd0d521072d435,0x54d521072e645484,0x521074e5354841d3,0x72f4394841cb50e,0xe5394841d354e521,0xd0c41c794d431074,0x41c754f43106ad62,0xb588505071e6454c,0xc505066e62141419,0x5065e63141419758,0x9d63d0941cbd4942,0x2d0d41c7d4d43506,0xa41cb54942906ad6,0xa758f429072e5250,0x4d439071d5350e41,0x2d06ad62d0e41c79,0x69d63d0b41cb54b4,0x53d0f41ab58b43d0,0x4032d24c9500cb1d,0x2da4c9500cb59325,0xcc9500cb6a325403,0x500cb294254032d6,0xcb694254032ce509,0xb4254032da909500,0x54032c650d500cb3,0x32d650d500cb3943,0xed0d500cb5a43540,0x9500cb4d3254032c,0xcb1d4354032cb50,0x725154032dc54550,0x254032f24c9500cb,0x32e650d500cba94,0xce951500cb395454,0xa500cb394294032,0xcb394394032ced,0xb715194032ced0e5,0x3294032dc946500c,0x4032ea50a500cbc9,0x2ce552500cb99439,0x4c9510cb3a549403,0x510cb553254432d1,0xcb663254432d94c9,0x54254432d5cc9510,0x54432cd509510cb2,0x32d9909510cb6542,0x550d510cb3742544]
def gbK4w5 : Nat := join [0xd510cb354354432c,0xcb564354432d550,0x4d3254432cdd0d51,0x354432cb509510cb,0x432f14c9510cb1d4,0xe550d510cba54254,0x51510cb355454432,0x10cb354294432cd9,0xb354394432cdd0a5,0x3294432cdd0e510c,0x4432e950a510cbc5,0x2cd552510cb95439,0x551320cb36549443,0x320cb8e544c832e3,0xcacd644c832a3591,0xe644c832e3591320,0x4c832b3d91320cb8,0x32d3d95320cacf65,0x3d09320cb8d424c8,0x5320ca9d644c832e,0xcb8d434c83297d9,0xad644c832e3d0d32,0x38c8329bd95320ca,0x832b358e320cb8d4,0xe350b320caad648c,0x4d420ca9d64cc832,0x20cb8d6350832cb9,0xaaf6350832e398d4,0x6550832abd95420c,0x8328fd95420cb2f,0x2e390d420cb8d435,0x50e420cb2e545083,0x420cacd6390832e3,0xca6d6590832ab592,0xd65d0832a758f420,0x94832c750e520ca3,0x328f992520ca3d64,0x3989430cb8d6250c,0x5430ca9f6250c32e,0xcb1f6550c32a7d9,0x1e5450c328fd9543,0x490c32b358a430cb,0xc3297596430ca9d6,0x8f597430caad62d0,0x92530ca3d6494c32,0x40ca7960150328f9,0xa7561150329e9805,0x64150329d984540c,0x5032cb98a540ca3e,0x28f596540cb1e639,0x983540ca7960d503,0x540ca7561d50329e,0xca7561141329d987,0xd64141329d984504,0xd41328f990504ca3,0x328f993504ca3d64,0xe980514ca7960145,0x514ca3d64145329,0x4ca3d64d45328f99,0x1d548c9328f99351,0x350932cb553324cb,0x9328f595424ca9f6,0xa758f424ca3f6550,0x8b434caaf6250d32,0x44ca3f6255132ab5,0xa3f6355132cbd895,0x6295132c7d8d544c,0x51328f58a544ca2d,0x28758e544cb2d629,0x58e544ca3d639513,0x544ca6d6295132c7,0xcb1d43542329758e,0xd64cca32c750d518,0xd0a32cb553328ca9,0x32e3189438ca9d63,0x3d89438ca9f6250e,0x5438cb1c6550e32e,0x8caaf6250e32c7d9,0xad62d0e32c795243,0x254332c758e548ca,0xb32cb50951ccb2d4,0xabd8d42ccb8c6350,0x9542ccb8f6350b32,0x2ccaaf6550b32cb1,0xa9f6350b32cbd954,0x63d0b32cb95242cc,0x842cb58a54cca9d,0x2cb9514210a3f655,0x58f4210a6f655084,0x4310a3f6550c42a7,0xb1d53d0c42ab58b,0xe6395042c758e541,0x14142ad5845050b1,0x42a758c5050ab661,0xe5805150a9e63141,0xc5150aba6014542a,0x50a9e6314542a758,0xad61d4942ab58352,0x3d4942e358f5250a,0x942ab98f5250a8e6,0xa758f5250b8e63d4,0x4c5350a9e63d4942,0x350aaf6254d42c75,0xb2d62d4d42ab58a5,0x61141429d5845050,0x41429758c5050a76,0x29e5805150a5e631,0x58c5150a7a601454,0x4250a5e631454297,0xa3e6510d42b398f,0xc5350d42ab189435,0xd0d42c7d4d4350b1,0x42a758f4290aae62,0x754d4390ace63d0a,0x450d0aad62d0e42c,0xd0ab66114342ad58,0x9d6314342c754c50,0x354342a798c50d0a,0x342c754e50d0b1d5,0xa758f50d0b1d53d4,0x8051d0a9e63d4342,0x1d0aba6014742ae5,0xa9d6314742c754c5,0x5354742a798c51d0,0x4742c754e51d0b1d,0x2a758f51d0b1d53d,0x58853d0a9e63d474,0x53d0b1d5314f42ab]
def gbK4w6 : Nat := join [0xb1d6054f42c7181,0xf6054f42c798153d,0x54f42c718553d0b1,0x42c798553d0b1d61,0x758953d0b1f6154f,0x553d0b1f6254f42c,0xd0aad62d4f42c7d9,0x1e5350f42c754c43,0x3d0f42c754e43d0b,0xc43c799153d0b1d5,0xc79514310e3f6550,0x8b4310e5f6550c43,0x410f2d6295043ab5,0xeb56114143cb98a5,0x6214143ad9845050,0x4543ab9885050ead,0x3ae9805150eb9601,0x9885150ead621454,0x5350f2d5214943ab,0xe9d61d4d43a7583,0xe62d4d43e358b535,0xd4d43a798b5350e8,0x43ab58b5350f8e62,0xd5845050eae62d4d,0x85050e7661141439,0x50e6e62141439b58,0x7a60145439e58051,0x2145439b5885150e,0xe43b398b4350e6e6,0xb398b4390ead62d0,0x8450d0eb56114343,0xd0f2d5214343ad9,0xeae6214343ab5885,0x5294343cb54950d0,0x4343cb54b50d0f2d,0x3ab98b50d0ead62d,0x98051d0eb9601474,0x51d0f2d5214743ae,0xeae6214743ab588,0xd5294743cb54951d,0xd4743cb54b51d0f2,0x43ab98b51d0ead62,0xb18152d0f2d5214b,0x152d0f2d6054b43c,0xd0f2f6054b43cb98,0x2d6154b43cb18552,0x154b43cb98552d0f,0xb43cb58d52d0f2f6,0xcb99152d0f2f6554,0x800008001005c089,0xc00000818104001,0x181000000084000,0x40010c081820,0x1830a040ab180c08,0x400202606140c0c,0x204203024810100,0x4023008e0a08000,0x4006020020104001,0x2202000000180241,0x51418001020020a0,0x901000c0821c0070,0x8b00000c0860818,0xe54009021c38402,0x8304286900030080,0x8083123020004000,0x2005000a3c0001a0,0x30c00308022c3013,0x8724195801a1480,0x20a001214201140c,0xc18380002008000,0x710005091214081,0x4002c00206182,0xe0d90108082073e0,0x618001810c000010,0x8b0024011001860,0x51e08001000d0028,0xa00007060c18700,0x810024687000420c,0x540a041c28206204,0xc3020028f802a6,0x6000c00020640040,0x58114100821e0408,0x1059a14006035420,0x1004583024000906,0x11e40088,0xa0a061c083061c1,0xc0090e0a00224080,0x10b58281082c0800,0x6a36a34013120818,0x1c852a2c1830602,0x60cd0200c400014,0xa1c4dd054a60002,0x86004c00100000,0xa305800004081140,0x5040800eaca10810,0xc0db010a1058,0x606030e6c6050600,0x81f0387205009614,0x1106a88830e00704,0xd60eb80000000005,0x2881c01cc8662aa8,0x21a280013580011f,0xa021889325d9db8b,0x8d214da870b48002,0xf8ae16181f83487d,0x81cb25f9bf1550d,0xec23c88e0,0xe0b08691f994785c,0x5fa4d876a561c424,0x9c71fea42a9f88b1,0x99ca1f1348429ff,0x100c001710094584,0x9dc8000b28770022,0x6a3987218b0871f6,0xd61899198cea0927,0xa2120a8e59012861,0x709e02b2a4851044,0x5aa939568eb1c6a1,0x86e0f81869f700ca,0xa2780326c1ad140,0x26aa63a48a13aa,0x23405780ba6a0000,0xf2430001ec8fe138,0x1f1aa9e900014005,0x8000000000d10000,0x2312b9c0,0x1018e51a924,0x28c8002239bc0]
def gbK4w7 : Nat := join [0x12c050000000000,0x3980254863aa180,0x8971df0c815ca1e2,0x23b285800000178,0x4c80000016a80000,0xa579a00001570000,0xd26d07415ea4ba5b,0xbf9c880016989d81,0x1ec1cea8000016a1,0xe1928001138d7a84,0xba80026180499717,0x298830a7a16d2338,0x3082a4228e000000,0xe289093a13d90f9d,0x10c21a16b1988d08,0xea3f998000045011,0x71e20a909927ba5,0x2120d58f91a394e2,0x710001d488f80a,0x3594f88021b80000,0x86829d800265979a,0xe0738f09d198b82a,0xdd8422329309dd85,0x1320002419ae9580,0x20000000900f9875,0x10137221a108d6aa,0xbd8c0a16a2b8,0x22580029e0351fc,0x2892129a180,0x1050cfa7d1b283a0,0xd8000001230b61f8,0x708589bb1298be84,0x8000200001881628,0xb93e1aa246000106,0x1a222900001320,0x25a1cf00027b0fb0,0xe8c92af080900000,0x2d8002078001828a,0x18a0000001b90360,0xf997800271038800,0x5016503283c85b1e,0xda1c91310000b91,0xf02e00007f92a0c5,0xd92611be8570121a,0x9e78fa0629d99490,0x69940310ab954839,0x39047958819a758f,0x11322711680023c2,0x81d892208c8438e0,0x3d99aa6ea0419990,0x82180f97287b9be2,0x88e08002088f89fc,0x22149a920000de80,0x8d00028c22f0,0x70278001eda96281,0x1db17b13b88898,0x80009aa2083b26f0,0x71dc1d0141883115,0x1819961879dd17,0x1689269a410420d8,0xcd93c193952,0x9d112a4923780000,0x4b95f00b2,0x1f5884aa4000,0x1bd8000208fd00,0x1a8002288000cb8,0xea2500000015c215,0x3d0148002839e518,0x249e98000000002,0x4800000119036800,0x6000000006f0001a,0x1b126b8000001,0x80758000e30f0000,0x29b99d09ca0a22,0x82c9769910480000,0x21ac2370591248a5,0x3d16d96100019,0x332a80ea12c90e8,0x74a311b72ac151,0xcf081a4580012e00,0x1711078781b68028,0xb0001889e3800000,0x4e9c1a4680000021,0x1d501b9c38c68001,0x11bd09289115a800,0x4713b0dc16480014,0x11e9a30000000002,0x11d29b38db000040,0xbb8000d50000001c,0x9739f026280014f0,0x228a9e887c07a1bb,0x2200015b21ca1128,0xa0109500000029ca,0x14b9c598a986072,0x2e8001f194a06880,0x80027521d80015da,0xa590f6041117a15,0x521c20e6211aa6a0,0x82f8f7aaf9b1a22a,0x208912104b0a089b,0xdba6ca4e800035a6,0xa361e825e0fb9850,0xba0f0070ba085105,0x8f12d1761ee19da3,0x27e99528f9c61089,0xd89d0b596e91ca79,0xc583fa321679de1a,0xa299991420460600,0xd0d017d1a50ce08e,0x81953a6d96688c22,0xa770f31ea097817a,0x61740e8a908568b8,0x190e3a308558f407,0x20e82d15b8882532,0x51e2948a38067058,0xa717c8d89b218091,0xaa300004fa9289f2,0xb9238a2a64299971,0x4c27f1449da8011f,0x1ac80006315e1a69,0x19e405506980926e,0xa005184d17fa0,0x18da4b22a26b1900,0x7800102981000a02,0x5a000155a910a11f,0x8001d8170a648001,0xf9cf80000006a81c,0x23180000019]
def gbK4w8 : Nat := join [0x8f10508b40250000,0x3a66a4791816e2a3,0x4983803e1378b993,0x97e8000000390152,0x29b41958778609b8,0x31060d49fa90d0f,0x4599b96301ea301,0x16386e8000a9894,0x2682124f88985200,0x9fd08ba730002598,0x916fa901f3183009,0x3800087a44a1998,0x23e943a001781,0xa0fd97b8000c3800,0x5608581909989584,0x960000001262780,0xc23a8000719fa172,0xc980017900000016,0x88d93d13e9af8d98,0xe1328000c48d1a34,0x9820600000023,0x139a832ab1df9188,0xc29160e6920216,0xb09c300000021a80,0xbe00000000029e9,0xe8000001f394d000,0xbf1c529580003da8,0x1b30001100000,0xb21e8af1b01730c2,0xbc9ce1dea9512409,0x91d15910c93191b9,0x598c8da92e8000ac,0x3527f8b00ca80182,0x14a8378a806187d2,0x28daa5,0x5800012298400000,0xaae2539ca8001a7a,0x41cd94b1e5800280,0xb1000000013a1315,0x10b8ab2690bca608,0x597522300018c02f,0x5093414616b81820,0x22aa969e08001,0xd064a702559350ad,0x1c0001821108000d,0x1692,0x582904196402829c,0xd91eaa3f0a789c1a,0x2410e185f8001,0x1ee8b6a78800,0x3a8000e780000000,0xa332898fe8d40788,0x404a9f2000157a26,0x2096f1a99931a60e,0x6fa4f11103428b1,0xe2388cb0e105b800,0x779cc0a714823a00,0x8000a42848002aba,0x5a0c887e08f194,0x490000c111a88200,0x9eb2438039f12670,0x717d8e48792ac82b,0xf3a8b8b50aa97c0e,0x2568f50000000,0x13f9d091e22e,0x7000000025100680,0x29487e9d21e30040,0x780006b8000338cc,0x68000000000ff92,0x2720ecaa10001aba,0x78a39d41c29ef167,0x8f1172a984e9f0a9,0x9f88ff00001892f2,0x2888159c49e02a2,0x6108a143111aae80,0x11f96583b8119b78,0xd19b0a60002a618e,0x26183a0e0f199e86,0x1a80b79e60640002,0x25d24a016881220,0x20000000001ca00,0x89a0c727c0860239,0xa0001291c9a05005,0x4712da6829308a82,0x2148a8a2496203f0,0x7a1f9b48b712700f,0xed8839e19251c,0x24084408695303e8,0x39090d31428cd114,0x2aa5c854287a9a1d,0x80029180000000c1,0x39b50b1a7d891867,0xd70afa0b0000000b,0xa1402e80026f8e99,0x1ed00024aa24046,0xd117a00000005c80,0x10e0000001,0x1d780017a800000,0x7c93ca7080000000,0x11491a00022daa5a,0x380010a1849f28e9,0x27251a2c27a83c0d,0xaad8499599cb8620,0x151a0c87a80a,0x2b01b0bb0a180000,0x1a70000000a4a,0xfc8730ea826000,0x7f29420292180000,0x1099da0299360,0xaa0822c80013aa5c,0x3000028280007b29,0x18f80025f1ff0000,0x6680d0002868ca,0x236996a0d25b00,0xa7e1259d6936a098,0x2c1a09b80e80c7,0x1090b0000a6a2f80,0xa73a728ac14c9c80,0x70dc84319a218279,0x7f05e9f4258822a9,0x1908161fe2509,0xd28a21f5,0x20480,0x19185992b00010a8,0x2440000001f4800,0x552570c189214500,0x8f70001388000002,0x200000009e95607c]
def gbK4w9 : Nat := join [0x2528000000000f,0x2650549baa630,0xa8000840002ad000,0xbd1fb0000f58948f,0x6c0df1748530,0x42679390000bf800,0x12800510714401,0xb310491c06d9120,0xc9f90001ab0ee037,0x6a1e120c2aa1e48c,0x1cd13311b0128ed0,0x5a0305d166052a4d,0x61eb9ba01a0c617,0x217a1d2601b98,0xd1ae0f4aa78bc2a9,0xe6a71800031a9f15,0xde00000009890d9,0xd9300001fd8001b6,0x4c0000fc0a50c301,0xa5019c269a689682,0x59d589685a98580e,0x489a898d28d2451b,0x28524c8d719e1e70,0x12f96086b20f8a3,0x6600001e02414680,0x9f80000da8a04e2,0x82980d80c4000000,0x3f0aa00025400024,0x27606c91d8b81a11,0x484c0e200007999f,0x7417796c80001c27,0x288001528002,0x70ee8ad800032000,0xa88000ef90f05394,0x4f0000000002,0xef128800065000,0x5d865807a9b17,0x93a990001f60]
def gbK4 : Nat → Nat
  | 0 => gbK4w0
  | 1 => gbK4w1
  | 2 => gbK4w2
  | 3 => gbK4w3
  | 4 => gbK4w4
  | 5 => gbK4w5
  | 6 => gbK4w6
  | 7 => gbK4w7
  | 8 => gbK4w8
  | 9 => gbK4w9
  | _ => 0
def gbK3w0 : Nat := join [0x8021c85494244010,0x5091004388a9a848,0x42a5a12200853175,0x21c454f4244010e,0x910042c8b9e8488,0x286a92200853175d,0x21c8d0d5244010e4,0x91004390322a4880,0xe8a9220087236454,0x1c89d15244010e42,0x10043a0a9aa48802,0x8a92200874253549,0xc89515244010e42a,0x43a0a9ca488021,0x2922008721549491,0x45cf5244010ac2eb,0x4298ba6a4880215,0x1a20087115350d10,0x5cb4344010a62eaa,0x4388a9e868802168,0xa200853175d0d100,0x915344010e20c8a9,0x388ba2a688021c4d,0x20087127454d1004,0x15344010e22a8a9a,0x88aa4a688021c495,0x85517594d10043,0x5344010ac2e5a9a2,0x9b92a8880214c5d3,0x853373551100429,0x444010a60ecaa220,0xbaca8880214c9d95,0x856172d511004298,0x44010aa2e7aa2200,0x98c888021685c864,0x60d6354b42042c8b,0x810c1ac72968408,0x4a7a1021075d953d,0x1f7558f420420ebb,0x81083ae7b2e84084,0xc8a90210b5db4354,0xd76d0e5204286b9c,0x10a1ae7324a40842,0x5a1821075ce64948,0x5358b4304306a9ac,0x85eeab16860860e,0xa98210b5cb65d0c1,0x29925304286b94c8,0x85ae5324a60850d7,0xa021075cf6255010,0x1852044216b96c6a,0x62e830a40884d173,0x2214a1d542481109,0x853044270b90c298,0xeaa1a60884b1741,0x21385c86150110a3,0x12144268b98c2a02,0xe830242884d17318,0x1491d54248510962,0x3144270b90c098a2,0xaa1a62884b174181,0x385c86050510a28e,0x244268b98c0a0a21,0xa92848850c735494,0x75cc6550910858ec,0x4420eb98cba12210,0x9a868841d7399252,0x1d95350d10a18e4a,0x4216b90caa1a2107,0x4a68842d72197434,0x85601511085ae532,0x314b12c02a2218c5,0xa888619635805444,0xd6115110c4ac4b08,0x6b1ac42a2218558,0x88860e6358854443,0x62d5110c1ac7310a,0x7b92c7aa22107dcd,0x841d73992528421,0x494b1085ae5324a7,0xb94c929e21075ce6,0x723425452008216,0x48020e12a7a12401,0xae8490041625cf42,0x51573d095108294b,0x4420a4ae5a1aa210,0x68728841455cf429,0x1d7654f4208292b9,0x82083aed29e84104,0xc5a1841075ce6494,0xe5358b4308306a9a,0x2085ae4b2e861060,0x498241075cf62550,0x654c930482c4ba26,0xc50caa126090648,0x9924186195434c12,0x414d32482a2b88a6,0xb42e2302849060d6,0x1241625cc6050920,0x94d4248292b88a6a,0x1ce7b2a849042e76,0x241385c46050920a,0x4d4348264b98c0a1,0xae6322a310515711,0x41515c4534cb2083,0xd42c8306b20a6996,0xed29a85905257114,0x1235cf6550b2085c,0x42c828739ecaa164,0x229a879050e73951,0x8358e6295320a2ae,0xc389a1aa298061,0xa1a601870b435493,0x65d7434c030b12e5,0xc28ab9e84a88614,0x14a21852572d0d51,0x5cb4394430a2ae7a,0xc306b1aa5a106149,0xaa41860d6394b420,0xc4524c93085aeda1,0x306b20a499261515,0xa49852571149424c,0x46050d30c2a86b08,0xc4b90c0a1a61645c,0x69850e72d95434c2,0x6050d309a2e23028,0x6b90c8a8c61325c8,0x9848d72d9543cc21]
def gbK3w1 : Nat := join [0x450f30a1ce5b2a87,0x31ac52a661439ca5,0x629525804110307,0x10440c32a6b00822,0x1aa2208818958951,0x60d63548411030ab,0x4440c1aa6b108220,0x686a8881455cf425,0x1573d0a5110292b9,0x840a4ae5a1ca2205,0xa7a10818358d52d0,0xd73991521020ebb4,0x4085aeda1ca42050,0x8a98818354d62d0c,0x424855008686b94c,0x1a32e7a12a010f23,0x280434a5cb435402,0x2d0e500868cb9e85,0xe0aa7a124210d297,0x843615cf4248421,0x54f4208692bae849,0x3aed29e8410c1d76,0x843075ce64948218,0x8b4308706a9ac5a1,0xae89926290e0e535,0x4391195324c521b0,0xd314871232a8498a,0xe029a6490e146550,0x383590534c921a92,0x42486d0b80c2a124,0x29a8490d8573185,0xb9da5350921a52e,0x24868739ecaa1243,0x30a8490ce1701854,0x65c05350d2198ae6,0xc860eb98c8a84434,0x9a6590d497014d32,0x5c05350b21c1ac82,0x86173b4a6a16434a,0xa8590c8d73d9542c,0xce5450b21a1ce7b2,0x68cb80a6a1e43439,0xa018e0d6398a54c8,0xf4254031e268698a,0x94b9686a8063465c,0x18d1973d0a500c6,0x524c431a52e5a1ca,0x2b968698863c1d0d,0x18d1575d0d310c6c,0x2d0831c1ac6a9684,0xbb686a90638358e5,0x8d4970149324c616,0x50931c1ac8292649,0x1ac0292634a5c052,0xd9170185434c70ca,0xd31b0ae430a8698,0xc2a1a63439cb655,0xc572185434c668b8,0xf3185ae4322a118c,0xcaa1e63235cb6550,0xe7295143cc687396,0x41c1cc6b14a998d0,0x6a8083465cf42540,0x73d0a5010694b968,0x1a52e5a1ca020d19,0xa10838358d52d084,0x3991521060ebb4a7,0x85aeda1ca420d0d7,0x98838354d62d0c41,0x4c9500ca86b94c8a,0x92e8992a01950974,0x65c25d13254032a,0xc9500cb853a264a8,0x284992a01954b744,0x65c2d093254032e1,0x9500ca8cba264a80,0x86992a019709434c,0x54a5d13254032e16,0x500cb84a1c64a806,0x5992a019529748c9,0x465d33254032e128,0xcb84b9a84a8065,0xa12a01970a735095,0x250d4254032a56e6,0xcb8521a84a8065c,0x12a0197094390950,0x5cf4254032a92e72,0xcb84b9286a806546,0xaa01970a7250d500,0xca4354032a36e4a1,0xa94b9686a8065525,0xa01950d744c9500c,0x95154032e8264a8a,0x88a1aa2a8065c850,0x1974132945500cb,0x5154032e428528aa,0x4aa264a8065c450e,0x1970a544c9500cb8,0x254032b12e8992a0,0xbaa86a80654add54,0x951973d0a500ca8d,0x94032a52e5a1ca01,0x12a328065d04c951,0x71143546500cb90a,0x4432b12e8994a019,0x264a8865415d1325,0x5744c9510caa2ba,0x432e0ce8992a2197,0x64a886551dd13254,0x7424c9510cb82a12,0x32a2ae8992a21970,0x4a8865c150d32544,0x744c9510cb83a1a6,0x2e0a87192a219525,0xa8865495d2325443,0x4cc9510cb82a1664,0xe0ae6a12a2195157,0x8865c19cd4254432,0x509510ca93b9a84a,0xc86a12a21970543,0x865c150e4254432e,0x9510caa2b9c84a8,0xae4a1aa21951573d,0x65c19c94354432e0,0xd510ca8bb9286a88,0xe5a1aa2195457290,0x5435d13254432a4a,0x510cb82aa264a886]
def gbK3w2 : Nat := join [0x8992a219706544c9,0x49dd54254432b0ae,0x10ca8bbaa86a8865,0xa1ca21951573d0a5,0x15d13294432a4ae5,0xca46bb2a8990656,0x22641948f7559132,0xdd5644c832c1eeab,0xca86bacc89906543,0x2641948d74d95320,0xd5644c83283eeab2,0xa87baac6a10650bd,0x841950d7598d420c,0x56250c32c1acaa1c,0xaa9ac22868543dd,0x3a16155398450d0b,0x6014742c32a6b00a,0xcb00c0a9e858654e,0xa15157118153d0b0,0x54f42a2ce2302a7,0xb80c2a9e85435c86,0x151a7018553d0a8c,0x54f42c2ac230aa7a,0x92c228687435c861,0xe255298450d0f12a,0x4743c52a4b00a3a1,0xc0a96878a54a601,0x257118152d0f14b0,0xb43a4ce2302a5a1d,0xc2a9687435cc6054,0xa7018552d0e94b80,0x43c4ac230aa5a1d2,0x186001435cc6154b,0x6408606200000004,0x669830a10002,0x1823100000140923,0x6300504100b08000,0x8200e00400e00408,0x71ac100022022,0xb400201e0b500c,0x8000810428c182a8,0x4002822162b61871,0x438ce04c8838c084,0xa210404009e78c0a,0x3796f114005080a5,0x14487a0305d00013,0x74368970f487310b,0xc2659852524c1510,0xe87f1846c2944642,0x180080fd150a85f0,0xe4d16a000005615e,0x4f23c1d2d9240005,0xc760e06f12936170,0xa1385c8891e4021e,0x5683b2ec003,0x9000a75740b4a400,0x8d39c62521040d0b,0x8395a175000003f4,0x6851028000010e50,0x2cc4c470fa000150,0xf300c6265332692a,0x3126c002d08b3c94,0xcac004320016d445,0xe95258000270e156,0x4f8000003c0014b4,0x3284e,0x260007e2a0000000,0x460d44896b001,0x9e05c002f80000,0x230f442519000df0,0x622040134cd00000,0x71554cc5d12809c1,0x8ee208d10cc93010,0x8a42541445d250d,0x80775cce344d634,0xd4ed001230b170,0x410b400060d53940,0x12000000008a14c,0x34c70001e000000a,0x16000000211ac114,0x834d40280001cc00,0x920000043c003989,0x86730885000f8000,0xdd320ae0001f4b,0x15c005c4000011b0,0x75d8f532d1612543,0x862f000000b02110,0x1b370942d4c5000,0xc94285512c0714,0x13900d06000100,0x48551404f700000,0x910bcaa340541b80,0x45a198590910808c,0xacb74bd5433c253a,0x45159468fb0393c4,0xa2e0ff5706d3d8ab,0x654c95654d6c5954,0x8755dce40005b57c,0xd0558444000000f,0x3f1273a8b259ceb2,0xc440310a4631093f,0x7c0251d40c9d588e,0x4ba4b10c53800380,0xfc0f000190014603,0x3bd6e3f837358302,0xd0016411d3708800,0xf151c6a1a0965407,0x15730c00000db018,0x891f2f5304b50019,0x5351e2a541360692,0x2bca31207000145,0x14c0008e3480,0xad20400014,0xac780017810ca600,0x3cce20b93b000000,0x65a4a10000035cf0,0x9f1c935339203645,0x7090000f94f4,0x20]
def gbK3 : Nat → Nat
  | 0 => gbK3w0
  | 1 => gbK3w1
  | 2 => gbK3w2
  | _ => 0
def gbK2w0 : Nat := join [0xd017354b4244010,0x109118754f424401,0x1092187d0d52440,0x4010b01831915244,0x4401092187191524,0x344010b01839d152,0x5344010d01535cb4,0x15344010b0182191,0xd153440109118719,0xdc95444010b01829,0x2dcd544401091183,0x831d542481109218,0x9821d5434c110909,0x5831d5424851090,0x905821d5434c5109,0xb0183d095148020,0x209098754f424802,0x920c08655d1324c1,0xcb20c05645c4534c,0x4c030c05645c4534,0x24c030b0182d0d51,0x524c93090987d0d5,0x92154021c05645c4,0x4f4248421b0183d0,0x5d1324c521905875,0x45c0534c921c0465,0x645c0534cb21c096,0x182d0d3154031c09,0x587d0d524c431b0,0xc09645c0524c9319,0x2b01844c95154032,0x32b01844ca515403,0xf42b01844c951940,0x4f42c11715806054,0x54f42c0972580605,0x154f42c11615c061,0x6054b43c05725846,0x6054b43c2171580,0xc06154b43c097358,0x5846154b43c21615,0x30041106331c0573,0x801a42640971ce01,0xc6c8801e0028200a,0x51440314187139f2,0x28241d48b4c7402,0x900002a204800000,0x1a800004610c1e26,0x88003]
def gbK2 : Nat → Nat
  | 0 => gbK2w0
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 7 => 1
  | 6 => 44
  | 5 => 884
  | 4 => 1376
  | 3 => 377
  | 2 => 43
  | _ => 0
def gbR (k i : Nat) : Nat :=
  match k with
  | 7 => packedAt gbK7 (i*5) 5
  | 6 => packedAt gbK6 (i*16) 16
  | 5 => packedAt gbK5 (i*27) 27
  | 4 => packedAt gbK4 (i*38) 38
  | 3 => packedAt gbK3 (i*49) 49
  | 2 => packedAt gbK2 (i*60) 60
  | _ => 0
def gbI (k h : Nat) : Nat :=
  match k with
  | 7 => packedAt gbK7 (6+((h/1+packedAt gbK7 (5+(h % 1)*1) 1) % 2)*1) 1
  | 6 => packedAt gbK6 (760+((h/14+packedAt gbK6 (704+(h % 14)*4) 4) % 57)*7) 7
  | 5 => packedAt gbK5 (25926+((h/294+packedAt gbK5 (23868+(h % 294)*7) 7) % 1106)*11) 11
  | 4 => packedAt gbK4 (55494+((h/458+packedAt gbK4 (52288+(h % 458)*7) 7) % 1721)*12) 12
  | 3 => packedAt gbK3 (19223+((h/125+packedAt gbK3 (18473+(h % 125)*6) 6) % 472)*10) 10
  | 2 => packedAt gbK2 (2636+((h/14+packedAt gbK2 (2580+(h % 14)*4) 4) % 57)*7) 7
  | _ => 0
def gbPos : Nat → Bits
  | 0 => BitVec.ofNat 152 (join [0xe3f1c71cf9c530cf,0x7e7c7f1c63e3f311,0x77c3de])
  | 1 => BitVec.ofNat 152 (join [0x3c7e381f3e4ac333,0x9f9f8fe07c7c7c1e,0xbbfc1f])
  | 3 => BitVec.ofNat 152 (join [0x3f803fe03fb30c3c,0x1fe00fff807f8fe0,0x3cffe0])
  | 4 => BitVec.ofNat 152 (join [0xc0003fffc03c0fc0,0xe0000fffff800fff,0xc0ffff])
  | 5 => BitVec.ofNat 152 (join [0xffffc000003ff000,0xfffff00000000fff,0xffff])
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => BitVec.ofNat 152 (join [0x4090010408001045,0x200810084040000,0x42])
  | 1 => BitVec.ofNat 152 (join [0x420080810004112,0x400120100808002,0x404])
  | 3 => BitVec.ofNat 152 (join [0x2904924025130428,0x4809244809401520,0xc14881])
  | 4 => BitVec.ofNat 152 (join [0x80092492802c0a80,0x152489040092a54,0x1e9108])
  | 5 => BitVec.ofNat 152 (join [0x324d80c2853fa000,0x515800da52524f99,0xefe211])
  | _ => 0
def gbAtlas : Atlas := ⟨7,rawDecor 59 gbPos gbNeg, wide 0xffeeeeeeffeeee88, gbN, gbR, (fun _ _ => 0), gbI⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_2_0 : Interval gbAtlas 2 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_2_32 : Interval gbAtlas 2 32 11 := block_range (n:=11) (by decide +kernel)
theorem allgb_2 : Interval gbAtlas 2 0 43 := (concat bgb_2_0 bgb_2_32)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_0 : Interval gbAtlas 3 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_32 : Interval gbAtlas 3 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_64 : Interval gbAtlas 3 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_96 : Interval gbAtlas 3 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_128 : Interval gbAtlas 3 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_160 : Interval gbAtlas 3 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_192 : Interval gbAtlas 3 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_224 : Interval gbAtlas 3 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_256 : Interval gbAtlas 3 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_288 : Interval gbAtlas 3 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_320 : Interval gbAtlas 3 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_352 : Interval gbAtlas 3 352 25 := block_range (n:=25) (by decide +kernel)
theorem allgb_3 : Interval gbAtlas 3 0 377 := (concat (concat (concat bgb_3_0 (concat bgb_3_32 bgb_3_64)) (concat bgb_3_96 (concat bgb_3_128 bgb_3_160))) (concat (concat bgb_3_192 (concat bgb_3_224 bgb_3_256)) (concat bgb_3_288 (concat bgb_3_320 bgb_3_352))))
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
theorem allgb_4 : Interval gbAtlas 4 0 1376 := (concat (concat (concat (concat (concat bgb_4_0 bgb_4_32) (concat bgb_4_64 (concat bgb_4_96 bgb_4_128))) (concat (concat bgb_4_160 bgb_4_192) (concat bgb_4_224 (concat bgb_4_256 bgb_4_288)))) (concat (concat (concat bgb_4_320 bgb_4_352) (concat bgb_4_384 (concat bgb_4_416 bgb_4_448))) (concat (concat bgb_4_480 (concat bgb_4_512 bgb_4_544)) (concat bgb_4_576 (concat bgb_4_608 bgb_4_640))))) (concat (concat (concat (concat bgb_4_672 bgb_4_704) (concat bgb_4_736 (concat bgb_4_768 bgb_4_800))) (concat (concat bgb_4_832 (concat bgb_4_864 bgb_4_896)) (concat bgb_4_928 (concat bgb_4_960 bgb_4_992)))) (concat (concat (concat bgb_4_1024 bgb_4_1056) (concat bgb_4_1088 (concat bgb_4_1120 bgb_4_1152))) (concat (concat bgb_4_1184 (concat bgb_4_1216 bgb_4_1248)) (concat bgb_4_1280 (concat bgb_4_1312 bgb_4_1344))))))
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
theorem bgb_5_864 : Interval gbAtlas 5 864 20 := block_range (n:=20) (by decide +kernel)
theorem allgb_5 : Interval gbAtlas 5 0 884 := (concat (concat (concat (concat bgb_5_0 (concat bgb_5_32 bgb_5_64)) (concat (concat bgb_5_96 bgb_5_128) (concat bgb_5_160 bgb_5_192))) (concat (concat bgb_5_224 (concat bgb_5_256 bgb_5_288)) (concat (concat bgb_5_320 bgb_5_352) (concat bgb_5_384 bgb_5_416)))) (concat (concat (concat bgb_5_448 (concat bgb_5_480 bgb_5_512)) (concat (concat bgb_5_544 bgb_5_576) (concat bgb_5_608 bgb_5_640))) (concat (concat bgb_5_672 (concat bgb_5_704 bgb_5_736)) (concat (concat bgb_5_768 bgb_5_800) (concat bgb_5_832 bgb_5_864)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_0 : Interval gbAtlas 6 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_32 : Interval gbAtlas 6 32 12 := block_range (n:=12) (by decide +kernel)
theorem allgb_6 : Interval gbAtlas 6 0 44 := (concat bgb_6_0 bgb_6_32)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_0 : Interval gbAtlas 7 0 1 := block_range (n:=1) (by decide +kernel)
theorem allgb_7 : Interval gbAtlas 7 0 1 := bgb_7_0
theorem allgb : ∀ k ≤ 7, ∀ i < count gbAtlas k, checkRow gbAtlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact allgb_2 i (by omega) hi
  · exact allgb_3 i (by omega) hi
  · exact allgb_4 i (by omega) hi
  · exact allgb_5 i (by omega) hi
  · exact allgb_6 i (by omega) hi
  · exact allgb_7 i (by omega) hi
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

theorem boundgb (cert : Complete gbAtlas) : Lower true (roots gbAtlas) (target gbAtlas) 8 := by
  have ready : Ready gbAtlas (asRow gbPos) (asRow gbNeg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 1, 17),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
def fullRoots : List Sig := [inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 3 zero,inputs.getD 4 zero,inputs.getD 5 zero]
def fullWord : Sig := wide 0xfffefefeffeefee8
theorem fullBound (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 9 := by
  have low := boundgb certgb
  have lift := lift_ok (u:=true) (ms:=fixRows 4 0) (raw:=fullRoots) (T:=fullWord) (xs:=[(inputs.getD 2 zero,1,5)]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([(inputs.getD 2 zero,1,5)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 1 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (4294901502 * 2 ^ 32 + 4293852904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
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
theorem binaryLower (low : Lower true fullRoots fullWord 9)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 9 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_91414_aux.Model.Repr at out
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

def mono : List Gate := [⟨.and,[0,1]⟩,⟨.or,[0,1]⟩,⟨.or,[2,4]⟩,⟨.or,[2,7]⟩,⟨.or,[3,5]⟩,⟨.or,[3,7]⟩,⟨.or,[6,8]⟩,⟨.and,[9,10]⟩,⟨.and,[11,12]⟩,⟨.or,[13,14]⟩]
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [mono, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem monoEval : ∀ x, Circuit.eval ⟨mono,15⟩ (List.ofFn x) = posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord 9) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4294901502 * 2 ^ 32 + 4293852904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4294901502 * 2 ^ 32 + 4293852904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
    refine ⟨⟨mono, 15⟩, monoShape, ?_, fun x => monoEval x⟩
    change mono.length ≤ s
    have hm : mono.length = 10 := rfl
    change gs.length ≤ s at hsize
    omega

end PEqualNP.Outside.L_meta_91414_aux

theorem PEqualNP.Outside.L_meta_91414 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4294901502 * 2 ^ 32 + 4293852904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4294901502 * 2 ^ 32 + 4293852904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_91414_aux.solve (PEqualNP.Outside.L_meta_91414_aux.fullBound PEqualNP.Outside.L_meta_91414_aux.allgb)
