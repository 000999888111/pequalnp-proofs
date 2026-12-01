import Mathlib
import PEqualNP.Defs

/- A ten-gate monotone witness for this Hamiltonian-path restriction.
   Fixing input zero to false gives the six-variable function in Leg0shii's L-meta-16737
   (PR #21224) up to permutation. Its nine-binary-gate lower bound comes from
   the signed search of L-meta-10856, L-meta-8453 and L-meta-1667.
   The restriction and reindexing lemmas are from nicohabets' L-meta-15085
   (PR #19851), based on MartinMatoJames' L-meta-11082.
   All cited proofs are from open-goat/pequalnp-proofs, Apache-2.0. -/

namespace PEqualNP.Outside.V_meta_108751__k10
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace Archive.Model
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

def inputs : List Sig := [(((((((12297829382473034410 * 2^64 + 12297829382473034410) * 2^64 + 12297829382473034410) * 2^64 + 12297829382473034410) * 2^64 + 12297829382473034410) * 2^64 + 12297829382473034410) * 2^64 + 12297829382473034410) * 2^64 + 12297829382473034410),(((((((14757395258967641292 * 2^64 + 14757395258967641292) * 2^64 + 14757395258967641292) * 2^64 + 14757395258967641292) * 2^64 + 14757395258967641292) * 2^64 + 14757395258967641292) * 2^64 + 14757395258967641292) * 2^64 + 14757395258967641292),(((((((17361641481138401520 * 2^64 + 17361641481138401520) * 2^64 + 17361641481138401520) * 2^64 + 17361641481138401520) * 2^64 + 17361641481138401520) * 2^64 + 17361641481138401520) * 2^64 + 17361641481138401520) * 2^64 + 17361641481138401520),(((((((18374966859414961920 * 2^64 + 18374966859414961920) * 2^64 + 18374966859414961920) * 2^64 + 18374966859414961920) * 2^64 + 18374966859414961920) * 2^64 + 18374966859414961920) * 2^64 + 18374966859414961920) * 2^64 + 18374966859414961920),(((((((18446462603027742720 * 2^64 + 18446462603027742720) * 2^64 + 18446462603027742720) * 2^64 + 18446462603027742720) * 2^64 + 18446462603027742720) * 2^64 + 18446462603027742720) * 2^64 + 18446462603027742720) * 2^64 + 18446462603027742720),(((((((18446744069414584320 * 2^64 + 18446744069414584320) * 2^64 + 18446744069414584320) * 2^64 + 18446744069414584320) * 2^64 + 18446744069414584320) * 2^64 + 18446744069414584320) * 2^64 + 18446744069414584320) * 2^64 + 18446744069414584320),(((((((18446744073709551615 * 2^64 + 0) * 2^64 + 18446744073709551615) * 2^64 + 0) * 2^64 + 18446744073709551615) * 2^64 + 0) * 2^64 + 18446744073709551615) * 2^64 + 0),(((((((18446744073709551615 * 2^64 + 18446744073709551615) * 2^64 + 0) * 2^64 + 0) * 2^64 + 18446744073709551615) * 2^64 + 18446744073709551615) * 2^64 + 0) * 2^64 + 0),(((((((18446744073709551615 * 2^64 + 18446744073709551615) * 2^64 + 18446744073709551615) * 2^64 + 18446744073709551615) * 2^64 + 0) * 2^64 + 0) * 2^64 + 0) * 2^64 + 0)]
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


end Archive.Model

namespace Archive
open Archive.Model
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

def SBf (j : Nat) : Nat := [7, 6, 5, 4, 5, 6].getD j 0

def tips (raw : List Sig) (v : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let b := v % 256
    (b/36,raw.getD (b/6 % 6) zero,raw.getD (b % 6) zero)::tips raw (v >>> 8) n

def deadTest (raw : List Sig) (ws : List Sig) (k hint : Nat) : Bool :=
  let j := min ((hint % 8)-1) 5
  let d := neg (raw.getD j zero)
  let cs := tips raw (hint >>> 6) (hint/8 % 8)
  (makePool true d raw cs).any (fun pool => poolCut true d (SBf j) k cs.length pool ws)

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
      Slice true (roots g) (target g) (neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) (SBf (min ((tip g k i % 8)-1) 5))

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

end Archive

namespace Archive
open Archive.Model
def s0K6 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s0K5 : Nat → Nat
  | 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x110008b0f8 64) 0xc4e4c003362831e4) 64) 0xc0189140208175e7) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa15484800f2c018 64) 0x84002) 64) 0x5a1c4a80a)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb8e9a322c0003094 64) 0x6aa56a51811c1e1c) 64) 0x1010604281140030) 128) (Nat.lor (Nat.shiftLeft 0x42a24200ff43bf43 64) 0xfe43fd43bd43fc43))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff42fe42be42fd42 64) 0xfc42bc42ff32fe32) 64) 0xde32fd32fc32dc32) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff41bf41fe41fd41 64) 0xbd41fc41ff31fe31) 64) 0xfd31fc31ff21fe21)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfd21fc21ff40fe40 64) 0xbe40fd40fc40bc40) 64) 0xff30fe30fd30fc30) 128) (Nat.lor (Nat.shiftLeft 0xff20fe20fd20fc20 64) 0xff10fe10fd10fc10))))
  | _ => 0
def s0K4 : Nat → Nat
  | 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a0c800008d00000 64) 0xd800100010600000) 128) (Nat.lor (Nat.shiftLeft 0xae000380128433 64) 0x500000491d800cc5)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa1f2604496000000 64) 0x6000b428523118) 64) 0x1e1b00000aa0051)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10e8364b8013279 64) 0x4a9fcbc734805400) 128) (Nat.lor (Nat.shiftLeft 0x3a188d48e4b00070 64) 0x9b1a0584223160)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2a0000000002 64) 0xd800007d34000004) 64) 0x20700000512c9bd0))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc000f8744e0d4221 64) 0x44c9f000011c0020) 128) (Nat.lor (Nat.shiftLeft 0x800782f120011800 64) 0x1311232048c010)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e8e4501324000 64) 0x18280008017001) 64) 0xd4f44f051ecec120)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x152601478fc8c9 64) 0x238270209d3ba2d0) 64) 0x27c3915822a0521e) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc287270f418a122 64) 0x8a4340332a780491) 64) 0x269b8b8820599cc6)))) 1728) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5451990d6331717d 64) 0x3437400acda53129) 128) (Nat.lor (Nat.shiftLeft 0x107088001a4b07e4 64) 0x51c43c0000000100)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2890e0000000680 64) 0x1000f038c028b) 64) 0x8105060100800100)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x402960800888600 64) 0x101000a80000000) 128) (Nat.lor (Nat.shiftLeft 0x800002850609828c 64) 0x8380804f94b439ea)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8e873e50d0e7aa92 64) 0x1dbd4943b6292879) 64) 0xf5350f5ea4a1cf14))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x943d6292872c5250 64) 0xe7ea2a1cf141439f) 128) (Nat.lor (Nat.shiftLeft 0x2a0875e53d0abaa7 64) 0xa14f54e429f29485)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3d5190a7ca12157d 64) 0x4d42ae29a853d531) 64) 0xa7ca4216b948429)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xea88853e5010a7ca 64) 0x9994f55332d62166) 64) 0x53f548ca78a91967) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd0e32cea1c659f54 64) 0x8cb38a9195794a32) 64) 0xcf214659c428ca7e))))) 3392) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa8994f151329f2a0 64) 0x653d540cb3e86196) 128) (Nat.lor (Nat.shiftLeft 0x750c32d6210659e5 64) 0x40cb3aa819579483)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e729065cf420cb3 64) 0xc84196710832e621) 64) 0x658c420cabca7a0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd754f41cf29e833d 64) 0x53d073aa7a0c754f) 128) (Nat.lor (Nat.shiftLeft 0x419f296839e32d07 64) 0x3865a0cf943419ea)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa4833f5350678a4a 64) 0xe78c941ce19283b) 64) 0x75150678a0a0cf95))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x419f2a6633d54cc 64) 0x67ca918cf55231ce) 128) (Nat.lor (Nat.shiftLeft 0xa1c636e528c6daa5 64) 0x18cf951319eaa263)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e540c67aa818e75 64) 0xc319faa6433c54c) 64) 0x87986590cf952219)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xeaa4435e53886baa 64) 0x710cfd51219e2a24) 64) 0x35f53486b8a690f3) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc921bda82437850 64) 0x4867ca810cf55021) 64) 0x9ea9c813e529033c)))) 1664) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6520670ca409ea8c 64) 0x813e50902bca6205) 128) (Nat.lor (Nat.shiftLeft 0x754c40cf298813d5 64) 0x31033aa6204754c4)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9f290819e321033 64) 0x864204f544409f28) 64) 0x81ba501027ca998)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4f55330cea1e613f 64) 0x548c278a9184fd51) 64) 0x309e2a2619d434c2) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdea4985b14930bba 64) 0x8a6174514c27ca81) 64) 0x84f550309f2a6413))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd54c827ca9104f55 64) 0x220af29c415d5388) 128) (Nat.lor (Nat.shiftLeft 0x39865104fd51209e 64) 0x2a2415f53482b8a6)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x905dd4520ba28a41 64) 0x3f5408278a810730) 64) 0xc8209f2a6213d54c)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x427ea9084f152109 64) 0xfaa2213c54442bea) 64) 0x6885714d10b7a922) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x16c524427ca8084f 64) 0x55010af298215d53) 64) 0x42dca4085b54810))))))
  | _ => 0
def s0K3 : Nat → Nat
  | 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x76440222abd53 64) 0x63e2800f0c000ac0) 64) 0xd002d2c9c025407) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x149800d4b8270411 64) 0xb12478693166930e) 64) 0x48e590308dd58012)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1d0042744076665 64) 0x4053601800003170) 64) 0x281e000080c2058) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4060010d0c0408f0 64) 0x4000c3d4c5250f) 64) 0xf631494387d8d51))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x90a1d63942428d58 64) 0x4548ca8e62d5232a) 64) 0x3988548ca9561152) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x328b594420ca8e62 64) 0x90832a3d94420ca8) 64) 0xd6510832a3584420)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xca8e601083293189 64) 0x53d062c6254f41a3) 64) 0x18953d070f6254f4) 128) (Nat.lor (Nat.shiftLeft 0x18718953d070c625 64) 0x4f418318953d061f)))) 1472) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x658cb418759432d0 64) 0x70c520c9418758c5) 64) 0x5068c6250e31c35) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe528c61d6395131 64) 0x8b189544c6386055) 64) 0x131a3189430c61d6)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x315321c315032c87 64) 0xc540c921d20c850) 64) 0x4861d6395021c394) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8329021f63546409 64) 0x3189531022c6254c) 64) 0x40a3189531030f62))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x54c4087189531030 64) 0xc6254c4083189531) 64) 0x21f658c84087594) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x321028c6250f308b 64) 0x98b548c21c6550d3) 64) 0xa3189434c30d431)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4930c550c514c21d 64) 0x6395320c39503288) 64) 0x21d63150208d5845) 128) (Nat.lor (Nat.shiftLeft 0x40830c540c820875 64) 0x8e54c421d6315210)))))
  | _ => 0
def s0K2 : Nat → Nat
  | 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4 64) 0x4800820cc0000a) 64) 0x2380428338ec6292) 128) (Nat.lor (Nat.shiftLeft 0x87215c7651083281 64) 0x8e4b18a0a0c0c725)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8e5408607396c6a8 64) 0xc81411c943145308) 64) 0x1aec2a0641050571) 128) (Nat.lor (Nat.shiftLeft 0x1503208206392c72 64) 0xa621031c96315210)))
  | _ => 0
def s0N (k : Nat) : Nat :=
  match k with
  | 6 => 1
  | 5 => 50
  | 4 => 165
  | 3 => 60
  | 2 => 10
  | _ => 0
def s0R (k i : Nat) : Nat :=
  match k with
  | 6 => packedAt s0K6 (i*5) 5
  | 5 => packedAt s0K5 (i*16) 16
  | 4 => packedAt s0K4 (i*27) 27
  | 3 => packedAt s0K3 (i*38) 38
  | 2 => packedAt s0K2 (i*49) 49
  | _ => 0
def s0I (k h : Nat) : Nat :=
  match k with
  | 6 => packedAt s0K6 (6+((h/1+packedAt s0K6 (5+(h % 1)*1) 1) % 2)*1) 1
  | 5 => packedAt s0K5 (912+((h/16+packedAt s0K5 (800+(h % 16)*7) 7) % 67)*7) 7
  | 4 => packedAt s0K4 (4895+((h/55+packedAt s0K4 (4455+(h % 55)*8) 8) % 218)*9) 9
  | 3 => packedAt s0K3 (2420+((h/20+packedAt s0K3 (2280+(h % 20)*7) 7) % 73)*7) 7
  | 2 => packedAt s0K2 (502+((h/3+packedAt s0K2 (490+(h % 3)*4) 4) % 16)*5) 5
  | _ => 0
def s0Pos : Nat → Bits
  | 1 => ((16777215 * 2^64 + 9367487224798511103) * 2^64 + 18442310842796995071)
  | 2 => ((15745023 * 2^64 + 18304880685445316576) * 2^64 + 9223303867130592831)
  | 3 => ((16760959 * 2^64 + 18444509730790409215) * 2^64 + 9367485090364641228)
  | 4 => ((127 * 2^64 + 18446726483670989824) * 2^64 + 144115119389675504)
  | 5 => ((16777088 * 2^64 + 2147483647) * 2^64 + 18302628885667246080)
  | _ => 0
def s0Neg : Nat → Bits
  | 1 => ((1115408 * 2^64 + 10106396731697894568) * 2^64 + 11695868647671386325)
  | 2 => ((2394665 * 2^64 + 1167070656582396228) * 2^64 + 6099634396796167722)
  | 3 => ((4363082 * 2^64 + 2634861988801053301) * 2^64 + 1241485018965166924)
  | 4 => ((732276 * 2^64 + 5270480234898213912) * 2^64 + 7047352489535606192)
  | 5 => ((9187448 * 2^64 + 8198537170795656094) * 2^64 + 8650906397665374208)
  | _ => 0
def s0Atlas : Atlas := ⟨6,rawDecor 62 s0Pos s0Neg, (((((((18212782022332563648 * 2^64 + 18212782022332563648) * 2^64 + 18212782022332563648) * 2^64 + 18212782022332563648) * 2^64 + 18212782022332563648) * 2^64 + 18212782022332563648) * 2^64 + 18212782022332563648) * 2^64 + 18212782022332563648), s0N, s0R, (fun _ _ => 0), s0I⟩
end Archive
namespace Archive
open Archive.Model
def s1K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s1K4 : Nat → Nat
  | 0 => (((8388704 * 2^64 + 1245368995247681330) * 2^64 + 16011101736524762162) * 2^64 + 13781504424792865856)
  | _ => 0
def s1K3 : Nat → Nat
  | 0 => (((9558574383784995142 * 2^64 + 6405597286074161507) * 2^64 + 915387829658553394) * 2^64 + 10390233433427493952)
  | _ => 0
def s1K2 : Nat → Nat
  | 0 => ((72568583313509 * 2^64 + 4668558691378927669) * 2^64 + 10678615465919857728)
  | _ => 0
def s1N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 9
  | 3 => 8
  | 2 => 4
  | _ => 0
def s1R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s1K5 (i*5) 5
  | 4 => packedAt s1K4 (i*16) 16
  | 3 => packedAt s1K3 (i*27) 27
  | 2 => packedAt s1K2 (i*38) 38
  | _ => 0
def s1I (k h : Nat) : Nat :=
  match k with
  | 5 => packedAt s1K5 (6+((h/1+packedAt s1K5 (5+(h % 1)*1) 1) % 2)*1) 1
  | 4 => packedAt s1K4 (156+((h/3+packedAt s1K4 (144+(h % 3)*4) 4) % 12)*5) 5
  | 3 => packedAt s1K3 (224+((h/2+packedAt s1K3 (216+(h % 2)*4) 4) % 10)*4) 4
  | 2 => packedAt s1K2 (155+((h/1+packedAt s1K2 (152+(h % 1)*3) 3) % 7)*3) 3
  | _ => 0
def s1Pos : Nat → Bits
  | 0 => ((16777215 * 2^64 + 16176929860457857023) * 2^64 + 18446189919819788799)
  | 2 => ((8518671 * 2^64 + 18411841176581145537) * 2^64 + 17311828721271983679)
  | 3 => ((16646159 * 2^64 + 18445635499700257790) * 2^64 + 18013880997613516)
  | 4 => ((15 * 2^64 + 18446726490113440768) * 2^64 + 18014364183039984)
  | 5 => ((16777200 * 2^64 + 8589934591) * 2^64 + 18428729675233619968)
  | _ => 0
def s1Neg : Nat → Bits
  | 0 => ((8923136 * 2^64 + 2522051525456987202) * 2^64 + 1263823232029724885)
  | 2 => ((2380182 * 2^64 + 4907029344863592849) * 2^64 + 11679180002834925098)
  | 3 => ((1350314 * 2^64 + 9883406751022727924) * 2^64 + 9558702218599959372)
  | 4 => ((5858125 * 2^64 + 1320262388262758433) * 2^64 + 664745352095337904)
  | 5 => ((6390670 * 2^64 + 2045492098882761529) * 2^64 + 14844361644233678848)
  | _ => 0
def s1Atlas : Atlas := ⟨5,rawDecor 61 s1Pos s1Neg, (((((((18062436906848788640 * 2^64 + 18062436906848788640) * 2^64 + 18062436906848788640) * 2^64 + 18062436906848788640) * 2^64 + 18062436906848788640) * 2^64 + 18062436906848788640) * 2^64 + 18062436906848788640) * 2^64 + 18062436906848788640), s1N, s1R, (fun _ _ => 0), s1I⟩
end Archive
namespace Archive
open Archive.Model
def s2K4 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s2N (k : Nat) : Nat :=
  match k with
  | 4 => 1
  | _ => 0
def s2R (k i : Nat) : Nat :=
  match k with
  | 4 => packedAt s2K4 (i*5) 5
  | _ => 0
def s2I (k h : Nat) : Nat :=
  match k with
  | 4 => packedAt s2K4 (6+((h/1+packedAt s2K4 (5+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s2Pos : Nat → Bits
  | 0 => ((16648191 * 2^64 + 18446464795642167280) * 2^64 + 4611685745671684039)
  | 1 => ((16775183 * 2^64 + 16158913298309284351) * 2^64 + 13976939033611455736)
  | 3 => ((16777200 * 2^64 + 18014398508433919) * 2^64 + 18302646477815804159)
  | 4 => (18014398509481472 * 2^64 + 17592185782527)
  | 5 => ((16777215 * 2^64 + 18428729709559807999) * 2^64 + 18446726481557061376)
  | _ => 0
def s2Neg : Nat → Bits
  | 0 => ((1192097 * 2^64 + 4972286325084490289) * 2^64 + 750098695874549187)
  | 1 => ((5526114 * 2^64 + 10183241786294970581) * 2^64 + 5292052108444617944)
  | 3 => ((8954180 * 2^64 + 15106278922185097577) * 2^64 + 12403557289456529517)
  | 4 => ((13747595 * 2^64 + 2177650155261225996) * 2^64 + 2397197291929469110)
  | 5 => ((14747148 * 2^64 + 1743141023339278734) * 2^64 + 3568821436978670080)
  | _ => 0
def s2Atlas : Atlas := ⟨4,rawDecor 59 s2Pos s2Neg, (((((((17197820544972488704 * 2^64 + 17197820544972488704) * 2^64 + 17197820544972488704) * 2^64 + 17197820544972488704) * 2^64 + 17197820544972488704) * 2^64 + 17197820544972488704) * 2^64 + 17197820544972488704) * 2^64 + 17197820544972488704), s2N, s2R, (fun _ _ => 0), s2I⟩
end Archive
namespace Archive
open Archive.Model
def s3K3 : Nat → Nat
  | 0 => 0xf
  | _ => 0
def s3N (k : Nat) : Nat :=
  match k with
  | 3 => 1
  | _ => 0
def s3R (k i : Nat) : Nat :=
  match k with
  | 3 => packedAt s3K3 (i*4) 4
  | _ => 0
def s3I (k h : Nat) : Nat :=
  match k with
  | 3 => packedAt s3K3 (5+((h/1+packedAt s3K3 (4+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s3Pos : Nat → Bits
  | 0 => ((16777215 * 2^64 + 18446744073709551615) * 2^64 + 13821543927799903219)
  | 1 => 0xdbf19f3f1c3f8d9c
  | 2 => ((16777215 * 2^64 + 18446744073709551615) * 2^64 + 17293294802988695071)
  | 5 => 0xf3ffe03fffc00fe0
  | _ => 0
def s3Neg : Nat → Bits
  | 0 => ((16777215 * 2^64 + 18446744073709551615) * 2^64 + 4639834650582786225)
  | 1 => 0x24ac285909932594
  | 2 => 0x1101502242244a0a
  | 5 => 0xe091ab493064f40
  | _ => 0
def s3Atlas : Atlas := ⟨3,rawDecor 39 s3Pos s3Neg, (((((((16927600443941511392 * 2^64 + 16927600443941511392) * 2^64 + 16927600443941511392) * 2^64 + 16927600443941511392) * 2^64 + 16927600443941511392) * 2^64 + 16927600443941511392) * 2^64 + 16927600443941511392) * 2^64 + 16927600443941511392), s3N, s3R, (fun _ _ => 0), s3I⟩
end Archive
namespace Archive
open Archive.Model
def s4K4 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s4N (k : Nat) : Nat :=
  match k with
  | 4 => 1
  | _ => 0
def s4R (k i : Nat) : Nat :=
  match k with
  | 4 => packedAt s4K4 (i*5) 5
  | _ => 0
def s4I (k h : Nat) : Nat :=
  match k with
  | 4 => packedAt s4K4 (6+((h/1+packedAt s4K4 (5+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s4Pos : Nat → Bits
  | 0 => ((2097151 * 2^64 + 288094003421839119) * 2^64 + 18445653290508516979)
  | 1 => ((14711839 * 2^64 + 18167516635198326768) * 2^64 + 17311802881702736796)
  | 2 => ((16744479 * 2^64 + 18446744073642444799) * 2^64 + 18014398501209087)
  | 3 => ((31 * 2^64 + 18437737011893762048) * 2^64 + 18013299031278560)
  | 5 => ((16777184 * 2^64 + 137438953471) * 2^64 + 18428729675233623040)
  | _ => 0
def s4Neg : Nat → Bits
  | 0 => ((4393217 * 2^64 + 1747700704818243841) * 2^64 + 5876363605221447217)
  | 1 => ((13177122 * 2^64 + 2939180025949528848) * 2^64 + 7103628678601945748)
  | 2 => ((270932 * 2^64 + 4689445759627592874) * 2^64 + 297891003971486026)
  | 3 => ((9853848 * 2^64 + 10558507756339769480) * 2^64 + 5276983475284345824)
  | 5 => ((1597968 * 2^64 + 16363938197343356620) * 2^64 + 10232758947630409728)
  | _ => 0
def s4Atlas : Atlas := ⟨4,rawDecor 47 s4Pos s4Neg, (((((((17215835218139734240 * 2^64 + 17215835218139734240) * 2^64 + 17215835218139734240) * 2^64 + 17215835218139734240) * 2^64 + 17215835218139734240) * 2^64 + 17215835218139734240) * 2^64 + 17215835218139734240) * 2^64 + 17215835218139734240), s4N, s4R, (fun _ _ => 0), s4I⟩
end Archive
namespace Archive
open Archive.Model
def s5K5 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def s5K4 : Nat → Nat
  | 0 => (((369852720546048 * 2^64 + 1163056943976398403) * 2^64 + 13565928685512685328) * 2^64 + 18019171562356273424)
  | _ => 0
def s5K3 : Nat → Nat
  | 0 => (((((10376548800296681476 * 2^64 + 3498192031531987592) * 2^64 + 8684735644468553922) * 2^64 + 1820637612546099316) * 2^64 + 15046822751176339523) * 2^64 + 4916251188250348816)
  | _ => 0
def s5K2 : Nat → Nat
  | 0 => 0x2926390d10
  | _ => 0
def s5N (k : Nat) : Nat :=
  match k with
  | 5 => 1
  | 4 => 10
  | 3 => 11
  | 2 => 1
  | _ => 0
def s5R (k i : Nat) : Nat :=
  match k with
  | 5 => packedAt s5K5 (i*5) 5
  | 4 => packedAt s5K4 (i*16) 16
  | 3 => packedAt s5K3 (i*27) 27
  | 2 => packedAt s5K2 (i*38) 38
  | _ => 0
def s5I (k h : Nat) : Nat :=
  match k with
  | 5 => packedAt s5K5 (6+((h/1+packedAt s5K5 (5+(h % 1)*1) 1) % 2)*1) 1
  | 4 => packedAt s5K4 (172+((h/3+packedAt s5K4 (160+(h % 3)*4) 4) % 14)*5) 5
  | 3 => packedAt s5K3 (309+((h/3+packedAt s5K3 (297+(h % 3)*4) 4) % 15)*5) 5
  | 2 => packedAt s5K2 (39+((h/1+packedAt s5K2 (38+(h % 1)*1) 1) % 2)*1) 1
  | _ => 0
def s5Pos : Nat → Bits
  | 0 => ((16712703 * 2^64 + 9367470178335973631) * 2^64 + 9797721456189361779)
  | 1 => ((2096143 * 2^64 + 18304880152737742599) * 2^64 + 17906180172742947740)
  | 2 => ((2097151 * 2^64 + 18446744073709027335) * 2^64 + 18446744073701195775)
  | 3 => ((14680079 * 2^64 + 18444492291075735544) * 2^64 + 36020000993018848)
  | 4 => ((16777200 * 2^64 + 17179869183) * 2^64 + 18410715276757695488)
  | _ => 0
def s5Neg : Nat → Bits
  | 0 => ((4802664 * 2^64 + 10110909724171007145) * 2^64 + 14167284574658348593)
  | 1 => ((13244713 * 2^64 + 1455307367787967906) * 2^64 + 14712352430401278612)
  | 2 => ((270466 * 2^64 + 2343138445012500484) * 2^64 + 1243293838336862538)
  | 3 => ((8958660 * 2^64 + 5269461263168357936) * 2^64 + 33321851781809120)
  | 4 => ((1098504 * 2^64 + 8198535265575704775) * 2^64 + 7349879199351143424)
  | _ => 0
def s5Atlas : Atlas := ⟨5,rawDecor 31 s5Pos s5Neg, (((((((18365926537370329312 * 2^64 + 18365926537370329312) * 2^64 + 18365926537370329312) * 2^64 + 18365926537370329312) * 2^64 + 18365926537370329312) * 2^64 + 18365926537370329312) * 2^64 + 18365926537370329312) * 2^64 + 18365926537370329312), s5N, s5R, (fun _ _ => 0), s5I⟩
end Archive
namespace Archive
open Archive.Model
def gbK8 : Nat → Nat
  | 0 => 0x3f
  | _ => 0
def gbK7 : Nat → Nat
  | 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa828c108a 64) 0x1a00060e0f802005) 64) 0x178d089180000000) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1299001b0d83 64) 0x84920780001e0700) 64) 0x980169400)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e8013801300 64) 0x1c001d9891000b0c) 64) 0x958580151f000017) 128) (Nat.lor (Nat.shiftLeft 0x1496069b80800000 64) 0x801180e800b84))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x209c80001f8019 64) 0x8000090000018010) 64) 0xf1a801d000003) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000000000203 64) 0x610004020420000) 64) 0x18302042000210)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x101ffd5001fe54 64) 0x7f55007fc5401f) 64) 0xfd4c01fe53007f54) 128) (Nat.lor (Nat.shiftLeft 0xc07fc53007fd0c01 64) 0xfe43006f90c01fd4)))) 1408) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3007f10c01bc4301 64) 0xffd48017f52007f9) 64) 0x4801fd52005f5480) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fc52007fd0801fe 64) 0x42007f50801fc420) 64) 0x7fcc801fe32007f)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c801fc3201ffd44 64) 0x5fe51007f54405f) 64) 0xc51007fd0405fe41) 128) (Nat.lor (Nat.shiftLeft 0x7f50405fc41007 64) 0xfcc405fe31007f4c))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x405fc31007fc8405 64) 0xfe21007f48405fc2) 64) 0x100ffd4003fe5000) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff54003fc5000ffd 64) 0x3fe4000ff5000) 64) 0x3fc4000ffcc003fe)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3000ff4c003fc300 64) 0xffc8003fe2000ff) 64) 0x48003fc2000ffc40) 128) (Nat.lor (Nat.shiftLeft 0x3f71000ff84003f 64) 0xd1000fd44003fc10)))))
  | _ => 0
def gbK6 : Nat → Nat
  | 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20640fbf98c32057 64) 0x7c861902bbc430c8) 128) (Nat.lor (Nat.shiftLeft 0xb7f3106405dfd48 64) 0x3202efaa419017df)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x320c80bf71906405 64) 0xf74c832007da6419) 128) (Nat.lor (Nat.shiftLeft 0xafe610c8017eb0 64) 0x86402bf1843202df))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xec019006fe600c81 64) 0xd7eb006401bf1803) 128) (Nat.lor (Nat.shiftLeft 0x2077ee201903bf51 64) 0xc8057fb2aa200b)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfd9151035f8c8a88 64) 0x2ff63544017e31a) 128) (Nat.lor (Nat.shiftLeft 0xa200ef90d5100778 64) 0x86a8802ff625440b)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7e312a203dfd4951 64) 0x6faa4a880aff61) 128) (Nat.lor (Nat.shiftLeft 0x54407fba8aa202df 64) 0x94551016f8a2a880)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf4515441b7fb02a 64) 0x201bf9815106dfac) 128) (Nat.lor (Nat.shiftLeft 0xa8806fc6054405f 64) 0xb882a20dfd441510))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x35fecba080efe65d 64) 0x4017eb2e8206bf1) 128) (Nat.lor (Nat.shiftLeft 0x9741015fcc9a081b 64) 0xbe54d0401deaa682)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf98f41005fac7 64) 0xa0803be43d040dde) 128) (Nat.lor (Nat.shiftLeft 0x21e8205bf98b4100 64) 0x5fac5a08037f52d0))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x401bea968206efd0 64) 0xb410077a85a080af) 128) (Nat.lor (Nat.shiftLeft 0xd61d0405df20e820 64) 0x2fd907410177883a)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x81aff60d04037f3 64) 0x6820cbf5834100d) 128) (Nat.lor (Nat.shiftLeft 0xf8c1a080bf710d04 64) 0x19fa8868200bfd95))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4101dfccaa0802fd 64) 0x65504077e32a8202) 128) (Nat.lor (Nat.shiftLeft 0xbfd91410077ca8a0 64) 0x803bd54504017fb1)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa8200f7d8d41005b 64) 0xec6a0802fc635040) 128) (Nat.lor (Nat.shiftLeft 0x1ee31a8200b718d4 64) 0x10077c86a0803bc4)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3504017fb128205b 64) 0xf18941006fea4a08) 128) (Nat.lor (Nat.shiftLeft 0x37d5250401dfa12 64) 0x8200ef50941015fe)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc2a081bf74150405 64) 0xdf20a8202ef10541) 128) (Nat.lor (Nat.shiftLeft 0x17e882a082eff60 64) 0x504037f302820bbf))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5814100df8c0a080 64) 0xbf71050417fa8828) 128) (Nat.lor (Nat.shiftLeft 0x200bfd973101dfcc 64) 0xb98802fd65cc4077)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe32e6200bfd93310 64) 0x35fcc998802fd64c) 128) (Nat.lor (Nat.shiftLeft 0xc40d7e3266202bf9 64) 0x8f310577c879882b)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbc43cc40b7f31662 64) 0xbf58b31006fea5) 128) (Nat.lor (Nat.shiftLeft 0x988037d52cc401ef 64) 0x9966200f74cb3101)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5fac39880bde31cc 64) 0x405fb18e6202f70c) 128) (Nat.lor (Nat.shiftLeft 0x731017e84398826f 64) 0xf60cc4037f306620))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9bf5833100df8c19 64) 0x880bf710cc413fa8) 128) (Nat.lor (Nat.shiftLeft 0x866200bfd953101d 64) 0xfcca98802fd654c4)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x77e32a6200bfd91 64) 0x310077ec898802bf) 128) (Nat.lor (Nat.shiftLeft 0x644c40d7f3226200 64) 0xbf59131035f8c898)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x803bc644c4015e32 64) 0x26202bfd8d310077) 128) (Nat.lor (Nat.shiftLeft 0xc8698803bc434c40 64) 0x17fb126205bf1893)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1006fea4988037d5 64) 0x24c401ef9926200f) 128) (Nat.lor (Nat.shiftLeft 0x74c931015fec2988 64) 0x3f7314c405ef18a))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6202f70c531017e8 64) 0x6298822ff604c403) 128) (Nat.lor (Nat.shiftLeft 0x7f3026208bf58131 64) 0xdf8c09880bf710)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c411fa8826205bf 64) 0xd972101dfccb9081) 128) (Nat.lor (Nat.shiftLeft 0x77e65c84073f32e4 64) 0x200bf5972102efac))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb908027d65c840b7 64) 0xe32e4205bfd93210) 128) (Nat.lor (Nat.shiftLeft 0x35fcc990802fd64c 64) 0x840b7e3264205bfd)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8f21005fcc790802 64) 0xfd63c840b7e31e42) 128) (Nat.lor (Nat.shiftLeft 0xef90f210077887 64) 0x9080afe62c840bbf))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa964205df54b2101 64) 0x5fac390803f731c8) 128) (Nat.lor (Nat.shiftLeft 0x405fa18e4202fb88 64) 0x721017ec439080be)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc21c840b7fb06420 64) 0x1bf9832103dfac19) 128) (Nat.lor (Nat.shiftLeft 0x806fc60c8405fb8 64) 0x864207fd44321005)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfeca9080efe65484 64) 0x17eb2a4203bf195) 128) (Nat.lor (Nat.shiftLeft 0x21005fec89081afe 64) 0x64484017eb224206)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf19121005fec690 64) 0x802fe63484017eb1) 128) (Nat.lor (Nat.shiftLeft 0xa4200bf18d210077 64) 0xc8690803bc434840))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x57fb124200dfd492 64) 0x1006faa49080aff6) 128) (Nat.lor (Nat.shiftLeft 0x14840bfb90a4202f 64) 0xb88521017d842908)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf421484097fb02 64) 0x4201bf98121025fa) 128) (Nat.lor (Nat.shiftLeft 0xc090806fc6048405 64) 0xfb8824204fd44121)))))))
  | 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x77c205482dbf882a 64) 0x416ddc41520b6fc2) 128) (Nat.lor (Nat.shiftLeft 0xa905b7d105482db 64) 0xa882a416df041520)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x35fecba100efe65d 64) 0x8017eb2e8406bf1) 128) (Nat.lor (Nat.shiftLeft 0x9742005fcc7a1002 64) 0xfd63d0801df21e84))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6ef10f42006fea5 64) 0xa10037d52d08057f) 128) (Nat.lor (Nat.shiftLeft 0x30e8400bf5874201 64) 0x5f8c3a101aff60d0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8037f3068415bf58 64) 0x34200df8c1a101bb) 128) (Nat.lor (Nat.shiftLeft 0xf40d082bdea06841 64) 0x5fdc43420afea21a)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1016ff65908077f3 64) 0x2c8405df9964201c) 128) (Nat.lor (Nat.shiftLeft 0xfccb21002fd65908 64) 0xbbeb2c84009f596)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4202df8cb2104efd 64) 0x6490801df2a48400) 128) (Nat.lor (Nat.shiftLeft 0xef55242005fcc721 64) 0x17de63908016f31))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8400bf58e4202fb 64) 0xac721002dd639080) 128) (Nat.lor (Nat.shiftLeft 0x1df21c8400ef10e4 64) 0x202dfcc5210177f5)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x29080bbea948405e 64) 0xfd0a42037de85210) 128) (Nat.lor (Nat.shiftLeft 0xafe61908017eb0c 64) 0x8402bf1864202dfe))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc121006fe6090829 64) 0x7eb048401bf18242) 128) (Nat.lor (Nat.shiftLeft 0xa7ee2121053f510 64) 0x908017fb2a8403bf)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x99542005facaa100 64) 0xefc65508017fb1a8) 128) (Nat.lor (Nat.shiftLeft 0x400bf18d420077c8 64) 0x6a1003bc4350801b))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfa928400df549420 64) 0x37de84a1017be425) 128) (Nat.lor (Nat.shiftLeft 0x8017fb0a8402bf9 64) 0x8542015f8c2a104e)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff60508037f30284 64) 0x13bf5814200df8c0) 128) (Nat.lor (Nat.shiftLeft 0xa104fbf4050827de 64) 0xa028413fdc414209)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfea20a1016ff6510 64) 0x8077f3288405df99) 128) (Nat.lor (Nat.shiftLeft 0x44201cfcca21002f 64) 0xd651080bbeb28840)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9f5944202df8ca2 64) 0x101afe641080ddf2) 128) (Nat.lor (Nat.shiftLeft 0xa08400ef55042005 64) 0xfcc621002fd63108))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1df2188406ef10c 64) 0x4202dfcc4210177f) 128) (Nat.lor (Nat.shiftLeft 0x521080bbea908405 64) 0xefd084202fdc8421)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x17bd421080df6a1 64) 0x8402bf98442005f) 128) (Nat.lor (Nat.shiftLeft 0xac22100afc611080 64) 0xb7fb008401bf9804)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2095fac021006fc6 64) 0x10825fb8808412f) 128) (Nat.lor (Nat.shiftLeft 0xd44042005fecb990 64) 0xefe65cc8017eb2e)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6403bf19732005fe 64) 0xc99901afe64cc801) 128) (Nat.lor (Nat.shiftLeft 0x7eb266406bf19332 64) 0x7be879902bbe43))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcc815de21e6400f7 64) 0x10f3200738879900) 128) (Nat.lor (Nat.shiftLeft 0x37f52cc801bea966 64) 0x402bf98732005fac)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x39900afc61cc81f7 64) 0xfb066401bf983320) 128) (Nat.lor (Nat.shiftLeft 0x7dfac199006fc60c 64) 0xc81fef986640ff74)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc33207fee219903f 64) 0xf510cc80b7fb2c64) 128) (Nat.lor (Nat.shiftLeft 0x3bf9963202efccb 64) 0x1900e7e658c8017e)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb2c6405df5963200 64) 0x4facb19016fc658c) 128) (Nat.lor (Nat.shiftLeft 0x80b7fb246406bf99 64) 0x23202f7cc919002b))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe648c8017eb24640 64) 0x5ef592320057ac91) 128) (Nat.lor (Nat.shiftLeft 0x9016fc648c8217eb 64) 0x1c6400ef90e32007)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x788719016fe628c8 64) 0xbbfa946405df54a) 128) (Nat.lor (Nat.shiftLeft 0x3202fbe6519003ef 64) 0x328c8057f30c6400))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf58632015f8c319 64) 0x16ff608c8037f30) 128) (Nat.lor (Nat.shiftLeft 0x46411bf5823200df 64) 0x8c119047f7108c82)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fa8846400bfd953 64) 0x201dfcca99002fd6) 128) (Nat.lor (Nat.shiftLeft 0x54c8077e32a6400b 64) 0xfd91320077ec8990))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2bf644c80d7f322 64) 0x6400bf59132035f8) 128) (Nat.lor (Nat.shiftLeft 0xc899003bc644c801 64) 0x5e3226400f7d0d32)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x77c8699003bc43 64) 0x4c801ee21a6400e7) 128) (Nat.lor (Nat.shiftLeft 0x10d32006fea49900 64) 0x37d524c801f79926)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x405f78c932005fec 64) 0x299003f7614c8017) 128) (Nat.lor (Nat.shiftLeft 0xbb0a6402bf985320 64) 0x15f8c299003f4614)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8057a30a6410bfd 64) 0x813200dfcc099042) 128) (Nat.lor (Nat.shiftLeft 0xfd604c8037e30264 64) 0x10f7cc132087ba60))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x99043f7104c821fa 64) 0x8826405bfd943201) 128) (Nat.lor (Nat.shiftLeft 0xdfcca190177e650c 64) 0x8073f3286400bf59)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x43202efaca190027 64) 0xd650c80b7e328640) 128) (Nat.lor (Nat.shiftLeft 0x5bfd9032035fcc81 64) 0x9002fd640c80b7e3)))))))
  | 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4300df8c02181bbf 64) 0x4010c37df200861b) 128) (Nat.lor (Nat.shiftLeft 0xef50043037788021 64) 0x86fdf3010c37ee98)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861bfdc40430dfe 64) 0xa202182bbf6510c3) 128) (Nat.lor (Nat.shiftLeft 0xbdf3288600cf9944 64) 0x30077aca218033d6))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x510c15de328860ae 64) 0xf98c430f57cc6218) 128) (Nat.lor (Nat.shiftLeft 0x39e6310c3bdfa98 64) 0x861de7d4c430577c)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa621803bd5310c15 64) 0xde298861de714c43) 128) (Nat.lor (Nat.shiftLeft 0x577ec421803be62 64) 0x10c01deb10860aef)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x188430ef7ea42187 64) 0x7bc5210c15dfb088) 128) (Nat.lor (Nat.shiftLeft 0x61cef984430077ac 64) 0x22182bbc6110c3bd)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfa88861cef944430 64) 0xe778a221873be311) 128) (Nat.lor (Nat.shiftLeft 0xc39cf188860aef0 64) 0xc4430e7386221873))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbe2110c39de10886 64) 0xaefd80430df7cc0) 128) (Nat.lor (Nat.shiftLeft 0x2186fbd6010c15de 64) 0x300861befd40430d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7ca02186fbd5010 64) 0xc37de280860aefcc) 128) (Nat.lor (Nat.shiftLeft 0x430df3e602186fb 64) 0xe3010c37de980861))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbe74c04305778602 64) 0x186fbf2010c37df1) 128) (Nat.lor (Nat.shiftLeft 0x861bef480430df 64) 0x78402186fbf1010c)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x37db880861bef840 64) 0x430df7a202186fb5) 128) (Nat.lor (Nat.shiftLeft 0x1010c37de0808603 64) 0xdfd935201efcc9a9))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf3e64d4807beb2 64) 0x6a403cf5935201ef) 128) (Nat.lor (Nat.shiftLeft 0x8c9a900f7f63d480 64) 0x7bf31ea403df58f5)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x201ef8c7a90037f4 64) 0x3d4801bf21ea400c) 128) (Nat.lor (Nat.shiftLeft 0xf90f52006fa87a90 64) 0x37c43d48019e21e)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa403dfd875201efc 64) 0xc3a900f7d61d4807) 128) (Nat.lor (Nat.shiftLeft 0xbe30ea41adf90752 64) 0xd6f883a906b7e31)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd4835be18ea41adf 64) 0x8875202ef843a900) 128) (Nat.lor (Nat.shiftLeft 0xf7f60d4807bf306a 64) 0x403df5835201ef8c))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a90677f40d4833b 64) 0xf206a419df503520) 128) (Nat.lor (Nat.shiftLeft 0xcef881a90677f30d 64) 0x4833bf186a419df4)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc3520cef861a9017 64) 0x7f20d4833bf106a4) 128) (Nat.lor (Nat.shiftLeft 0x19df4835202ef841 64) 0xa90677f10d4833bb)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x886a419df843520c 64) 0xefa21a90677510d4) 128) (Nat.lor (Nat.shiftLeft 0x833be086a403bf59 64) 0x6520b4facb2901af)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe64948017eb24a40 64) 0xbf98e52005fac72) 128) (Nat.lor (Nat.shiftLeft 0x9003be4394801de2 64) 0x1ca405bf98a5202e))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfea52900fef52948 64) 0x7b7a94a405fb14a) 128) (Nat.lor (Nat.shiftLeft 0x52015fcc329002fd 64) 0x61948057e30ca405)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbfd825200dfcc129 64) 0x62fd60948037e30) 128) (Nat.lor (Nat.shiftLeft 0x4a405fbc82520c7d 64) 0xa4129063f7109483)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fa884a405bfd955 64) 0x2005fec8a901afc6) 128) (Nat.lor (Nat.shiftLeft 0x454807bfaa2a400d 64) 0xf95152006faa8a90)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7c54548017fb1a 64) 0xa400bf18d5201efe) 128) (Nat.lor (Nat.shiftLeft 0xa6a90037e5354801 64) 0xbea9aa403df14d52))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x77c86a9003bc43 64) 0x548077fb12a403fb) 128) (Nat.lor (Nat.shiftLeft 0xd495202efca4a901 64) 0x77c5254807f6292a)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400bfd8552015fcc 64) 0x2a900afc6154807b) 128) (Nat.lor (Nat.shiftLeft 0xfa8aa417df945520 64) 0x1ef8a2a905aff605))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x48037f302a416bf5 64) 0x815200df8c0a900f) 128) (Nat.lor (Nat.shiftLeft 0x7f505482dbf282a4 64) 0x16df5415201ef8a0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa905bef205482df6 64) 0x902a416fdc41520b) 128) (Nat.lor (Nat.shiftLeft 0x7ea20a90037f6454 64) 0x801bf322a400df59))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x152006f8c8a90037 64) 0xf6354801bf31aa40) 128) (Nat.lor (Nat.shiftLeft 0xdf58d52006f8c6a 64) 0x90037f4354801bf2)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1aa400cf90d52006 64) 0xfa86a90037c43548) 128) (Nat.lor (Nat.shiftLeft 0x19e21aa403dfd89 64) 0x5201cfec4a900f6f)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6254801bfb0aa417 64) 0xdf98552006fac2a9) 128) (Nat.lor (Nat.shiftLeft 0x5f7c615482fbf20 64) 0xaa417df105520bef)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc62a905f7c315482 64) 0xfbf10aa405df0855) 128) (Nat.lor (Nat.shiftLeft 0x20b6fec0a905b7e6 64) 0x5482dbeb02a416d))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf181520b6fe80a90 64) 0x5b7e405482dbea02) 128) (Nat.lor (Nat.shiftLeft 0xa416df101520b6fe 64) 0x60a905b7e305482d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbe982a416df0c152 64) 0x2efe40a905b6f20) 128) (Nat.lor (Nat.shiftLeft 0x5482dbf102a416df 64) 0x481520b6da40a901)))))))
  | 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfb1aa800b7d8d540 64) 0x5f8c6aa003dc635) 128) (Nat.lor (Nat.shiftLeft 0x50016e31aa803dfd 64) 0x4d54005fec4aa016)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfc6255007bfa92a8 64) 0xbfd8554015fcc2) 128) (Nat.lor (Nat.shiftLeft 0xaa00afc615504f7f 64) 0xb02a801bf9815413))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdfac0aa006fc6055 64) 0x4fbf282a803df14) 128) (Nat.lor (Nat.shiftLeft 0x15413f7e80aa09fb 64) 0xd405504ffb882a82)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fd4415401dfacb2 64) 0x981afe6494c017eb) 128) (Nat.lor (Nat.shiftLeft 0x24a603bf98e5301e 64) 0xfea72980fdf5394c)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7afa9ca603f714e 64) 0x5302dfcc529802fd) 128) (Nat.lor (Nat.shiftLeft 0x6294c07bfa94a602 64) 0xbf98653005fac329)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80afc6194c4d7fb0 64) 0x4a601bf98253135f) 128) (Nat.lor (Nat.shiftLeft 0xac129806fc6094c4 64) 0xdbf284a603df1425))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3137be612989bdd3 64) 0x94c4dfb884a626f) 128) (Nat.lor (Nat.shiftLeft 0xd4425301dfecaa98 64) 0x2ff6454c01dfb22)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa600afd9153035f8 64) 0xc8a9803bc6454c01) 128) (Nat.lor (Nat.shiftLeft 0x5e322a603dfd5153 64) 0x6faa8a980eff63))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x54c07efa9aa600df 64) 0x94d5301ef8a6a980) 128) (Nat.lor (Nat.shiftLeft 0xfdc5354c017fb12a 64) 0x605bf1895301efea)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a9802ff6154c057 64) 0xf30aa602bf185531) 128) (Nat.lor (Nat.shiftLeft 0x2dfec0a9806fe605 64) 0x4c4b7eb02a601bf1))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x815312fbe60a9897 64) 0xdd3054c4bfb882a6) 128) (Nat.lor (Nat.shiftLeft 0x25fd44153035fecb 64) 0xa180efe65d0c017e)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb2e8606bf1974312 64) 0x7bea7a1893dc53d0) 128) (Nat.lor (Nat.shiftLeft 0xc0b7f3168600bf58 64) 0xb43015fcc3a1802f)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd61d0c057e30e862 64) 0x3f78c74311fb863a) 128) (Nat.lor (Nat.shiftLeft 0x181aff60d0c037f3 64) 0x68622bf5834300d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf8c1a188bdf30d0c 64) 0x45ee9868622fdc43) 128) (Nat.lor (Nat.shiftLeft 0x43117ea21a1802ff 64) 0x6590c077f32c8600))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf5964301df8cb21 64) 0x87efd6490c43dfaa) 128) (Nat.lor (Nat.shiftLeft 0x48600ef952430077 64) 0xaa921887bc5490c0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd7f31c8600efd0e4 64) 0x3037be8721816fe6) 128) (Nat.lor (Nat.shiftLeft 0x290c017eb148602b 64) 0xf98643005fac3218)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xafc6190c41df20c 64) 0x8620ef106430f5fe) 128) (Nat.lor (Nat.shiftLeft 0xc121806fe6090c3d 64) 0x7eb048601bf18243)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf77e812187bbe40 64) 0x90c3ddea04861eef) 128) (Nat.lor (Nat.shiftLeft 0x102430f7ee212187 64) 0xbf51090c15dfb2c8))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x621ef996430077ac 64) 0xb2182bbc6590c375) 128) (Nat.lor (Nat.shiftLeft 0xf31c8621efd4e430 64) 0x577ca721803bd539)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc15de29c860aefd 64) 0x8a430077cc521803) 128) (Nat.lor (Nat.shiftLeft 0xbd6290c15de31486 64) 0x21efd4a4310f78a5)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2182bbf6190c41df 64) 0x30c8600ef5864305) 128) (Nat.lor (Nat.shiftLeft 0x778c321887bf5190 64) 0xc41df28c8620ef14)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6431077c632182bb 64) 0xc3190c41df10c862) 128) (Nat.lor (Nat.shiftLeft 0xef086430577ec12 64) 0x187bbe6090c3ddeb))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4860aef182430f7 64) 0x7ea12187bbe5090c) 128) (Nat.lor (Nat.shiftLeft 0x3ddea84861eef142 64) 0x430577e612187bbe)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3090c3dde984860a 64) 0xef0c2430f77e4121) 128) (Nat.lor (Nat.shiftLeft 0x87bbe2090c3dde90 64) 0x4861eef082430f77))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe212187bb71090c3 64) 0xddf084861eef4424) 128) (Nat.lor (Nat.shiftLeft 0x30f76a212187bbc1 64) 0x90c017fb2a8603b)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf99543005facaa18 64) 0xefc6550c0defa1a) 128) (Nat.lor (Nat.shiftLeft 0x8600ef90d43005fe 64) 0xc4a1816fc6250c01))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fb0a8602bf98543 64) 0x15f8c2a187eff60) 128) (Nat.lor (Nat.shiftLeft 0x50c037f302861fbf 64) 0x5814300df8c0a187)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff71050c3ffa8828 64) 0x606bfd944301dfcc) 128) (Nat.lor (Nat.shiftLeft 0xa2181b7e6510c073 64) 0xf3288600bf594430)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x36faca218027d651 64) 0xc0d7e3288606bf9) 128) (Nat.lor (Nat.shiftLeft 0x90430ef7ea82181b 64) 0xbe5410c01deaa086)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6ef150430f5fcc6 64) 0x21877df5310c3bee) 128) (Nat.lor (Nat.shiftLeft 0x2988606efd0c4303 64) 0x7bc8621803bd4310))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0deea188600e750 64) 0xc4302dfcc421802f) 128) (Nat.lor (Nat.shiftLeft 0xd6210c057f308860 64) 0xbf58443015f8c22)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1873be4110c0dde2 64) 0x8861cf78c4430e7) 128) (Nat.lor (Nat.shiftLeft 0xb8622181aff6010c 64) 0x37f300861bbf580)))))))
  | 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ec00000 64) 0x5e6b30a49fd1f8bd) 128) (Nat.lor (Nat.shiftLeft 0x98a265458df94d32 64) 0x15ae000d780021cb)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfd4d863000000000 64) 0x512e0adc002370d0) 128) (Nat.lor (Nat.shiftLeft 0x3a15eb7225a000ab 64) 0x8003de0000021200))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1d02b0000688d0b 64) 0xb9da23c078e51e80) 128) (Nat.lor (Nat.shiftLeft 0x26e311e28444aded 64) 0xb9ad30202c50235)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x45c003075f6dc 64) 0x400000652d880010) 128) (Nat.lor (Nat.shiftLeft 0x5f25c4000b60000 64) 0x262000274fa0)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41842ca79b0000 64) 0xd8c700058c0bc00) 128) (Nat.lor (Nat.shiftLeft 0x0 64) 0x0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x22e382bb8003430 64) 0x96016000000000) 128) (Nat.lor (Nat.shiftLeft 0x4e4c6909149d6 64) 0x88))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80000064e3e0b100 64) 0x61a0009b2153e20) 128) (Nat.lor (Nat.shiftLeft 0x1e94d2000000 64) 0x6004e36c20993000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5f84e400 64) 0x16919a0000000039) 128) (Nat.lor (Nat.shiftLeft 0xe74d818005e0e2d0 64) 0x30003422941e8000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc680001f53c380 64) 0x6488c00000000000) 128) (Nat.lor (Nat.shiftLeft 0x6680000014e1c 64) 0x90a0000001bc0008)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd24c1f0000e4000a 64) 0xa5801a92183743a8) 128) (Nat.lor (Nat.shiftLeft 0x584a993d8b717a 64) 0x530000000aac9089))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8bb000454002162c 64) 0x69b0f2800000c11c) 128) (Nat.lor (Nat.shiftLeft 0xa8d1b8b2cc615d3 64) 0xeaacc1b9851f4c30)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3387a80003f 64) 0xfab48283384a206) 128) (Nat.lor (Nat.shiftLeft 0x5c8b790000000012 64) 0x20c022135720)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdd2ef0007b957a 64) 0x1000000000c34a6) 128) (Nat.lor (Nat.shiftLeft 0x5643b92702e00000 64) 0x4300000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5b101a235628c40 64) 0x1fa3d8001038733) 128) (Nat.lor (Nat.shiftLeft 0x4e874678005ba619 64) 0x8817e000000b3033))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2cf00000 64) 0x8e0a1000218001b) 128) (Nat.lor (Nat.shiftLeft 0x36ca2d0000058050 64) 0x3a00801000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e00c03000000 64) 0x1c0180082100403) 128) (Nat.lor (Nat.shiftLeft 0x40b0040080240300 64) 0x4010008060000)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1401800006014050 64) 0x1200604c02800000) 128) (Nat.lor (Nat.shiftLeft 0x1c0b80100a01400 64) 0x800000c0000100)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4008000070140000 64) 0x100200200c020010) 128) (Nat.lor (Nat.shiftLeft 0x2803000004 64) 0x100100200403024))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20040180700000 64) 0x80700000c0680) 128) (Nat.lor (Nat.shiftLeft 0x9002028010030240 64) 0x180000d000000048)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400200001004012 64) 0x80180100600006) 128) (Nat.lor (Nat.shiftLeft 0x8000060080000000 64) 0x600c090020280080)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1006000000028110 64) 0x2406001000008) 128) (Nat.lor (Nat.shiftLeft 0xd00e00400006 64) 0x20000000e02c00)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40180800000c0000 64) 0x18008020020) 128) (Nat.lor (Nat.shiftLeft 0x2800802002010020 64) 0x200800400812006))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200000101800408 64) 0x40040000300) 128) (Nat.lor (Nat.shiftLeft 0x80000080b0020000 64) 0x1015010018030010)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x600000805000000 64) 0x101405400001) 128) (Nat.lor (Nat.shiftLeft 0xc0080180a00600 64) 0x280300e0140000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000000000100c0 64) 0xc02805006034000) 128) (Nat.lor (Nat.shiftLeft 0x200002000800000 64) 0xe00001c00)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60060140080300 64) 0x600c0000d0000240) 128) (Nat.lor (Nat.shiftLeft 0x40180080000b0 64) 0x200601c))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00803 64) 0x1100a05) 128) (Nat.lor (Nat.shiftLeft 0x50020100080 64) 0x800600c000020041)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2404002000010050 64) 0x1600200002002000) 128) (Nat.lor (Nat.shiftLeft 0x340280100000408 64) 0x80efd659500d7f32)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a806dfd525401f7 64) 0xea92a00f3f549500) 128) (Nat.lor (Nat.shiftLeft 0xdde2a4a800bf98e5 64) 0x4005fac72a016fe6)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2950017eb14a803d 64) 0xfd4a54015fcc32a0) 128) (Nat.lor (Nat.shiftLeft 0x2fd61950057e30c 64) 0xa806bfd825400dfc))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc12a0a2fd6095003 64) 0x7e304a806efd0254) 128) (Nat.lor (Nat.shiftLeft 0x1477a812a0a3f710 64) 0x95051fa884a806bf)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd955401dfec8aa00 64) 0xfbf545500dbf2a2a) 128) (Nat.lor (Nat.shiftLeft 0x806df1515401f78a 64) 0x8aa002ff6355001e)))))))
  | 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa9800000000da8 64) 0x4daf1504) 128) (Nat.lor (Nat.shiftLeft 0xae8de9de4b6468e8 64) 0x246000000000e64d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd04fe0005c85c89 64) 0xa80c000001b48000) 128) (Nat.lor (Nat.shiftLeft 0x909e8c414356c7c1 64) 0x42a660743a5b9aad))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3367817a97f000d9 64) 0x114aec0012) 128) (Nat.lor (Nat.shiftLeft 0x8000000af8ab29ac 64) 0x94aa80000011cc80)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x65800000000000 64) 0x2d56c1994f00000a) 128) (Nat.lor (Nat.shiftLeft 0x230284820f12a000 64) 0xa7da62836d4338d)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xca3a000b9d320d02 64) 0x30d81b61820f2a59) 128) (Nat.lor (Nat.shiftLeft 0x2b8b929c001070af 64) 0x178ac00d00068c00)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2800000000006 64) 0xc0000009d0000008) 128) (Nat.lor (Nat.shiftLeft 0xf8d60c54f2595c21 64) 0x763bac282a0f3214))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa45a432a1a6194f3 64) 0x1ed14c5058da4c25) 128) (Nat.lor (Nat.shiftLeft 0x662dac8005141ec0 64) 0x8e520ce4d43771)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x645ace726b1ee484 64) 0x2d600294000000) 128) (Nat.lor (Nat.shiftLeft 0x15adf180a1940a4f 64) 0x129326000044ea87))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x825259c278d9056a 64) 0x700000034a8e0cf8) 128) (Nat.lor (Nat.shiftLeft 0x61000da00020f59a 64) 0x2c0001d42107001e)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x546890e61bc0b 64) 0xee1cb9b351f60015) 128) (Nat.lor (Nat.shiftLeft 0x5800000000000000 64) 0x5c000000224))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x98000000a4c00146 64) 0x4163699ba2b12cc5) 128) (Nat.lor (Nat.shiftLeft 0x57b8403f0459c515 64) 0x496b24e2b080e09)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x58e33540386d0961 64) 0x2146734a5807148) 128) (Nat.lor (Nat.shiftLeft 0x3f40012f00000078 64) 0x526dadb8030003a)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe514299bf34cc140 64) 0x2980002688a0b15) 128) (Nat.lor (Nat.shiftLeft 0x6a1b82b8ca244654 64) 0x4397d054d00fba77)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e4b11100001ce84 64) 0x2c02024a0208885) 128) (Nat.lor (Nat.shiftLeft 0xa71e001aaaec0000 64) 0x4ec6e0808))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x124000000f6464 64) 0x89d4eaaa46c00000) 128) (Nat.lor (Nat.shiftLeft 0x36b550904758000b 64) 0xa0003fa5d31a6445)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd2be69ccc89900d1 64) 0xd4ba882a003e6d8c) 128) (Nat.lor (Nat.shiftLeft 0x7097a2ea3c400311 64) 0x7481d8c465c00)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x350006ad6000 64) 0x2b0ba0000000000) 128) (Nat.lor (Nat.shiftLeft 0xa48003 64) 0x2d1eac5c000c6000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x879b0aae2dc6c442 64) 0x280000268d200) 128) (Nat.lor (Nat.shiftLeft 0xae15a1bb5485819 64) 0x81f9236884000000))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4b4000 64) 0x85000131ae148) 128) (Nat.lor (Nat.shiftLeft 0x2b6278b50760527f 64) 0x8091eb0f4b0c0034)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa6660993f2885820 64) 0xc2000220a8a) 128) (Nat.lor (Nat.shiftLeft 0x67000df44f8d83ec 64) 0xd134901e00000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1980000013800021 64) 0xa00000000466388c) 128) (Nat.lor (Nat.shiftLeft 0x7aa243eb14000000 64) 0x5bc002455be791)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x72b503ce00000000 64) 0x2ed00000) 128) (Nat.lor (Nat.shiftLeft 0xb41310000000000 64) 0x5f46f8d01df0b8c))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x74359c25aa9b4f1a 64) 0xdc6ba9a8540ae088) 128) (Nat.lor (Nat.shiftLeft 0xe354619d00044800 64) 0x25c000de12f88f00)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1831cb0003b40 64) 0x0) 128) (Nat.lor (Nat.shiftLeft 0x108900006dc 64) 0x1791de12800000))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44ca500023f0044f 64) 0x99ea440001f92534) 128) (Nat.lor (Nat.shiftLeft 0x55c65ec4e30e4dc0 64) 0x7516a551aa31c550)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3454a800000 64) 0x7600000000000) 128) (Nat.lor (Nat.shiftLeft 0x4140000000000 64) 0x321023440200006))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5abc0003b8002bf2 64) 0xac3592f0803a216d) 128) (Nat.lor (Nat.shiftLeft 0xad0036a6cbd471dc 64) 0x2b8980c002e6ea7c)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x812b8866c0c145b7 64) 0x420e465c127f422c) 128) (Nat.lor (Nat.shiftLeft 0x899f800000964000 64) 0x1fe06d1cae60ce)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a8ed9232208688f 64) 0x8000bc568002d000) 128) (Nat.lor (Nat.shiftLeft 0x108ec0321c64edb 64) 0x8000044cad75a814)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe20014b8ac492e40 64) 0x49af2000b6d3e989) 128) (Nat.lor (Nat.shiftLeft 0x6781b58c13463241 64) 0x834b4b0009cc0017))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc6ae198e41ae0008 64) 0xf49b8bf61eb1d43a) 128) (Nat.lor (Nat.shiftLeft 0xf45b2d6c00209000 64) 0xe000000000000000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x242a42506a08b5b 64) 0xc0140a8000000000) 128) (Nat.lor (Nat.shiftLeft 0x232a84fc6f23b2 64) 0xc2a9c0022f640c48)))))))
  | 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9123a00084 64) 0x80017c61c0038671) 64) 0x2001141a43fed340) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x24d21e808258163 64) 0x86001af800000000) 64) 0x232c836c4a8e3800)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41a00191ada28800 64) 0x1c0000038) 64) 0x3000000920000000) 128) (Nat.lor (Nat.shiftLeft 0x10e2 64) 0xe9306b8800174724))) 640) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2f867c00147 64) 0x8f900040d2a1aa18) 64) 0x20013a3851ca9204) 128) (Nat.lor (Nat.shiftLeft 0xbb8e294c099a0004 64) 0x802880031e3085e1)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbb261000ce9bf800 64) 0x1660c58e2a100041) 64) 0x1a3ae05a8d59689e) 128) (Nat.lor (Nat.shiftLeft 0x10000002ca7c48e0 64) 0x313000000000)))) 1344) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5a4cc00243072 64) 0xb6800662d4414) 64) 0x0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x28627a2040 64) 0x4e40017e8715) 64) 0x58b28cb3660c4628)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f000152b8400098 64) 0x2bcbf86baa5000ca) 64) 0xe22b232e9bc410c) 128) (Nat.lor (Nat.shiftLeft 0x33ca658b1a31bed 64) 0x3d9db58092651af0))) 640) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e8d9c0486412a 64) 0xdbc0030b08a51da9) 64) 0x12e000a24eca1b39) 128) (Nat.lor (Nat.shiftLeft 0x20000037a0300012 64) 0x72d300093c000991)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x98000d90000861a8 64) 0x30959c02800275) 64) 0x5900000068464) 128) (Nat.lor (Nat.shiftLeft 0x87f31f0000000000 64) 0xe09c0000000)))))
  | _ => 0
def gbK5 : Nat → Nat
  | 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd5259232006b7105 64) 0x9232006b51059232) 128) (Nat.lor (Nat.shiftLeft 0x10e3e6590e320063 64) 0xd6590e320ee3e651)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe320063d6510e32 64) 0x4bf7459532034b) 128) (Nat.lor (Nat.shiftLeft 0xc7459532004f7715 64) 0x9532014f47159532))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4fb705953200cf 64) 0x87059532034be76d) 128) (Nat.lor (Nat.shiftLeft 0x91320069d73d9132 64) 0x6b710d9132006b)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x510d9132004f7715 64) 0x9132014f47159132) 128) (Nat.lor (Nat.shiftLeft 0x4be76191320363 64) 0xe75191320363d751)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x91320069f3019132 64) 0x69d3019132006b) 128) (Nat.lor (Nat.shiftLeft 0x71019132006b5101 64) 0x913202cde76d0d32)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2dce72d0d3211ed 64) 0x461d0d32004be769) 128) (Nat.lor (Nat.shiftLeft 0xd321559e7390d32 64) 0x106b46190d32004b))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7610d320e6b4611 64) 0xd320069f6410d32) 128) (Nat.lor (Nat.shiftLeft 0x69d6410d320e6d 64) 0x46110d320059e761)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd320069e7610d32 64) 0x71e7510d320071) 128) (Nat.lor (Nat.shiftLeft 0xd7510d320ee9e651 64) 0xd320ee9c6510d32))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x569f6210d320e69 64) 0xe6110d320e69c611) 128) (Nat.lor (Nat.shiftLeft 0xd320e6946110d32 64) 0x14e9f6010d3214e9)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd6010d3214f97101 64) 0xd3214f951010d32) 128) (Nat.lor (Nat.shiftLeft 0x63f64d49320063 64) 0xc64d49320071c43d))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x49320d67461d4932 64) 0x63f64549320063) 128) (Nat.lor (Nat.shiftLeft 0xc64549320071c435 64) 0x493202f4c3254932)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbe7461549320578 64) 0xc43cc932014f676d) 128) (Nat.lor (Nat.shiftLeft 0x8532006b764d8532 64) 0x6b464d85320079)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x443d8532006b643d 64) 0x8532006b443d8532) 128) (Nat.lor (Nat.shiftLeft 0x67752d85320067 64) 0x552d8532004f770d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8532004f570d8532 64) 0x6b76418532006b) 128) (Nat.lor (Nat.shiftLeft 0x4641853200794431 64) 0x8532005f17018532))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x563e43594320563 64) 0xc435943200677105) 128) (Nat.lor (Nat.shiftLeft 0x9432006751059432 64) 0x4ef764c8320578)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe434c832034be74d 64) 0x8d51004bd74d8d51) 128) (Nat.lor (Nat.shiftLeft 0x69f6310d510569 64) 0xc6310d510147c765)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x49510066f6254951 64) 0x59c73553410569) 128) (Nat.lor (Nat.shiftLeft 0xc4398f41014bc745 64) 0x8f410369c4358f41)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4df7359541004d 64) 0xc7359541014bc765) 128) (Nat.lor (Nat.shiftLeft 0x51410059c7355141 64) 0x11e9d74d8d4111ed))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x710d8d41006d510d 64) 0x8d410569f7418d41) 128) (Nat.lor (Nat.shiftLeft 0x69e5418d410069 64) 0xd5418d410e69e411)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d410e69c4118d41 64) 0xe6d71018d41006d) 128) (Nat.lor (Nat.shiftLeft 0x51018d41014be769 64) 0xd410569c6390d41)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x53d7510d410069 64) 0xf6310d410569c631) 128) (Nat.lor (Nat.shiftLeft 0xd410065f63d4941 64) 0x65c63d49410065)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf63549410065c635 64) 0x49410066f6254941) 128) (Nat.lor (Nat.shiftLeft 0x2e6c62549410069 64) 0xc63d0941014bc765))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9410069c6350941 64) 0xe4de73d9331014d) 128) (Nat.lor (Nat.shiftLeft 0xd76ccb31015d4714 64) 0xcb31004bf7459531)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x34bc7459531034b 64) 0xe76d9131106b710d) 128) (Nat.lor (Nat.shiftLeft 0x9131006b510d9131 64) 0x11cdf7359131104b))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7619131054be731 64) 0x9131054bc7319131) 128) (Nat.lor (Nat.shiftLeft 0xe69e31191310e69 64) 0xc31191310e6b7101)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9131006b51019131 64) 0xe4be7690d31104b) 128) (Nat.lor (Nat.shiftLeft 0xe7610d310e69f631 64) 0xd310063f64d4931))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x63c64d49310063 64) 0xf64549310063c645) 128) (Nat.lor (Nat.shiftLeft 0x49310066f6254931 64) 0x2e6c62549310069)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc64cc931014dc764 64) 0xc9310069c644c931) 128) (Nat.lor (Nat.shiftLeft 0xcf676cc53102c7 64) 0xf725972102c7d725)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x97210be771059721 64) 0x6751059721004b) 128) (Nat.lor (Nat.shiftLeft 0xf7458f21034bc745 64) 0x8f2110e3e6590f21)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x63d6590f210ee3 64) 0xe6510f210063d651) 128) (Nat.lor (Nat.shiftLeft 0xf210569e6310f21 64) 0x69d6310f210e79))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x43110f21004df735 64) 0x9121004dc7359121) 128) (Nat.lor (Nat.shiftLeft 0x34be74d8d21004b 64) 0xd74d8d21004bf745)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d21034bc7458d21 64) 0x4f77158d210069) 128) (Nat.lor (Nat.shiftLeft 0xf6310d210569c631 64) 0xd2102f642154921)))))))
  | 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf5219f371090f52 64) 0x19f351090f5201c7) 128) (Nat.lor (Nat.shiftLeft 0xe7610f520047d761 64) 0xf520071d4310f52)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xed3f7610f520ee3 64) 0xe7610f520ed3d761) 128) (Nat.lor (Nat.shiftLeft 0xf520063d7610f52 64) 0x43d7610f520071))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7310f520ef1f631 64) 0xf520ef1c6310f52) 128) (Nat.lor (Nat.shiftLeft 0x1971e3110f521971 64) 0xc3110f5218f1f301)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf5218f1d3010f52 64) 0x18f371010f5218f3) 128) (Nat.lor (Nat.shiftLeft 0x51010f52004bf745 64) 0x8e52034bc7458e52)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10f2f5290e520569 64) 0xe6310e520069d631) 128) (Nat.lor (Nat.shiftLeft 0xe520ef2f5210e52 64) 0x2c7e76951520063)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf649515202c7c765 64) 0x51520055f7355152) 128) (Nat.lor (Nat.shiftLeft 0x55c7355152034b 64) 0xe74d8d52004bd74d))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d5202c7e7694d52 64) 0x65f6394d5202c7) 128) (Nat.lor (Nat.shiftLeft 0xc7654d520053f745 64) 0x4d520053c7454d52)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x69f6310d520569 64) 0xc6310d520ef1f531) 128) (Nat.lor (Nat.shiftLeft 0xd520ef1c5310d52 64) 0x2c7d75d85520063))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf64991520056d729 64) 0x91520055f7359152) 128) (Nat.lor (Nat.shiftLeft 0x55c73591520056 64) 0xf725915200577715)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x91520bd747159152 64) 0x57b70591520b57) 128) (Nat.lor (Nat.shiftLeft 0x870591520053e74d 64) 0x8d520053d74d8d52))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x65f6398d520056 64) 0xd7298d520053f745) 128) (Nat.lor (Nat.shiftLeft 0x8d520053c7458d52 64) 0x56f7258d520057)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x77158d520bd74715 64) 0x8d520057b7058d52) 128) (Nat.lor (Nat.shiftLeft 0xb5787058d5202d6 64) 0xe7290d520056d729)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd521853e7390d52 64) 0x72e7290d520072) 128) (Nat.lor (Nat.shiftLeft 0xd7290d5210e3f629 64) 0xd5210f2f6290d52)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x17f2f2090d5217f2 64) 0xd2090d5217f37109) 128) (Nat.lor (Nat.shiftLeft 0xd5217f351090d52 64) 0x47e7610d520047))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd7610d520071d431 64) 0xd520063e7610d52) 128) (Nat.lor (Nat.shiftLeft 0x63d7610d521753 64) 0xe7310d520071e731)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd520071f6310d52 64) 0x71c6310d520ee3) 128) (Nat.lor (Nat.shiftLeft 0xf6210d520ef2f621 64) 0xd5216f1e3110d52)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x16f1c3110d521671 64) 0xf3010d521671d301) 128) (Nat.lor (Nat.shiftLeft 0xd521672f2010d52 64) 0x1672d2010d521673)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x71010d5216735101 64) 0xd520569c4398f42) 128) (Nat.lor (Nat.shiftLeft 0x2cbc7458f420369 64) 0xc4358f4202f2e425))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4b42006771059642 64) 0x675105964201e3) 128) (Nat.lor (Nat.shiftLeft 0xe659524201cbf765 64) 0x52420059c7355242)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x569f7498e420069 64) 0xe5498e420069d549) 128) (Nat.lor (Nat.shiftLeft 0x8e4202e5f5298e42 64) 0x2e5d5298e4202e9)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf4298e4202e9d429 64) 0x8e42006d71098e42) 128) (Nat.lor (Nat.shiftLeft 0x6d51098e4202e5 64) 0xf5258e4202e5d525)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8e42006d71058e42 64) 0x6d51058e4210e3) 128) (Nat.lor (Nat.shiftLeft 0xe6590e420063d659 64) 0xe420569e6390e42))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x53d7510e420ee3 64) 0xe6510e420063d651) 128) (Nat.lor (Nat.shiftLeft 0xe420069d6310e42 64) 0x4df7359542004d)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc7359542004f7715 64) 0x9542014f47159542) 128) (Nat.lor (Nat.shiftLeft 0x4fb705954200cf 64) 0x8705954201c7e751))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d420047d7518d42 64) 0x2cbe7690d420569) 128) (Nat.lor (Nat.shiftLeft 0xc6390d4202dae729 64) 0xd4202f2c4254942)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x363c43594420067 64) 0x7105944200675105) 128) (Nat.lor (Nat.shiftLeft 0x944201e3e6555042 64) 0x59c73550420569))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc4398c420369c435 64) 0x8c4210e3e6590c42) 128) (Nat.lor (Nat.shiftLeft 0x63d6590c4202cd 64) 0xd7610f320069d641)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf320569e7610f32 64) 0x569d7610f320571) 128) (Nat.lor (Nat.shiftLeft 0xe7510f320571d751 64) 0xf320ee9e6510f32)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x569c6510f320578 64) 0xe7210f320578d721) 128) (Nat.lor (Nat.shiftLeft 0xf320e69e6110f32 64) 0x569c6110f320569)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf6010f3215e9d601 64) 0xf3215f971010f32) 128) (Nat.lor (Nat.shiftLeft 0x15f951010f320071 64) 0xc43d4b320071c435))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4b3202f4e3254b32 64) 0x67710596320067) 128) (Nat.lor (Nat.shiftLeft 0x5105963202e3f529 64) 0x923202e3d5299232)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e9f329923202e9 64) 0xd3299232006b7109) 128) (Nat.lor (Nat.shiftLeft 0x9232006b51099232 64) 0x2e3f525923202e3)))))))
  | 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd22269800c50de00 64) 0x1eac8afebf09c000) 128) (Nat.lor (Nat.shiftLeft 0x5ca8b7e6fa88d8ad 64) 0xea087671a944daf6)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb8a00e617cdb2cec 64) 0x5b06408009381400) 128) (Nat.lor (Nat.shiftLeft 0x70002345a816e59 64) 0x8200c0b000010100))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbc0a0240a00c09 64) 0x602407010010) 128) (Nat.lor (Nat.shiftLeft 0x1003004100000203 64) 0x1000050140a000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd01000004000300 64) 0x200800024000040f) 128) (Nat.lor (Nat.shiftLeft 0x140200026004040 64) 0x8020240001c0000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80d0bc0100800078 64) 0x800000020000) 128) (Nat.lor (Nat.shiftLeft 0x30000b0401d00c00 64) 0x1c1c00007010000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1402020020200b00 64) 0xc000100a02003064) 128) (Nat.lor (Nat.shiftLeft 0x24190040001c0 64) 0xf0080001c0100006))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40002400004010 64) 0x8090000e0040300) 128) (Nat.lor (Nat.shiftLeft 0xe0200408c07010 64) 0x10040001c0307c0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x90140f0202a00400 64) 0xc01401008010) 128) (Nat.lor (Nat.shiftLeft 0x1010010040002 64) 0x400004000569c439))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8e54034bc7458e54 64) 0x369c4358e54034b) 128) (Nat.lor (Nat.shiftLeft 0xc7458a541269d74d 64) 0x8d541265f52d8d54)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6d710d8d54006d 64) 0x510d8d540ee5e751) 128) (Nat.lor (Nat.shiftLeft 0x8d540569f7418d54 64) 0xee9f5418d540ee9))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc5418d540ee5f521 64) 0x8d540065e5018d54) 128) (Nat.lor (Nat.shiftLeft 0xee5c5018d540069 64) 0xf4018d540069d401)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d54006d71018d54 64) 0x6d51018d54004b) 128) (Nat.lor (Nat.shiftLeft 0xf7458a53034bc745 64) 0x8a5310e3f52d9153)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6b710d9153006b 64) 0x510d91530363e751) 128) (Nat.lor (Nat.shiftLeft 0x91530ee9f5319153 64) 0xee9c53191530ee3)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf52191530069f301 64) 0x91530069d3019153) 128) (Nat.lor (Nat.shiftLeft 0x6b71019153006b 64) 0x510191530347c765))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x515301e5f6394d53 64) 0x1265f535974310e3) 128) (Nat.lor (Nat.shiftLeft 0xf545964301cbf765 64) 0x52430559c7355243)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x563c65596430ecb 64) 0xf7654e4310d3e759) 128) (Nat.lor (Nat.shiftLeft 0x8a430053d7598a43 64) 0x56af6298a4310cb)))))) 4096) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf7459543124df735 64) 0x95430359e7390d43) 128) (Nat.lor (Nat.shiftLeft 0x34bc74594430ecd 64) 0xc73594430ee3f745)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x94430363c7459443 64) 0xee5f73594430065) 128) (Nat.lor (Nat.shiftLeft 0xc73594430047f725 64) 0x94430363c4259443))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x363f41594430363 64) 0xf40594430063d405) 128) (Nat.lor (Nat.shiftLeft 0x94430065f3059443 64) 0x65d30594430067)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7105944300675105 64) 0x944301e3e6555043) 128) (Nat.lor (Nat.shiftLeft 0x59f73550430ef1 64) 0xf5355043004bf765)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc430359f7650c43 64) 0x69f7650c430ed9) 128) (Nat.lor (Nat.shiftLeft 0xe7550c430ed9c755 64) 0xc430371e6550c43)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x371d6550c430059 64) 0xf7250c430e59e715) 128) (Nat.lor (Nat.shiftLeft 0xc430e59c7150c43 64) 0x1bd9f7050c431bd9))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd7050c431b797105 64) 0xc431b7951050c43) 128) (Nat.lor (Nat.shiftLeft 0x36ac42588430553 64) 0xd76994430ef1f739)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x94430571c7399443 64) 0x563e63994430053) 128) (Nat.lor (Nat.shiftLeft 0xd72994430071e319 64) 0x94430571c3199443))))) 2048) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x571f30994430071 64) 0xd309944300737109) 128) (Nat.lor (Nat.shiftLeft 0x9443007351099443 64) 0x559c73594430571)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc53594430553f765 64) 0x94430ee3f7659443) 128) (Nat.lor (Nat.shiftLeft 0xef1f73594430571 64) 0xc73594430563e635))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x94430053f7259443 64) 0x563c62594430563) 128) (Nat.lor (Nat.shiftLeft 0xf61594430071e315 64) 0x94430571c3159443)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x563f60594430063 64) 0xd60594430571f305) 128) (Nat.lor (Nat.shiftLeft 0x94430071d3059443 64) 0x73710594430073)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x510594430ed9e759 64) 0x8c430559c7598c43) 128) (Nat.lor (Nat.shiftLeft 0x571e6598c430571 64) 0xd6598c430059d729)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8c430e59e7198c43 64) 0x559c7198c430559) 128) (Nat.lor (Nat.shiftLeft 0xf7098c431ad9d709 64) 0x8c431a7971098c43))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a7951098c4310cb 64) 0xf7654c430ed9f735) 128) (Nat.lor (Nat.shiftLeft 0x4c430ed3e7598843 64) 0x53d75988430063)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd6598843056ac625 64) 0x88430063d6558443) 128) (Nat.lor (Nat.shiftLeft 0x5794315844310d3 64) 0xf7690f5210d3d769)))))))
  | 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd497290892665e 64) 0x938029f2002d4160) 64) 0x460a9160136a2f9d) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6e4a1a662a034220 64) 0x65994ac060c80000) 64) 0x19ce8822590aa9f)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1923a85239106198 64) 0xc05380070000092c) 64) 0x2000000000000026) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e68f84e0 64) 0x9e4c200030af278) 64) 0x2040025e91834542))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd2a687c1226a9c10 64) 0x36e001ecd4000) 64) 0x4c80087b04a) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9b9a78890339627d 64) 0xbc448005fa80003) 64) 0xaa00118b58f8bc20)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x27534c0005a0035c 64) 0xab0e6720000014aa) 64) 0xf800b41860c81059) 128) (Nat.lor (Nat.shiftLeft 0xa1c43800de078143 64) 0x325722e002620000)))) 1408) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2851000bb9aa 64) 0x3000dda5a212486) 64) 0xd8207a3a84a0f6a3) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x952428e85b0067bb 64) 0x28f1d861146b980) 64) 0x961f8bd0d6deab2)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe104a00068a12260 64) 0x126d69a2503a4be) 64) 0xaa0000b2b8d20) 128) (Nat.lor (Nat.shiftLeft 0x68326cb86e3b31 64) 0x158006388e25aaa))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad0007d800420f04 64) 0x53a043386370b223) 64) 0x1a89900e94842369) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x42e41b49807eb81f 64) 0xe6401ccd0fe0031a) 64) 0x9e95e8aa4aca0c49)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5086caac01786222 64) 0xa432a4400000728) 64) 0xb9c40f18c0000) 128) (Nat.lor (Nat.shiftLeft 0x8200230002e4 64) 0x361580000090a10a))))) 2880) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x191e000004eb462d 64) 0x8fc0020e002fa000) 64) 0x19e000000000) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa7356c4800 64) 0x930ee53000132c60) 64) 0x24800abb8055)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44000003c8006b8 64) 0x985cb520e81e0030) 64) 0xae39c22c000da388) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x318a0bb0000 64) 0xa800000002ca2e) 64) 0x6a6f2e85b808003))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3a7c000000006937 64) 0x2000a281800aeb58) 64) 0x3e92e6e110b20640) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2dc74b3ec935473 64) 0xb305693c9d2c47f3) 64) 0x70b680000000522b)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc47236e0a2c1c980 64) 0x7e9226c39c832d8a) 64) 0x321482968b33005e) 128) (Nat.lor (Nat.shiftLeft 0x94baba606b74a90 64) 0x8581846800cb0a)))) 1408) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00272d79ba00000 64) 0x8200020038000007) 64) 0x30009033c1017000) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1dc2e9da00364048 64) 0x62a12e2b1) 64) 0xe000009f89a00174)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa7800000005d8a6c 64) 0x70e2e510400000a6) 64) 0x124ad80000000d83) 128) (Nat.lor (Nat.shiftLeft 0x427426ed3b44a580 64) 0x1340038c00000))) 704) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdf30c8a1564a9b23 64) 0x80006b0001b00077) 64) 0x8540f83600340860) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x480003234a6223 64) 0x8ce3181e8cc9b268) 64) 0x160942922b8000)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4b336c388a2d 64) 0x2784f8000023a66b) 64) 0x66000000c39e2780) 128) (Nat.lor (Nat.shiftLeft 0x9580034a3200000 64) 0xa29309d8003d0001))))))
  | _ => 0
def gbK4 : Nat → Nat
  | 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10 64) 0x2a1a14a8c00a5196) 64) 0x3800ca2167401e04) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc08036100070060 64) 0x14003c0253e2522) 64) 0x6004541242008000)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc385004e68997002 64) 0x408004000000502) 64) 0x1004041da1e85d00) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6355071ca0a0880c 64) 0x6aa003a44c110191) 64) 0x530ec2e43a60b288))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x600e51304416510c 64) 0x3b2390e984ca2180) 64) 0x3c44c11099443057) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd982c0b28861d91 64) 0xc874c16510c01c62) 64) 0xc0882ca21803c44c)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x110594430ec1fc3a 64) 0xcb310860ae0f3259) 64) 0x66210c15c2862b2a) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc22187707e0d7610 64) 0xf520ee0e41aec21e) 64) 0xa400c1e315d843d4)))) 1536) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80183862bb087a90 64) 0x307cc17610f5200) 64) 0x60e982ec21ea400c) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x37105d843d480186 64) 0xa20bb087a9002c36) 64) 0xa7310d520544e43)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xaa931c841d83f865 64) 0xd4439081583cc6ba) 64) 0x8872107707994735) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x50420048ec3887a9 64) 0x66400e9130440644) 64) 0xc83952902b208699))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2c360a7510d320 64) 0x70a30cea21a6400) 64) 0xe14615d4434c8010) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7b0e326a49900247 64) 0x61c43d49321970a3) 64) 0x887a92642de1461)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10d524c839529063 64) 0x20c2990032cd9170) 64) 0x1853200658322e03) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa6400d90435c061 64) 0x4c8151390eaa0c6a) 64) 0x82b0718d7510d41)))))
  | _ => 0
def gbK3 : Nat → Nat
  | 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x600000381200 64) 0x2905188800800010) 128) (Nat.lor (Nat.shiftLeft 0x71450974c1105944 64) 0x31c54425d3044265)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10c71510974c1105 64) 0x944300506640315d) 64) 0x843d483b01c984c1)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7610f52007044c11 64) 0x5d843d4801a0582) 128) (Nat.lor (Nat.shiftLeft 0x1867510d32005846 64) 0x40619d4434c80161)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1901857510d32006 64) 0x51858710f524c83) 64) 0x9490931917018532)))
  | _ => 0
def gbK2 : Nat → Nat
  | 0 => (((1189199345480941840 * 2^64 + 6738578321926261779) * 2^64 + 2319581003718590624) * 2^64 + 5080167452205992242)
  | _ => 0
def gbHint : Nat → Nat
  | 0 => 0x0
  | 1 => 0x1
  | 2 => 0x2
  | 3 => 0x6
  | 4 => 0xb09
  | 5 => 0x3
  | 6 => 0x5
  | 7 => 0x1549
  | 8 => 0xb49
  | 9 => 0x16c9
  | 10 => 0x4
  | 11 => 0xb89
  | 12 => 0x1849
  | 13 => 0xbc9
  | 14 => 0x3c9
  | 15 => 0x1709
  | 16 => 0xcc9
  | 17 => 0x15c9
  | 18 => 0x409
  | 19 => 0xd09
  | 20 => 0x1609
  | 21 => 0x1889
  | 22 => 0xd49
  | 23 => 0xd4a
  | 24 => 0x1649
  | 25 => 0x1a09
  | 26 => 0x1a0a
  | 27 => 0x589
  | 28 => 0x58a
  | 29 => 0x58e
  | 30 => 0x1789
  | 31 => 0xe89
  | 32 => 0x178a
  | 33 => 0x178e
  | 34 => 0x18c9
  | 35 => 0x18ca
  | 36 => 0x18ce
  | 37 => 0xec9
  | 38 => 0x17c9
  | 39 => 0x1049
  | 40 => 0x1949
  | 41 => 0x58cd1
  | 42 => 0xcc591
  | 43 => 0x59711
  | 44 => 0x58d51
  | 45 => 0x58d52
  | 46 => 0xd5791
  | 47 => 0x178d51
  | 48 => 0xd4591
  | 49 => 0x59a11
  | 50 => 0x59a12
  | 51 => 0x179a11
  | 52 => 0x178591
  | 53 => 0x59791
  | 54 => 0xe8591
  | 55 => 0x58e91
  | 56 => 0x94596
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 8 => 1
  | 7 => 66
  | 6 => 915
  | 5 => 470
  | 4 => 43
  | 3 => 11
  | 2 => 3
  | _ => 0
def gbR (k i : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (i*15) 6
  | 7 => packedAt gbK7 (i*26) 17
  | 6 => packedAt gbK6 (i*37) 28
  | 5 => packedAt gbK5 (i*48) 39
  | 4 => packedAt gbK4 (i*59) 50
  | 3 => packedAt gbK3 (i*70) 61
  | 2 => packedAt gbK2 (i*81) 72
  | _ => 0
def gbH (k i : Nat) : Nat :=
  match k with
  | 8 => gbHint (packedAt gbK8 (i*15+6) 9)
  | 7 => gbHint (packedAt gbK7 (i*26+17) 9)
  | 6 => gbHint (packedAt gbK6 (i*37+28) 9)
  | 5 => gbHint (packedAt gbK5 (i*48+39) 9)
  | 4 => gbHint (packedAt gbK4 (i*59+50) 9)
  | 3 => gbHint (packedAt gbK3 (i*70+61) 9)
  | 2 => gbHint (packedAt gbK2 (i*81+72) 9)
  | _ => 0
def gbI (k h : Nat) : Nat :=
  match k with
  | 8 => packedAt gbK8 (16+((h/1+packedAt gbK8 (15+(h % 1)*1) 1) % 2)*1) 1
  | 7 => packedAt gbK7 (1870+((h/22+packedAt gbK7 (1716+(h % 22)*7) 7) % 115)*8) 8
  | 6 => packedAt gbK6 (37210+((h/305+packedAt gbK6 (33855+(h % 305)*11) 11) % 1328)*11) 11
  | 5 => packedAt gbK5 (24120+((h/156+packedAt gbK5 (22560+(h % 156)*10) 10) % 621)*10) 10
  | 4 => packedAt gbK4 (2621+((h/14+packedAt gbK4 (2537+(h % 14)*6) 6) % 57)*7) 7
  | 3 => packedAt gbK3 (785+((h/3+packedAt gbK3 (770+(h % 3)*5) 5) % 19)*5) 5
  | 2 => packedAt gbK2 (245+((h/1+packedAt gbK2 (243+(h % 1)*2) 2) % 4)*3) 3
  | _ => 0
def gbPos : Nat → Bits
  | 0 => ((16776223 * 2^64 + 283761927072546784) * 2^64 + 2288179107892285043)
  | 1 => ((15732704 * 2^64 + 288195741015311359) * 2^64 + 16142829031031337884)
  | 2 => ((4095 * 2^64 + 18158514247313653759) * 2^64 + 18444740221342875647)
  | 3 => ((4095 * 2^64 + 18446743523970513920) * 2^64 + 17735114033169376)
  | 4 => ((4095 * 2^64 + 18446744073692774400) * 2^64 + 18012199553334272)
  | 5 => ((16773120 * 2^64 + 0) * 2^64 + 18014398442373120)
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => ((13691909 * 2^64 + 50254935743538976) * 2^64 + 5008014064562062897)
  | 1 => ((14757024 * 2^64 + 96451544371995466) * 2^64 + 13871746940194804372)
  | 2 => ((131402 * 2^64 + 7205759697235298453) * 2^64 + 1880430420948953418)
  | 3 => ((4474483 * 2^64 + 12279296380994744577) * 2^64 + 9452213314679899104)
  | 4 => ((8948636 * 2^64 + 15244434563716350470) * 2^64 + 880451528184003584)
  | 5 => ((983040 * 2^64 + 16144296382441209880) * 2^64 + 1170924589769818112)
  | _ => 0
def gbAtlas : Atlas := ⟨8,rawDecor 63 gbPos gbNeg, (((((((18368756723249897696 * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696), gbN, gbR, gbH, gbI⟩
end Archive
namespace Archive
open Archive.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_2_0 : Interval s0Atlas 2 0 10 := block_range (n:=10) (by decide +kernel)
theorem alls0_2 : Interval s0Atlas 2 0 10 := bs0_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_3_0 : Interval s0Atlas 3 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_3_32 : Interval s0Atlas 3 32 28 := block_range (n:=28) (by decide +kernel)
theorem alls0_3 : Interval s0Atlas 3 0 60 := (concat bs0_3_0 bs0_3_32)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_4_0 : Interval s0Atlas 4 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_4_32 : Interval s0Atlas 4 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_4_64 : Interval s0Atlas 4 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_4_96 : Interval s0Atlas 4 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_4_128 : Interval s0Atlas 4 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_4_160 : Interval s0Atlas 4 160 5 := block_range (n:=5) (by decide +kernel)
theorem alls0_4 : Interval s0Atlas 4 0 165 := (concat (concat bs0_4_0 (concat bs0_4_32 bs0_4_64)) (concat bs0_4_96 (concat bs0_4_128 bs0_4_160)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_5_0 : Interval s0Atlas 5 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_5_32 : Interval s0Atlas 5 32 18 := block_range (n:=18) (by decide +kernel)
theorem alls0_5 : Interval s0Atlas 5 0 50 := (concat bs0_5_0 bs0_5_32)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs0_6_0 : Interval s0Atlas 6 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls0_6 : Interval s0Atlas 6 0 1 := bs0_6_0
theorem alls0 : ∀ k ≤ 6, ∀ i < count s0Atlas k, checkRow s0Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls0_2 i (by omega) hi
  · exact alls0_3 i (by omega) hi
  · exact alls0_4 i (by omega) hi
  · exact alls0_5 i (by omega) hi
  · exact alls0_6 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_2_0 : Interval s1Atlas 2 0 4 := block_range (n:=4) (by decide +kernel)
theorem alls1_2 : Interval s1Atlas 2 0 4 := bs1_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_3_0 : Interval s1Atlas 3 0 8 := block_range (n:=8) (by decide +kernel)
theorem alls1_3 : Interval s1Atlas 3 0 8 := bs1_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_4_0 : Interval s1Atlas 4 0 9 := block_range (n:=9) (by decide +kernel)
theorem alls1_4 : Interval s1Atlas 4 0 9 := bs1_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs1_5_0 : Interval s1Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls1_5 : Interval s1Atlas 5 0 1 := bs1_5_0
theorem alls1 : ∀ k ≤ 5, ∀ i < count s1Atlas k, checkRow s1Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls1_2 i (by omega) hi
  · exact alls1_3 i (by omega) hi
  · exact alls1_4 i (by omega) hi
  · exact alls1_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs2_4_0 : Interval s2Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls2_4 : Interval s2Atlas 4 0 1 := bs2_4_0
theorem alls2 : ∀ k ≤ 4, ∀ i < count s2Atlas k, checkRow s2Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls2_4 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs3_3_0 : Interval s3Atlas 3 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls3_3 : Interval s3Atlas 3 0 1 := bs3_3_0
theorem alls3 : ∀ k ≤ 3, ∀ i < count s3Atlas k, checkRow s3Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls3_3 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs4_4_0 : Interval s4Atlas 4 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls4_4 : Interval s4Atlas 4 0 1 := bs4_4_0
theorem alls4 : ∀ k ≤ 4, ∀ i < count s4Atlas k, checkRow s4Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls4_4 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_2_0 : Interval s5Atlas 2 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls5_2 : Interval s5Atlas 2 0 1 := bs5_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_3_0 : Interval s5Atlas 3 0 11 := block_range (n:=11) (by decide +kernel)
theorem alls5_3 : Interval s5Atlas 3 0 11 := bs5_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_4_0 : Interval s5Atlas 4 0 10 := block_range (n:=10) (by decide +kernel)
theorem alls5_4 : Interval s5Atlas 4 0 10 := bs5_4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bs5_5_0 : Interval s5Atlas 5 0 1 := block_range (n:=1) (by decide +kernel)
theorem alls5_5 : Interval s5Atlas 5 0 1 := bs5_5_0
theorem alls5 : ∀ k ≤ 5, ∀ i < count s5Atlas k, checkRow s5Atlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact alls5_2 i (by omega) hi
  · exact alls5_3 i (by omega) hi
  · exact alls5_4 i (by omega) hi
  · exact alls5_5 i (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_2_0 : Interval gbAtlas 2 0 3 := block_range (n:=3) (by decide +kernel)
theorem allgb_2 : Interval gbAtlas 2 0 3 := bgb_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_0 : Interval gbAtlas 3 0 11 := block_range (n:=11) (by decide +kernel)
theorem allgb_3 : Interval gbAtlas 3 0 11 := bgb_3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_0 : Interval gbAtlas 4 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_32 : Interval gbAtlas 4 32 11 := block_range (n:=11) (by decide +kernel)
theorem allgb_4 : Interval gbAtlas 4 0 43 := (concat bgb_4_0 bgb_4_32)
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
theorem bgb_5_448 : Interval gbAtlas 5 448 22 := block_range (n:=22) (by decide +kernel)
theorem allgb_5 : Interval gbAtlas 5 0 470 := (concat (concat (concat bgb_5_0 (concat bgb_5_32 bgb_5_64)) (concat (concat bgb_5_96 bgb_5_128) (concat bgb_5_160 bgb_5_192))) (concat (concat (concat bgb_5_224 bgb_5_256) (concat bgb_5_288 bgb_5_320)) (concat (concat bgb_5_352 bgb_5_384) (concat bgb_5_416 bgb_5_448))))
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
theorem bgb_6_896 : Interval gbAtlas 6 896 19 := block_range (n:=19) (by decide +kernel)
theorem allgb_6 : Interval gbAtlas 6 0 915 := (concat (concat (concat (concat bgb_6_0 (concat bgb_6_32 bgb_6_64)) (concat (concat bgb_6_96 bgb_6_128) (concat bgb_6_160 bgb_6_192))) (concat (concat bgb_6_224 (concat bgb_6_256 bgb_6_288)) (concat (concat bgb_6_320 bgb_6_352) (concat bgb_6_384 bgb_6_416)))) (concat (concat (concat bgb_6_448 (concat bgb_6_480 bgb_6_512)) (concat (concat bgb_6_544 bgb_6_576) (concat bgb_6_608 bgb_6_640))) (concat (concat (concat bgb_6_672 bgb_6_704) (concat bgb_6_736 bgb_6_768)) (concat (concat bgb_6_800 bgb_6_832) (concat bgb_6_864 bgb_6_896)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_0 : Interval gbAtlas 7 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_32 : Interval gbAtlas 7 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_64 : Interval gbAtlas 7 64 2 := block_range (n:=2) (by decide +kernel)
theorem allgb_7 : Interval gbAtlas 7 0 66 := (concat bgb_7_0 (concat bgb_7_32 bgb_7_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_8_0 : Interval gbAtlas 8 0 1 := block_range (n:=1) (by decide +kernel)
theorem allgb_8 : Interval gbAtlas 8 0 1 := bgb_8_0
theorem allgb : ∀ k ≤ 8, ∀ i < count gbAtlas k, checkRow gbAtlas k i = true := by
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

theorem bounds0 (cert : Complete s0Atlas) : Lower true (roots s0Atlas) (target s0Atlas) 7 := by
  have ready : Ready s0Atlas (asRow s0Pos) (asRow s0Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 2, 6),(inputs.getD 3 zero, 18, 26),(inputs.getD 4 zero, 10, 26),(inputs.getD 5 zero, 10, 42)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds1 (cert : Complete s1Atlas) : Lower true (roots s1Atlas) (target s1Atlas) 6 := by
  have ready : Ready s1Atlas (asRow s1Pos) (asRow s1Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 17, 25),(inputs.getD 4 zero, 9, 25),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds2 (cert : Complete s2Atlas) : Lower true (roots s2Atlas) (target s2Atlas) 5 := by
  have ready : Ready s2Atlas (asRow s2Pos) (asRow s2Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 24, 25),(inputs.getD 1 zero, 24, 26),(inputs.getD 3 zero, 17, 25),(inputs.getD 4 zero, 9, 25),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds3 (cert : Complete s3Atlas) : Lower true (roots s3Atlas) (target s3Atlas) 4 := by
  have ready : Ready s3Atlas (asRow s3Pos) (asRow s3Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 1, 5),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds4 (cert : Complete s4Atlas) : Lower true (roots s4Atlas) (target s4Atlas) 5 := by
  have ready : Ready s4Atlas (asRow s4Pos) (asRow s4Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 34, 42),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem bounds5 (cert : Complete s5Atlas) : Lower true (roots s5Atlas) (target s5Atlas) 6 := by
  have ready : Ready s5Atlas (asRow s5Pos) (asRow s5Neg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 17, 25),(inputs.getD 4 zero, 9, 25)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem boundgb (cert : Complete gbAtlas) (ss : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) (SBf v.val)) : Lower true (roots gbAtlas) (target gbAtlas) 9 := by
  have ready : Ready gbAtlas (asRow gbPos) (asRow gbNeg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ _; exact ss ⟨min ((tip gbAtlas k i % 8)-1) 5,by omega⟩
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 4, 5),(inputs.getD 1 zero, 4, 6),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 17, 25),(inputs.getD 4 zero, 9, 25),(inputs.getD 5 zero, 1, 33)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
def fullRoots : List Sig := [inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 3 zero,inputs.getD 4 zero,inputs.getD 5 zero]
def fullWord : Sig := (((((((18368756723249897696 * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696) * 2^64 + 18368756723249897696)
theorem fullBound (certs0 : Complete s0Atlas) (certs1 : Complete s1Atlas) (certs2 : Complete s2Atlas) (certs3 : Complete s3Atlas) (certs4 : Complete s4Atlas) (certs5 : Complete s5Atlas) (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 9 := by
  have s0 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 0 zero)) (SBf 0) :=
    slice_correct (ms:=fixRows 1 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds0 certs0)
  have s1 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 1 zero)) (SBf 1) :=
    slice_correct (ms:=fixRows 2 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds1 certs1)
  have s2 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 2 zero)) (SBf 2) :=
    slice_correct (ms:=fixRows 4 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds2 certs2)
  have s3 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 3 zero)) (SBf 3) :=
    slice_correct (ms:=fixRows 24 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds3 certs3)
  have s4 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 4 zero)) (SBf 4) :=
    slice_correct (ms:=fixRows 16 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds4 certs4)
  have s5 : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD 5 zero)) (SBf 5) :=
    slice_correct (ms:=fixRows 32 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds5 certs5)
  have allCuts : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) (SBf v.val) := by
    intro v
    fin_cases v
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
  have low := boundgb certgb allCuts
  have lift := lift_ok (u:=true) (ms:=fixRows 0 0) (raw:=fullRoots) (T:=fullWord) (xs:=[]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 0 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (4276809450 * 2 ^ 32 + 4276150496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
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
  unfold Archive.Model.Repr at out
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


end Archive

namespace Restrict

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool



def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Restrict

def posted (x : Fin 7 → Bool) : Bool := ((18446744073659019504 * 2^64 + 18432387754622451712) : Nat).testBit (tableIndex x)
def witness : Circuit := ⟨[⟨.and, [1,4]⟩, ⟨.or, [3,6]⟩, ⟨.or, [0,8]⟩, ⟨.or, [2,5]⟩, ⟨.and, [4,9]⟩, ⟨.or, [5,6]⟩, ⟨.and, [8,10]⟩, ⟨.or, [7,13]⟩, ⟨.or, [11,12]⟩, ⟨.and, [14,15]⟩], 16⟩

theorem upper : HasCircuitSize 7 posted 10 := by
  refine ⟨witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

def move : Fin 7 → Fin 7 := ![6,0,1,2,3,4,5]
def rotated (x : Fin 7 → Bool) := posted (x ∘ move)
def cofactor (y : Fin 6 → Bool) := rotated (Fin.snoc y false)
def reorder : Fin 6 → Fin 6 := ![4,5,1,3,2,0]

theorem compare_rows : ∀ x, cofactor (x ∘ reorder) = Archive.posted x := by decide +kernel

theorem cofactor_lower (s : Nat) (h : HasCircuitSize 6 cofactor s) : 9 ≤ s := by
  have harchive : HasCircuitSize 6 Archive.posted s := by
    simpa only [compare_rows] using Restrict.relabel_size reorder cofactor s h
  obtain ⟨⟨gs,o⟩,legal,sz,eval⟩ := harchive
  have binary := Archive.binaryLower (Archive.fullBound Archive.alls0 Archive.alls1 Archive.alls2
    Archive.alls3 Archive.alls4 Archive.alls5 Archive.allgb) gs o legal eval
  change gs.length ≤ s at sz
  exact le_trans binary (le_trans List.countP_le_length sz)

theorem restrict_witness (s : Nat) (h : HasCircuitSize 7 posted s) :
    ∃ u, u + 1 ≤ s ∧ HasCircuitSize 6 cofactor u := by
  have hr : HasCircuitSize 7 rotated s := Restrict.relabel_size move posted s h
  apply Restrict.gate_elim_one 6 rotated false s _ _ hr
  · decide +kernel
  · decide +kernel

theorem cofactor_exact :
    HasCircuitSize 6 cofactor 9 ∧ ∀ s, HasCircuitSize 6 cofactor s → 9 ≤ s := by
  refine ⟨?_,cofactor_lower⟩
  obtain ⟨u,le,h⟩ := restrict_witness 10 upper
  have hu := cofactor_lower u h
  have eq : u = 9 := by omega
  simpa [eq] using h

theorem lower (s : Nat) (h : HasCircuitSize 7 posted s) : 10 ≤ s := by
  obtain ⟨u,le,small⟩ := restrict_witness s h
  have bound := cofactor_lower u small
  omega
end PEqualNP.Outside.V_meta_108751__k10

theorem PEqualNP.Outside.V_meta_108751__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446744073659019504 * 2^64 + 18432387754622451712) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446744073659019504 * 2^64 + 18432387754622451712) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108751__k10.upper, PEqualNP.Outside.V_meta_108751__k10.lower⟩
