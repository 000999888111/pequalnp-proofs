import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_56101_aux
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace ForestCore
def pn (a b : Nat) : Nat := a * 1000000000000000000 + b

open PEqualNP.CircuitLowerBounds
private def word80 (xs : List Nat) : Nat :=
  xs.foldl (fun a b => (a <<< 80) ||| b) 0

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

def inputs : List Sig := [(BitVec.ofNat 512 (word80 [0xaaaaaaaa,(pn 805950 546409752783137450),(pn 805950 546409752783137450),(pn 805950 546409752783137450),(pn 805950 546409752783137450),(pn 805950 546409752783137450),(pn 805950 546409752783137450)])),(BitVec.ofNat 512 (word80 [0xcccccccc,(pn 967140 655691703339764940),(pn 967140 655691703339764940),(pn 967140 655691703339764940),(pn 967140 655691703339764940),(pn 967140 655691703339764940),(pn 967140 655691703339764940)])),(BitVec.ofNat 512 (word80 [0xf0f0f0f0,(pn 1137812 536107886282076400),(pn 1137812 536107886282076400),(pn 1137812 536107886282076400),(pn 1137812 536107886282076400),(pn 1137812 536107886282076400),(pn 1137812 536107886282076400)])),(BitVec.ofNat 512 (word80 [0xff00ff00,(pn 1204221 828098618944454400),(pn 1204221 828098618944454400),(pn 1204221 828098618944454400),(pn 1204221 828098618944454400),(pn 1204221 828098618944454400),(pn 1204221 828098618944454400)])),(BitVec.ofNat 512 (word80 [0xffff0000,(pn 1208907 373152026146963455),0xffff0000ffff0000,(pn 1208907 373152026146963455),0xffff0000ffff0000,(pn 1208907 373152026146963455),0xffff0000ffff0000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffff0000,0xffffffff00000000,(pn 1208925 819333154198061055),(pn 1208907 372870559760121855),0xffffffff0000,0xffffffff00000000])),(BitVec.ofNat 512 (word80 [0xffffffff,(pn 1208925 819333154197995520),0xffffffffffffffff,0xffff,(pn 1208925 819614624879738880),0xffffffffffff,(pn 1208907 372870555465154560)])),(BitVec.ofNat 512 (word80 [0xffffffff,(pn 1208925 819614629174706175),(pn 1208907 372870555465154560),0xffff,(pn 1208925 819614629174706175),(pn 1208925 819333154197995520),0])),(BitVec.ofNat 512 (word80 [0xffffffff,(pn 1208925 819614629174706175),(pn 1208925 819614629174706175),(pn 1208925 819614629174640640),0,0,0]))]
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,(pn 1208925 819614629174706175),(pn 1208612 224965371817361404),(pn 1208907 300531119935520767),(pn 1208925 819614629174706175),(pn 1208925 814829554570559487),(pn 1208870 479099829257153024)]))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 3) || (x 0 && x 4) || (x 3 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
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
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
  | 0 => (word80 [0x1000000000000,0x10000000000000001,0x10000,0x100000000,0x1000000000000,0x10000000000000001])
  | 1 => (word80 [0x10000000000000000,0x10000,0,0x1000000000000,1])
  | 2 => (word80 [1,0x10000,0,0,0x10000000000000001])
  | 3 => (word80 [0x10000,0,0,1])
  | 4 => (word80 [0x100000000,0x1000000000000,0x10000000000000001])
  | 5 => (word80 [0x1000000000000,1])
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

def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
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
  let xs := supportPairs (z/512+80) s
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
  let x := fun j => if m.testBit j then v j else 0
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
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
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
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
private def limbs80 (pages : Array (Array Nat)) (i : Nat) : Nat :=
  ((pages[i/32]?).getD #[])[i%32]?.getD 0

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/80
  let shift := pos % 80
  let lo := word i >>> shift
  if shift+len ≤ 80 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (80-shift))) &&& ((1 <<< len)-1)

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
  let n := v % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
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

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[0,6]⟩,⟨.or,[7,8]⟩,⟨.or,[0,1]⟩,⟨.or,[5,6]⟩,⟨.or,[1,2]⟩,⟨.or,[7,12]⟩,⟨.or,[5,7]⟩,⟨.or,[3,9]⟩,⟨.and,[13,11]⟩,⟨.and,[14,10]⟩,⟨.and,[15,4]⟩,⟨.and,[9,3]⟩,⟨.or,[16,17]⟩,⟨.or,[20,18]⟩,⟨.or,[21,19]⟩], 22⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 15 := rfl

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim

def sevenInputs : List Sig := vars 255
def sampleSeven (r : Row) (i : Fin 8) : Bool := bit r (sevenInputs.getD i.val zero)
theorem sevenList : List.ofFn (fun i : Fin 8 => sevenInputs.getD i.val zero) = sevenInputs := rfl
theorem sevenSampled (r : Row) : List.ofFn (sampleSeven r) = sevenInputs.map (bit r) := by
  rw [←sevenList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sevenTable : ∀ r : Row, bit r graph = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([3, 5, 5, 0, 0, 0, 1, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 5, 5, 0, 0, 0, 1, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 8, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 8, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : sevenInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sevenInputs) : ∃ i : Fin 8, sevenInputs.getD i.val zero = a := by
    rw [←sevenList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sevenInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sevenInputs (sevenInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allSevenRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allSevenRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩

theorem replaceShort
    (lower : Impossible true graph 13 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 15 ≤ gates.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,witnessSize.symm ▸ big,witnessCorrect⟩
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates,o,noNotReuse fit mono,Nat.le_refl _,correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot,hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨k,hk,run⟩ := physicalSigned (Circuit.mk gates o) legal correct
  change k ≤ gates.countP (fun q => !isNot q) at hk
  exact (lower k (by omega) run).elim
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low9 : Lower true (varsX 9) (graphGoal 9) 1 := by
  have q := @lower_count true (vars 9) (graphGoal 9) (proper_of _ (by decide +kernel)) (graphPairs 9 3) (by decide +kernel)
  exact q
def K9 := extendKnown [] 1 [(33,[83,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V9 : Known true K9 := extend_ok (m:=9) baseKnown low9 (by decide +kernel)
def g25Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff63ff63ff63ff63f,(pn 1162882 43834387862124095)])),(BitVec.ofNat 152 (word80 [0x492049204920492049,(pn 152464 666195390404042825)]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc7fbc7fbc7fbc7fbc7,(pn 1189003 32017409375992775)])),(BitVec.ofNat 152 (word80 [0x924092409240924092,(pn 304929 332390780808085650)]))),((BitVec.ofNat 152 (word80 [0xf8fdf8fdf8fdf8fdf8,(pn 1199351 813352631882546680)])),(BitVec.ofNat 152 (word80 [0x248124812481248124,(pn 609858 664781561616171300)]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g25C : List ColumnInfo := []
def g25A : List (List Nat) := [[],[67],[48],[48,64],[64,48],[64]]
def g25D3 (j : Nat) := if j=0 then 0x7 else 0
def g25L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g25D3)
  | _ => emptyPacking
def g25I (_ _ : Nat) : Option (Nat × Nat) := none
def g25 : Forest := ⟨25,3,fun i => g25Y[i]?.getD (0,0),g25C,g25A,g25L,g25I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g25P3_0 : block g25 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g25B3 : block g25 3 0 1=true := g25P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g25T : checkedTables g25 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g25 0 0 0 = true)
  · exact (rfl : block g25 1 0 0 = true)
  · exact (rfl : block g25 2 0 0 = true)
  · exact g25B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g25G : graphValid g25 (boundsBefore K9) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low25 : Lower true (varsX 25) (graphGoal 25) 4 := lower_forest (g:=g25) (i:=0) (hints:=3) (before_sound K9 V9) g25G g25T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K25 := extendKnown K9 4 [(25,[]),(88,[48,16,33,66,98,82]),(137,[116,84,101]),(145,[67,115,83,101]),(152,[48,16,33,66,114,82,101]),(161,[83,116,100]),(162,[16,83,116,100]),(194,[16,99,116,83,84]),(200,[48,16,33,98,116,82,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V25 : Known true K25 := extend_ok (m:=25) V9 low25 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe6de3fff03fff1ffe6,(pn 1049545 879886024386469439)])),(BitVec.ofNat 152 (word80 [0x648490a2850240206,(pn 341357 731007050283370569)]))),((BitVec.ofNat 152 (word80 [0x19e9c0fffc07fe3f19,(pn 1103871 610997741933160896)])),(BitVec.ofNat 152 (word80 [0x50e8db2c3161408450,(pn 1099632 45411241334728923)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xece607fffff8003fec,(pn 1086291 865003813055030791)])),(BitVec.ofNat 152 (word80 [0x8a7b6b04185892808,(pn 792005 210639894179260342)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1b3df8ffffffffc01b,(pn 292657 594729400964431352)])),(BitVec.ofNat 152 (word80 [0x891524c08206003089,(pn 99847 650583316231951652)]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g43C : List ColumnInfo := []
def g43A : List (List Nat) := [[],[80,49]]
def g43D3 (j : Nat) := if j=0 then 0xf else 0
def g43L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g43D3)
  | _ => emptyPacking
def g43I (_ _ : Nat) : Option (Nat × Nat) := none
def g43 : Forest := ⟨43,3,fun i => g43Y[i]?.getD (0,0),g43C,g43A,g43L,g43I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43P3_0 : block g43 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g43B3 : block g43 3 0 1=true := g43P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43T : checkedTables g43 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g43 0 0 0 = true)
  · exact (rfl : block g43 1 0 0 = true)
  · exact (rfl : block g43 2 0 0 = true)
  · exact g43B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43G : graphValid g43 (boundsBefore K25) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 4 := lower_forest (g:=g43) (i:=0) (hints:=83) (before_sound K25 V25) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K25 4 [(43,[]),(51,[67]),(75,[96,16,49,83]),(83,[96,16,49,67,84]),(99,[16,99,67]),(105,[48,81,33,96,66,64]),(106,[16,48,32,82,66,100]),(113,[64,81,33,99,32]),(114,[16,64,32,83,99])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V25 low43 (by decide +kernel)
def g57Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfd5b8fff83fffff3fa,(pn 864783 292369709152169535)])),(BitVec.ofNat 152 (word80 [0x92410820802000,(pn 5395 821331817076621897)]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3bac71fffc0fc7fc77,(pn 419774 105924237960065479)])),(BitVec.ofNat 152 (word80 [0x818d24921241124103,(pn 124130 745221569411691666)]))),((BitVec.ofNat 152 (word80 [0xc6b47e3ffff007ff8d,(pn 495783 917061939096375800)])),(BitVec.ofNat 152 (word80 [0x16324924208a24802c,(pn 474935 79386674103896356)]))),((BitVec.ofNat 152 (word80 [0x64f803ffffff8000c,(pn 750865 494148241725931008)])),(BitVec.ofNat 152 (word80 [0x264f6db8430c070a4c,(pn 750181 849440174216920502)]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g57C : List ColumnInfo := [(32,0,25,0,4)]
def g57A : List (List Nat) := [[],[67]]
def g57D4 (j : Nat) := if j=0 then 0x1f else 0
def g57L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g57D4)
  | _ => emptyPacking
def g57I (_ _ : Nat) : Option (Nat × Nat) := none
def g57 : Forest := ⟨57,4,fun i => g57Y[i]?.getD (0,0),g57C,g57A,g57L,g57I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57P4_0 : block g57 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g57B4 : block g57 4 0 1=true := g57P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57T : checkedTables g57 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g57 0 0 0 = true)
  · exact (rfl : block g57 1 0 0 = true)
  · exact (rfl : block g57 2 0 0 = true)
  · exact (rfl : block g57 3 0 0 = true)
  · exact g57B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57G : graphValid g57 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low57 : Lower true (varsX 57) (graphGoal 57) 5 := lower_forest (g:=g57) (i:=0) (hints:=3) (before_sound K43 V43) g57G g57T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K57 := extendKnown K43 5 [(57,[]),(90,[96,16,81]),(139,[112,33,65,48,49,81,101]),(154,[112,16,81,101]),(170,[112,16,49,84,67,100]),(178,[112,16,49,84,99]),(184,[112,16,33,98]),(195,[112,33,49,100,80]),(225,[112,48,84,100,67]),(232,[112,16,33,100,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V57 : Known true K57 := extend_ok (m:=57) V43 low57 (by decide +kernel)
def g89Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf1fe003ffc0f9f3f1f,(pn 1057883 861399522988916799)])),(BitVec.ofNat 152 (word80 [0x241e49248a2142a241,(pn 1079398 16496928888342820)]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfe750fc7fff01fffe7,(pn 382447 121228907299540935)])),(BitVec.ofNat 152 (word80 [0x400012491042040400,(pn 5396 898782018919207497)]))),((BitVec.ofNat 152 (word80 [0xff8af1f8ffffe03ff8,(pn 826996 359859832519062008)])),(BitVec.ofNat 152 (word80 [0x800024922084080800,(pn 10793 797564037838414994)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x19fe00ffffffc001,(pn 754989 494370271957220864)])),(BitVec.ofNat 152 (word80 [0x959c924c308103095,(pn 739387 885992222054271268)]))),(0x0,0x0),(0x0,0x0)]
def g89C : List ColumnInfo := [(1,0,88,0,4)]
def g89A : List (List Nat) := [[],[67],[96],[96,67]]
def g89D4 (j : Nat) := if j=0 then 0x1f else 0
def g89L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g89D4)
  | _ => emptyPacking
def g89I (_ _ : Nat) : Option (Nat × Nat) := none
def g89 : Forest := ⟨89,4,fun i => g89Y[i]?.getD (0,0),g89C,g89A,g89L,g89I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g89P4_0 : block g89 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g89B4 : block g89 4 0 1=true := g89P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g89T : checkedTables g89 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g89 0 0 0 = true)
  · exact (rfl : block g89 1 0 0 = true)
  · exact (rfl : block g89 2 0 0 = true)
  · exact (rfl : block g89 3 0 0 = true)
  · exact g89B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g89G : graphValid g89 (boundsBefore K57) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low89 : Lower true (varsX 89) (graphGoal 89) 5 := lower_forest (g:=g89) (i:=0) (hints:=50331651) (before_sound K57 V57) g89G g89T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K89 := extendKnown K57 5 [(89,[]),(163,[33,49,81,116,65,97]),(169,[48,116,84,101]),(201,[116,84]),(202,[16,99,116,84]),(209,[67,115,83]),(226,[80,16,49,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V89 : Known true K89 := extend_ok (m:=89) V57 low89 (by decide +kernel)
def g153Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xdf7ec03c3ffe0fbefd,(pn 606685 741376922623996159)])),(BitVec.ofNat 152 (word80 [0x820404444444210408,(pn 40297 527242970048303377)]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fbf43c3c3fff03f7e,(pn 640019 585435503090929423)])),(BitVec.ofNat 152 (word80 [0x40808888888420810,(pn 80595 54485940096606754)]))),((BitVec.ofNat 152 (word80 [0xe03fbc03fc3fffc07f,(pn 566831 11464446338928624)])),(BitVec.ofNat 152 (word80 [0x81011111110841020,(pn 161190 108971880193213508)]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc03ffc003fffff80,(pn 604315 371883517651709952)])),(BitVec.ofNat 152 (word80 [0x102022222221082040,(pn 322380 217943760386427016)]))),(0x0,0x0)]
def g153C : List ColumnInfo := [(1,0,152,0,4),(8,0,145,0,4),(16,0,137,0,4),(128,0,25,0,4)]
def g153A : List (List Nat) := [[],[116],[67],[67,115],[115,67],[115],[48],[48,116],[48,64],[48,64,112],[48,112,64],[48,112],[64,48],[64,48,115],[64],[64,112],[64,115],[64,115,48],[112,48,67],[112,48],[112,64],[112],[112,67,48],[112,67]]
def g153D3 := limbs80 #[#[(pn 10600 438013903376777488),0x8028]]
def g153D4 := limbs80 #[#[(pn 225798 599142817378107664),0x609085870]]
def g153H4 (j : Nat) := if j=0 then 0x13 else 0
def g153D5 (j : Nat) := if j=0 then 0xd1027d10 else 0
def g153H5 := limbs80 #[#[0x2b9010071801448,0x2c00052fe1c40]]
def g153D6 (j : Nat) := if j=0 then 0x3904f else 0
def g153H6 := limbs80 #[#[(pn 153513 804199690269360208),0x12000000058801]]
def g153L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g153D3)
  | 4 => (3,2,2,0,0,5,0,g153D4)
  | 5 => (1,1,2,0,0,0,0,g153D5)
  | 6 => (1,0,2,0,0,0,0,g153D6)
  | _ => emptyPacking
def g153I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 5 1 0 g153H4
  | 5 => lookupWord 2 23 2 9 2 3 g153H5
  | 6 => lookupWord 1 23 0 9 0 5 g153H6
  | _ => fun _ => none
def g153 : Forest := ⟨153,6,fun i => g153Y[i]?.getD (0,0),g153C,g153A,g153L,g153I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153P3_0 : block g153 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g153B3 : block g153 3 0 2=true := g153P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153P4_0 : block g153 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g153B4 : block g153 4 0 3=true := g153P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153P5_0 : block g153 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g153B5 : block g153 5 0 1=true := g153P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153P6_0 : block g153 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g153B6 : block g153 6 0 1=true := g153P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153T : checkedTables g153 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g153 0 0 0 = true)
  · exact (rfl : block g153 1 0 0 = true)
  · exact (rfl : block g153 2 0 0 = true)
  · exact g153B3
  · exact g153B4
  · exact g153B5
  · exact g153B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g153G : graphValid g153 (boundsBefore K89) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low153 : Lower true (varsX 153) (graphGoal 153) 7 := lower_forest (g:=g153) (i:=0) (hints:=3) (before_sound K89 V89) g153G g153T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K153 := extendKnown K89 7 [(153,[]),(216,[48,16,33,66,98,82])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V153 : Known true K153 := extend_ok (m:=153) V89 low153 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf007ffff87fff007ff,(pn 75557 863621309926179839)])),(BitVec.ofNat 152 (word80 [0xa05014011000a0500a,(pn 151410 911984043028415521)]))),((BitVec.ofNat 152 (word80 [0xfff801fff87ffff800,(pn 75419 495187535025405952)])),(BitVec.ofNat 152 (word80 [0xc261582a010ac060ac,(pn 305202 31506442895465703)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffe00007fffffff,(pn 1133377 178363348824128543)])),(BitVec.ofNat 152 (word80 [0x80608c2223048230,(pn 22470 584454110121371978)]))),((BitVec.ofNat 152 (word80 [0x7fffffff,(pn 1208916 596327460471078880)])),(BitVec.ofNat 152 (word80 [0xb058130444c0904c0,(pn 42506 779241033419608724)]))),((BitVec.ofNat 152 (word80 [0xffffffffff80000000,0x33aa61bff8000])),(BitVec.ofNat 152 (word80 [0xc0601c000700e0700,(pn 670657 907312153926066968)]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(0,2,25,32,5),(2,0,57,0,5),(8,0,51,0,4),(16,0,43,0,4),(32,2,25,0,4)]
def g59A : List (List Nat) := [[],[67]]
def g59D4 (j : Nat) := if j=0 then 0x57d4d20 else 0
def g59D5 := limbs80 #[#[(pn 20676 584614007194844448),0x4088]]
def g59H5 (j : Nat) := if j=0 then 0xe else 0
def g59D6 (j : Nat) := if j=0 then 0x16a09f else 0
def g59H6 := limbs80 #[#[(pn 151208 22533742118961664),0xc]]
def g59L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g59D4)
  | 5 => (3,1,3,0,0,5,0,g59D5)
  | 6 => (1,0,3,0,0,0,0,g59D6)
  | _ => emptyPacking
def g59I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g59H5
  | 6 => lookupWord 1 13 0 7 2 1 g59H6
  | _ => fun _ => none
def g59 : Forest := ⟨59,6,fun i => g59Y[i]?.getD (0,0),g59C,g59A,g59L,g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P4_0 : block g59 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B4 : block g59 4 0 1=true := g59P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_0 : block g59 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B5 : block g59 5 0 3=true := g59P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6_0 : block g59 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B6 : block g59 6 0 1=true := g59P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact (rfl : block g59 1 0 0 = true)
  · exact (rfl : block g59 2 0 0 = true)
  · exact (rfl : block g59 3 0 0 = true)
  · exact g59B4
  · exact g59B5
  · exact g59B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K153) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 7 := lower_forest (g:=g59) (i:=0) (hints:=83) (before_sound K153 V153) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K153 7 [(59,[]),(122,[96,81,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V153 low59 (by decide +kernel)
def g91Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc01ff0ff0ffc03f,(pn 1138090 322130612588118271)])),(BitVec.ofNat 152 (word80 [0x282a140a202282a2a0,(pn 767422 32427391299197337)]))),((BitVec.ofNat 152 (word80 [0xffffe000fffffffc0,0xff0ff0c6353900f000])),(BitVec.ofNat 152 (word80 [0x42b098ac45402b030a,(pn 925955 234202635514378103)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffff000ffffff,(pn 1204204 605835239350013711)])),(BitVec.ofNat 152 (word80 [0x80c0203001840c0403,0x184080383100222222]))),((BitVec.ofNat 152 (word80 [0xf00000000000ffffff,(pn 1208924 666714341587816432)])),(BitVec.ofNat 152 (word80 [0x300c0c0860830080c,0x200304034828444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffff000000,0xcea8c5fff000])),(BitVec.ofNat 152 (word80 [0xc0301000800c03030,(pn 41330 797115394363000968)]))),(0x0,0x0),(0x0,0x0)]
def g91C : List ColumnInfo := [(0,2,25,64,5),(1,0,90,0,5),(2,0,89,0,5),(8,0,83,0,4),(16,0,75,0,4),(64,2,25,0,4)]
def g91A : List (List Nat) := [[],[67]]
def g91D4 (j : Nat) := if j=0 then 0x5ed4132 else 0
def g91D5 (j : Nat) := if j=0 then 0xc8404fd32 else 0
def g91H5 (j : Nat) := if j=0 then 0x90 else 0
def g91D6 (j : Nat) := if j=0 then 0x23468bf else 0
def g91H6 (j : Nat) := if j=0 then 0xa else 0
def g91L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g91D4)
  | 5 => (1,1,3,0,0,0,0,g91D5)
  | 6 => (1,0,3,0,0,0,0,g91D6)
  | _ => emptyPacking
def g91I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g91H5
  | 6 => lookupWord 1 2 0 4 0 0 g91H6
  | _ => fun _ => none
def g91 : Forest := ⟨91,6,fun i => g91Y[i]?.getD (0,0),g91C,g91A,g91L,g91I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P4_0 : block g91 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B4 : block g91 4 0 1=true := g91P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P5_0 : block g91 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B5 : block g91 5 0 1=true := g91P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P6_0 : block g91 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B6 : block g91 6 0 1=true := g91P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91T : checkedTables g91 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g91 0 0 0 = true)
  · exact (rfl : block g91 1 0 0 = true)
  · exact (rfl : block g91 2 0 0 = true)
  · exact (rfl : block g91 3 0 0 = true)
  · exact g91B4
  · exact g91B5
  · exact g91B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91G : graphValid g91 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low91 : Lower true (varsX 91) (graphGoal 91) 7 := lower_forest (g:=g91) (i:=0) (hints:=16777315) (before_sound K59 V59) g91G g91T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K91 := extendKnown K59 7 [(91,[]),(121,[96,81,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V91 : Known true K91 := extend_ok (m:=91) V59 low91 (by decide +kernel)
def g107Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf003ff0ff87ff007ff,(pn 1206712 209433514605544447)])),(BitVec.ofNat 152 (word80 [0xa4280a201120a45214,(pn 609482 766155251386197289)]))),((BitVec.ofNat 152 (word80 [0xfffc000ffffffff801,(pn 1208787 451955721440066560)])),(BitVec.ofNat 152 (word80 [0xc0302c40a002c06058,(pn 47242 186518030200179811)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffff0007ffffffe,0x7ffcafd11df0001f])),(BitVec.ofNat 152 (word80 [0x140b002c20b008060,(pn 208412 35304608648861894)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7fffffff,(pn 1208916 596327460471078880)])),(BitVec.ofNat 152 (word80 [0x982c08b044c090481,(pn 226679 72072932537291412)]))),((BitVec.ofNat 152 (word80 [0xffffffffff80000000,0x33aa61bff8000])),(BitVec.ofNat 152 (word80 [0xe03000c00700e0701,(pn 907956 823074292147970840)]))),(0x0,0x0),(0x0,0x0)]
def g107C : List ColumnInfo := [(1,0,106,0,4),(2,0,105,0,4),(8,0,99,0,4),(32,0,75,0,4),(64,0,43,0,4)]
def g107A : List (List Nat) := [[],[97,83],[16,99],[16,48,80,96],[48,101],[48,81,96,16],[80,49],[80,97,48,49],[96,16,49,83],[96,81]]
def g107D4 (j : Nat) := if j=0 then 0x57d4d10 else 0
def g107D5 (j : Nat) := if j=0 then 0xc1a0fd20fd10 else 0
def g107H5 (j : Nat) := if j=0 then 0xc0 else 0
def g107D6 (j : Nat) := if j=0 then 0x23440bf else 0
def g107H6 := limbs80 #[#[0x42000000c57a00,0x4eeb000000,0xa1000000f700061320]]
def g107L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g107D4)
  | 5 => (2,1,3,0,0,4,0,g107D5)
  | 6 => (1,0,3,0,0,0,0,g107D6)
  | _ => emptyPacking
def g107I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g107H5
  | 6 => lookupWord 2 29 0 8 1 3 g107H6
  | _ => fun _ => none
def g107 : Forest := ⟨107,6,fun i => g107Y[i]?.getD (0,0),g107C,g107A,g107L,g107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P4_0 : block g107 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B4 : block g107 4 0 1=true := g107P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P5_0 : block g107 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B5 : block g107 5 0 2=true := g107P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P6_0 : block g107 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B6 : block g107 6 0 1=true := g107P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107T : checkedTables g107 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g107 0 0 0 = true)
  · exact (rfl : block g107 1 0 0 = true)
  · exact (rfl : block g107 2 0 0 = true)
  · exact (rfl : block g107 3 0 0 = true)
  · exact g107B4
  · exact g107B5
  · exact g107B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107G : graphValid g107 (boundsBefore K91) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low107 : Lower true (varsX 107) (graphGoal 107) 7 := lower_forest (g:=g107) (i:=0) (hints:=16777299) (before_sound K91 V91) g107G g107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K107 := extendKnown K91 7 [(107,[]),(115,[67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V107 : Known true K107 := extend_ok (m:=107) V91 low107 (by decide +kernel)
def g155Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff00ff87f87ffc0,(pn 603429 892090504471965951)])),(BitVec.ofNat 152 (word80 [0x1440a0a05101100285,(pn 12103 372279220251201809)]))),((BitVec.ofNat 152 (word80 [0x1ffff0007ff87fff,(pn 604609 473866303341002752)])),(BitVec.ofNat 152 (word80 [0x588ac4c5622a012b06,(pn 203675 442086709000894327)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,(pn 1208778 389667410376396559)])),(BitVec.ofNat 152 (word80 [0x61030101800c220c08,(pn 56696 653409378715705890)]))),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,(pn 1208925 675512518183751664)])),(BitVec.ofNat 152 (word80 [0x800c06060430443010,(pn 226710 539274650235716676)]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008080040004020,(pn 302305 313937546312976520)]))),(0x0,0x0)]
def g155C : List ColumnInfo := [(2,0,153,0,7)]
def g155A : List (List Nat) := [[],[67],[48],[48,64],[64,48],[64]]
def g155D7 (j : Nat) := if j=0 then 0x3f else 0
def g155L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g155D7)
  | _ => emptyPacking
def g155I (_ _ : Nat) : Option (Nat × Nat) := none
def g155 : Forest := ⟨155,7,fun i => g155Y[i]?.getD (0,0),g155C,g155A,g155L,g155I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g155P7_0 : block g155 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g155B7 : block g155 7 0 1=true := g155P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g155T : checkedTables g155 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g155 0 0 0 = true)
  · exact (rfl : block g155 1 0 0 = true)
  · exact (rfl : block g155 2 0 0 = true)
  · exact (rfl : block g155 3 0 0 = true)
  · exact (rfl : block g155 4 0 0 = true)
  · exact (rfl : block g155 5 0 0 = true)
  · exact (rfl : block g155 6 0 0 = true)
  · exact g155B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g155G : graphValid g155 (boundsBefore K107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low155 : Lower true (varsX 155) (graphGoal 155) 8 := lower_forest (g:=g155) (i:=0) (hints:=115) (before_sound K107 V107) g155G g155T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K155 := extendKnown K107 8 [(155,[]),(248,[48,81,32,66,98])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V155 : Known true K155 := extend_ok (m:=155) V107 low155 (by decide +kernel)
def g171Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff00ff87f87ffc0,(pn 604454 839313597785501951)])),(BitVec.ofNat 152 (word80 [0x1440a0a05101100285,(pn 23632 587332985302356241)]))),((BitVec.ofNat 152 (word80 [0x1ffff0007ff87fff,(pn 606823 83163942432739072)])),(BitVec.ofNat 152 (word80 [0x5882c0c1620a010b06,(pn 104076 823124529999196979)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,(pn 1206564 780369771284660239)])),(BitVec.ofNat 152 (word80 [0x610b0505802c222c08,(pn 114153 685532969491916390)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,(pn 1208925 675512518183751664)])),(BitVec.ofNat 152 (word80 [0x800c06060430443010,(pn 152001 225776126551671876)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008080040004020,(pn 303412 118581968886073480)]))),(0x0,0x0)]
def g171C : List ColumnInfo := [(1,0,170,0,5),(2,0,169,0,5),(8,0,163,0,5),(32,0,139,0,5)]
def g171A : List (List Nat) := [[],[80,49]]
def g171D6 (j : Nat) := if j=0 then 0x4e09f else 0
def g171L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g171D6)
  | _ => emptyPacking
def g171I (_ _ : Nat) : Option (Nat × Nat) := none
def g171 : Forest := ⟨171,6,fun i => g171Y[i]?.getD (0,0),g171C,g171A,g171L,g171I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171P6_0 : block g171 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g171B6 : block g171 6 0 1=true := g171P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171T : checkedTables g171 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g171 0 0 0 = true)
  · exact (rfl : block g171 1 0 0 = true)
  · exact (rfl : block g171 2 0 0 = true)
  · exact (rfl : block g171 3 0 0 = true)
  · exact (rfl : block g171 4 0 0 = true)
  · exact (rfl : block g171 5 0 0 = true)
  · exact g171B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171G : graphValid g171 (boundsBefore K155) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low171 : Lower true (varsX 171) (graphGoal 171) 7 := lower_forest (g:=g171) (i:=0) (hints:=83) (before_sound K155 V155) g171G g171T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K171 := extendKnown K155 7 [(171,[]),(179,[67]),(203,[96,16,49,83]),(211,[96,16,49,67,84]),(227,[16,99,67]),(233,[48,81,33,96,66,64]),(234,[16,48,32,82,66,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V171 : Known true K171 := extend_ok (m:=171) V155 low171 (by decide +kernel)
def g185Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fc7f807f8ff1ffe0,(pn 604462 896250374872625407)])),(BitVec.ofNat 152 (word80 [0x80801010100200041,(pn 9518 555970831433928977)]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc007fff800ffe1fff,(pn 609152 990492344101900047)])),(BitVec.ofNat 152 (word80 [0x109112121222404482,(pn 170162 640366113453646370)]))),((BitVec.ofNat 152 (word80 [0x7ffffff0001fff,(pn 1204208 64309679282458608)])),(BitVec.ofNat 152 (word80 [0xa12224242404848904,(pn 39274 415364522784343108)]))),((BitVec.ofNat 152 (word80 [0xffff80000000001fff,(pn 1208921 207994138794979328)])),(BitVec.ofNat 152 (word80 [0xc1c038383847090e08,(pn 228446 507827451933386342)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffffe000,0x2816ffff0000])),(BitVec.ofNat 152 (word80 [0x20040404008001010,(pn 304594 943988103620626568)]))),(0x0,0x0)]
def g185C : List ColumnInfo := [(32,0,153,0,7)]
def g185A : List (List Nat) := [[],[67],[112],[112,67]]
def g185D7 (j : Nat) := if j=0 then 0x3f else 0
def g185L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g185D7)
  | _ => emptyPacking
def g185I (_ _ : Nat) : Option (Nat × Nat) := none
def g185 : Forest := ⟨185,7,fun i => g185Y[i]?.getD (0,0),g185C,g185A,g185L,g185I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g185P7_0 : block g185 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g185B7 : block g185 7 0 1=true := g185P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g185T : checkedTables g185 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g185 0 0 0 = true)
  · exact (rfl : block g185 1 0 0 = true)
  · exact (rfl : block g185 2 0 0 = true)
  · exact (rfl : block g185 3 0 0 = true)
  · exact (rfl : block g185 4 0 0 = true)
  · exact (rfl : block g185 5 0 0 = true)
  · exact (rfl : block g185 6 0 0 = true)
  · exact g185B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g185G : graphValid g185 (boundsBefore K171) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low185 : Lower true (varsX 185) (graphGoal 185) 8 := lower_forest (g:=g185) (i:=0) (hints:=3) (before_sound K171 V171) g185G g185T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K185 := extendKnown K171 8 [(185,[]),(218,[96,16,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V185 : Known true K185 := extend_ok (m:=185) V171 low185 (by decide +kernel)
def g186Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc00ff87fc3fff00,(pn 1208925 811267012342611936)])),(BitVec.ofNat 152 (word80 [0x20a82a051048802a2a,(pn 47555 727143955783060579)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffff0007ffc3ffff,0xff1ffd9276c00f801f])),(BitVec.ofNat 152 (word80 [0x42308c262110088c0c,(pn 358978 575921012261688485)]))),((BitVec.ofNat 152 (word80 [0xffffffff80003ffff,(pn 1204205 758105008907223071)])),(BitVec.ofNat 152 (word80 [0x84c130480261113030,(pn 77191 49350768652265802)]))),((BitVec.ofNat 152 (word80 [0xf0000000000003ffff,(pn 1208923 513876730662093792)])),(BitVec.ofNat 152 (word80 [0x701c070438221c040,(pn 455119 83109229315633548)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffc0000,0x3280bbffffc00])),(BitVec.ofNat 152 (word80 [0x80200800400020080,(pn 606825 245970254570996240)]))),(0x0,0x0)]
def g186C : List ColumnInfo := [(2,0,184,0,5),(8,0,178,0,5),(16,0,170,0,5),(32,0,154,0,5),(24,0,162,0,4),(34,0,152,0,4)]
def g186A : List (List Nat) := [[],[67],[49,84],[49,81,65],[65,49,83],[65,83],[81],[81,67]]
def g186D4 := limbs80 #[#[(pn 45997 628584972743954704),0x31826f625474]]
def g186D5 := limbs80 #[#[(pn 587127 888071362785135936),(pn 1202589 966390085481570849),(pn 591720 875285560306173186),(pn 965963 861894045253646855),(pn 642860 393083801021781867),0x8118204c10001]]
def g186H5 := limbs80 #[#[(pn 906694 364975954185970176),0xc900]]
def g186D6 := limbs80 #[#[(pn 396863 504484021018098960),0x2150c8543]]
def g186H6 := limbs80 #[#[(pn 137571 602213949593915477),(pn 81711 510248942394110097),(pn 57134 826600653517795522),0x10]]
def g186D7 (j : Nat) := if j=0 then 0x1605f else 0
def g186H7 := limbs80 #[#[0x58a5001c4004,(pn 151115 727656339822870528),(pn 302310 430347780265754624),0x2c200002b25]]
def g186L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g186D4)
  | 5 => (10,2,3,0,0,7,0,g186D5)
  | 6 => (3,1,3,0,0,6,0,g186D6)
  | 7 => (1,0,3,0,0,0,0,g186D7)
  | _ => emptyPacking
def g186I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 13 0 8 2 2 g186H5
  | 6 => lookupWord 4 23 4 10 4 2 g186H6
  | 7 => lookupWord 3 31 1 9 2 3 g186H7
  | _ => fun _ => none
def g186 : Forest := ⟨186,7,fun i => g186Y[i]?.getD (0,0),g186C,g186A,g186L,g186I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P4_0 : block g186 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g186B4 : block g186 4 0 3=true := g186P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P5_0 : block g186 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P5_1 : block g186 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g186B5 : block g186 5 0 10=true := (@block_merge g186 5 0 1 9 g186P5_0 g186P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P6_0 : block g186 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g186B6 : block g186 6 0 3=true := g186P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186P7_0 : block g186 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g186B7 : block g186 7 0 1=true := g186P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186T : checkedTables g186 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g186 0 0 0 = true)
  · exact (rfl : block g186 1 0 0 = true)
  · exact (rfl : block g186 2 0 0 = true)
  · exact (rfl : block g186 3 0 0 = true)
  · exact g186B4
  · exact g186B5
  · exact g186B6
  · exact g186B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g186G : graphValid g186 (boundsBefore K185) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low186 : Lower true (varsX 186) (graphGoal 186) 8 := lower_forest (g:=g186) (i:=0) (hints:=269697104) (before_sound K185 V185) g186G g186T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K186 := extendKnown K185 8 [(186,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V186 : Known true K186 := extend_ok (m:=186) V185 low186 (by decide +kernel)
def g217Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7f01f9fc07f1fc7fc,(pn 37334 476678845590143231)])),(BitVec.ofNat 152 (word80 [0x122441489122489089,(pn 77039 522139388082668612)]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7ffe01fff801ff9ff,(pn 1171294 461254011929558799)])),(BitVec.ofNat 152 (word80 [0x204082010204010010,(pn 153486 152079703415001361)]))),((BitVec.ofNat 152 (word80 [0xf800001fffffe001ff,(pn 1208778 821983570169368560)])),(BitVec.ofNat 152 (word80 [0x408104020408020020,(pn 306972 304159406830002722)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffe000000001ff,(pn 1208925 243166791838986240)])),(BitVec.ofNat 152 (word80 [0x8306080c18308c24c1,(pn 613944 755050495812584516)]))),((BitVec.ofNat 152 (word80 [0xfffffffffffffffe00,0x181ffff00000])),(BitVec.ofNat 152 (word80 [0x40810102040100102,(pn 18963 541138186221160584)]))),(0x0,0x0)]
def g217C : List ColumnInfo := [(1,0,216,0,7)]
def g217A : List (List Nat) := [[],[116],[67],[67,115],[115,67],[115],[96],[96,116],[96,67],[96,67,115],[96,115,67],[96,115]]
def g217D7 (j : Nat) := if j=0 then 0x3f else 0
def g217L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g217D7)
  | _ => emptyPacking
def g217I (_ _ : Nat) : Option (Nat × Nat) := none
def g217 : Forest := ⟨217,7,fun i => g217Y[i]?.getD (0,0),g217C,g217A,g217L,g217I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g217P7_0 : block g217 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g217B7 : block g217 7 0 1=true := g217P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g217T : checkedTables g217 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g217 0 0 0 = true)
  · exact (rfl : block g217 1 0 0 = true)
  · exact (rfl : block g217 2 0 0 = true)
  · exact (rfl : block g217 3 0 0 = true)
  · exact (rfl : block g217 4 0 0 = true)
  · exact (rfl : block g217 5 0 0 = true)
  · exact (rfl : block g217 6 0 0 = true)
  · exact g217B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g217G : graphValid g217 (boundsBefore K186) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low217 : Lower true (varsX 217) (graphGoal 217) 8 := lower_forest (g:=g217) (i:=0) (hints:=50331651) (before_sound K186 V186) g217G g217T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K217 := extendKnown K186 8 [(217,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V217 : Known true K217 := extend_ok (m:=217) V186 low217 (by decide +kernel)
def g123Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfff83ffffffff3422b,(pn 663430 809542688952565759)])),(BitVec.ofNat 152 (word80 [0x805090080804034022,(pn 58070 945528416769167521)]))),((BitVec.ofNat 152 (word80 [0x3ffc1ffe07b50c,(pn 27370 500638952401141760)])),(BitVec.ofNat 152 (word80 [0x5610050404823a00c,(pn 23828 729744080800695175)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffc0001ffffad8c8,(pn 694798 777822643308445823)])),(BitVec.ofNat 152 (word80 [0x118002608110009088,(pn 685353 329396238031947018)]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000804f4,(pn 496341 65851206071484288)])),(BitVec.ofNat 152 (word80 [0x260004800260480444,(pn 151459 525580636205419028)]))),((BitVec.ofNat 152 (word80 [0x91713,(pn 767522 39355776071368704)])),(BitVec.ofNat 152 (word80 [0x380227011380881711,(pn 767388 350390878778829912)]))),((BitVec.ofNat 152 (word80 [0x4e917,(pn 596199 200807822576058368)])),(BitVec.ofNat 152 (word80 [0xc00438021c01044913,(pn 350635 765821803658227808)]))),(0x0,0x0),(0x0,0x0)]
def g123C : List ColumnInfo := [(1,0,122,0,7),(2,0,121,0,7),(8,0,115,0,7),(16,0,107,0,7),(32,0,91,0,7),(64,0,59,0,7),(0,2,25,96,6),(0,32,88,3,6),(1,32,88,2,5),(2,32,88,1,5),(33,0,90,0,5),(34,0,89,0,5),(64,2,25,32,5),(66,0,57,0,5),(3,0,88,0,4),(3,32,88,0,4),(9,0,114,0,4),(10,0,113,0,4),(17,0,106,0,4),(18,0,105,0,4),(24,0,99,0,4),(72,0,51,0,4),(80,0,43,0,4)]
def g123A : List (List Nat) := [[],[67],[96,81],[96,81,67]]
def g123D5 := limbs80 #[#[(pn 361611 849376623157887264),(pn 341138 326015000009689957),(pn 136785 315413105679128915),0xc185b54f0333]]
def g123D6 := limbs80 #[#[(pn 184091 212997839471034656),(pn 63729 508652557982052932),(pn 620948 725251647660706834),(pn 155790 701010189495866628),(pn 341039 592877149916575041),(pn 387454 756872372727156048),(pn 172438 337855695544607564),(pn 364228 506334143906011475),(pn 468845 328461558398834533),(pn 421804 105361877762307543),(pn 1012145 427080238340628339),(pn 253036 356207247070705436),(pn 1025681 928060889002430455),(pn 547067 382137564881884153),(pn 435457 625455861520993533),(pn 1168002 92424396370240831),(pn 125373 720140154732413015),(pn 510948 837145651651835448),(pn 219964 66124217990105310),(pn 78005 540474599218940521),0xc1a20710042019c0e0,(pn 303444 474293339419574272),(pn 75660 766473813064683776),0x28810000304010040,0x30810000]]
def g123H6 := limbs80 #[#[0x3e088b1002c0a408,0x2a40101018005600]]
def g123D7 := limbs80 #[#[(pn 1082623 340363233550504208),(pn 1023905 838305398877884943),(pn 648453 771849780667162815),(pn 90536 443466063929285629),(pn 155825 146666263575052248),(pn 75360 507263798492525893),(pn 1205616 74697424571947218),(pn 1197291 760585157784160592),(pn 417102 786060991779869727),(pn 1003485 264333011216236799),(pn 380887 547624549122584612),(pn 258671 976109163710851797),(pn 141684 928759566250721735),(pn 626608 740674713487074244),(pn 699511 781894059177744928),(pn 304343 933618818480347140),(pn 682395 793610014080427334),(pn 349752 2090278613430864),(pn 415600 749597248918258566),(pn 923296 448038334458501188),(pn 321571 749668135449461057),(pn 152042 974437878354043204),(pn 191348 729375644339736860),(pn 795720 198318773746606221),(pn 920973 586374908161984576),(pn 354344 138833176039543874),0x4c886]]
def g123H7 := limbs80 #[#[0x244440b81005,(pn 8305 646525168409988196),0x44c00000281c0,0x3c6000146cc6b44000,0x0,(pn 40013 365796480145424384),0x382000142f07,0x0,(pn 151909 356299386899398656),(pn 536211 57020282964279296),(pn 5035 961132381278050353),0x0,0x148372c00151800000,(pn 270973 447070807998070784),0x3a24000000002d,0x43b52c000003c1400,0xe1c002c1b804000000]]
def g123D8 := limbs80 #[#[(pn 992285 710214434654387472),(pn 992005 954499506039924799),(pn 78069 235508222347038373),(pn 162200 70331036926043278),(pn 45160 153502989674484480),(pn 113392 755314723238808600),0x1c652592]]
def g123H8 := limbs80 #[#[(pn 43324 989267702052953088),(pn 1007165 434510751422742528),0x6113e6488795fb0c,(pn 1077289 853943228191070280),0x460024b800cc4eb741,0x11145b4c001a60c400,(pn 1060171 707749827634462720),(pn 440410 682563896163222568),(pn 11942 51020736954368470),0x1098000009220000]]
def g123D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g123H9 := limbs80 #[#[0x94bce100006005,0x7a400dc0000000000,(pn 604462 909848889872921696),0xa00036200000031,0x14a006080]]
def g123L : Nat → Packing
  | 5 => (5,4,5,0,0,6,0,g123D5)
  | 6 => (33,3,5,0,0,9,0,g123D6)
  | 7 => (26,2,5,0,0,11,0,g123D7)
  | 8 => (7,1,5,0,0,9,0,g123D8)
  | 9 => (1,0,5,0,0,0,0,g123D9)
  | _ => emptyPacking
def g123I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 2 17 4 9 3 2 g123H6
  | 7 => lookupWord 11 113 2 12 6 2 g123H7
  | 8 => lookupWord 11 67 5 11 5 2 g123H8
  | 9 => lookupWord 3 41 1 9 3 2 g123H9
  | _ => fun _ => none
def g123 : Forest := ⟨123,9,fun i => g123Y[i]?.getD (0,0),g123C,g123A,g123L,g123I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5_0 : block g123 5 0 5=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B5 : block g123 5 0 5=true := g123P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6_0 : block g123 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6_2 : block g123 6 2 31=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B6 : block g123 6 0 33=true := (@block_merge g123 6 0 2 31 g123P6_0 g123P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7_0 : block g123 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7_1 : block g123 7 1 11=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7_12 : block g123 7 12 14=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B7 : block g123 7 0 26=true := (@block_merge g123 7 0 1 25 g123P7_0 (@block_merge g123 7 1 11 14 g123P7_1 g123P7_12))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8_0 : block g123 8 0 7=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B8 : block g123 8 0 7=true := g123P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P9_0 : block g123 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B9 : block g123 9 0 1=true := g123P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123T : checkedTables g123 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g123 0 0 0 = true)
  · exact (rfl : block g123 1 0 0 = true)
  · exact (rfl : block g123 2 0 0 = true)
  · exact (rfl : block g123 3 0 0 = true)
  · exact (rfl : block g123 4 0 0 = true)
  · exact g123B5
  · exact g123B6
  · exact g123B7
  · exact g123B8
  · exact g123B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123G : graphValid g123 (boundsBefore K217) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low123 : Lower true (varsX 123) (graphGoal 123) 10 := lower_forest (g:=g123) (i:=0) (hints:=16777299) (before_sound K217 V217) g123G g123T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K123 := extendKnown K217 10 [(123,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V123 : Known true K123 := extend_ok (m:=123) V217 low123 (by decide +kernel)
def g187Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe007ff87ffffff98c2,(pn 681107 978512140829724671)])),(BitVec.ofNat 152 (word80 [0x4050051004001018c2,(pn 604469 845636683571400769)]))),((BitVec.ofNat 152 (word80 [0xfff80007fe1ff83b0f,(pn 248022 238682878339710976)])),(BitVec.ofNat 152 (word80 [0x806056202841213a0f,(pn 94545 456087673887027655)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffff8001fffd03d,(pn 572312 541006924983038015)])),(BitVec.ofNat 152 (word80 [0x48118013084400015,(pn 572310 417890252268544650)]))),((BitVec.ofNat 152 (word80 [0xffffffffffe000462a,(pn 658909 645595296468828096)])),(BitVec.ofNat 152 (word80 [0x90260024009824628,(pn 11927 338971984691283220)]))),((BitVec.ofNat 152 (word80 [0x4984,(pn 490767 537616112936812544)])),(BitVec.ofNat 152 (word80 [0xe038043810e044100,(pn 471803 589009424578086424)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x2651,(pn 312862 544097635955900416)])),(BitVec.ofNat 152 (word80 [0x100400040010000000,0x820820820820820]))),(0x0,0x0)]
def g187C : List ColumnInfo := [(1,0,186,0,8),(2,0,185,0,8),(32,0,155,0,8),(8,0,179,0,7),(16,0,171,0,7),(128,0,59,0,7),(24,0,163,0,5),(136,0,51,0,4),(144,0,43,0,4)]
def g187A : List (List Nat) := [[],[67]]
def g187D6 := limbs80 #[#[(pn 1085058 544688303785199922),0x5]]
def g187D7 := limbs80 #[#[(pn 1158406 150179384192223538),(pn 314628 816901856520885549),(pn 939779 161773319689791653),(pn 340533 574811697872400818),0x81c60d4c72c071]]
def g187H7 (j : Nat) := if j=0 then 0x90 else 0
def g187D8 := limbs80 #[#[(pn 772482 799843098562526514),0x1e851ca301c]]
def g187H8 := limbs80 #[#[0x0,0x410000000000000000,0x9800000000,0x4200000000,0x830000c4,0xa00000]]
def g187D9 (j : Nat) := if j=0 then 0x5432101bf else 0
def g187H9 (j : Nat) := if j=0 then 0x1c8f5 else 0
def g187L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g187D6)
  | 7 => (5,2,4,0,0,8,0,g187D7)
  | 8 => (2,1,4,0,0,6,0,g187D8)
  | 9 => (1,0,4,0,0,0,0,g187D9)
  | _ => emptyPacking
def g187I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g187H7
  | 8 => lookupWord 1 53 0 8 3 1 g187H8
  | 9 => lookupWord 1 3 0 6 1 1 g187H9
  | _ => fun _ => none
def g187 : Forest := ⟨187,9,fun i => g187Y[i]?.getD (0,0),g187C,g187A,g187L,g187I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P6_0 : block g187 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B6 : block g187 6 0 1=true := g187P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_0 : block g187 7 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_4 : block g187 7 4 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B7 : block g187 7 0 5=true := (@block_merge g187 7 0 4 1 g187P7_0 g187P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P8_0 : block g187 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B8 : block g187 8 0 2=true := g187P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P9_0 : block g187 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B9 : block g187 9 0 1=true := g187P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187T : checkedTables g187 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g187 0 0 0 = true)
  · exact (rfl : block g187 1 0 0 = true)
  · exact (rfl : block g187 2 0 0 = true)
  · exact (rfl : block g187 3 0 0 = true)
  · exact (rfl : block g187 4 0 0 = true)
  · exact (rfl : block g187 5 0 0 = true)
  · exact g187B6
  · exact g187B7
  · exact g187B8
  · exact g187B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187G : graphValid g187 (boundsBefore K123) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low187 : Lower true (varsX 187) (graphGoal 187) 10 := lower_forest (g:=g187) (i:=0) (hints:=83) (before_sound K123 V123) g187G g187T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K187 := extendKnown K123 10 [(187,[]),(250,[96,81,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V187 : Known true K187 := extend_ok (m:=187) V123 low187 (by decide +kernel)
def g219Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x1ffc01ffc3ffffffe4,(pn 128743 465798951162086399)])),(BitVec.ofNat 152 (word80 [0x4829148289040820c4,(pn 127560 542766367560213801)]))),((BitVec.ofNat 152 (word80 [0xfffffe0003fe1ff047,(pn 209182 366830838514941952)])),(BitVec.ofNat 152 (word80 [0x2b0182b1028424243,(pn 209173 151593271317994727)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffffffffc001fff38,(pn 1154196 59364274738330655)])),(BitVec.ofNat 152 (word80 [0x80c0200c0030808038,(pn 322449 665193633783023682)]))),((BitVec.ofNat 152 (word80 [0x1fffffffffffe00010,(pn 805245 307818021151080416)])),(BitVec.ofNat 152 (word80 [0x30040300040030400,(pn 755659 742730109956788356)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe0000000000000000e,(pn 83721 87284587251335168)])),(BitVec.ofNat 152 (word80 [0xc0180c021810c0804,(pn 83536 233950735849758984)]))),((BitVec.ofNat 152 (word80 [0xc1,(pn 326216 869914294083387392)])),(BitVec.ofNat 152 (word80 [0x100201000200100000,0x42108421084210]))),(0x0,0x0)]
def g219C : List ColumnInfo := [(1,0,218,0,8),(2,0,217,0,8),(64,0,155,0,8),(8,0,211,0,7),(16,0,203,0,7),(128,0,91,0,7),(0,2,25,192,6),(10,0,209,0,5),(24,0,195,0,5),(128,2,25,64,5),(136,0,83,0,4),(144,0,75,0,4)]
def g219A : List (List Nat) := [[],[67]]
def g219D5 (j : Nat) := if j=0 then 0x2f8e017354921 else 0
def g219D6 := limbs80 #[#[(pn 865283 344084222770235681),(pn 122613 252300403286823500),(pn 356496 600393108893684882),(pn 335857 173472869248407093),(pn 61463 547409027525315425),(pn 13162 875281936736329806),0x1602]]
def g219H6 (j : Nat) := if j=0 then 0x80 else 0
def g219D7 := limbs80 #[#[(pn 1046246 414825617985194273),(pn 421825 134467890231431707),(pn 667380 131132113737831103),(pn 771985 325630150246666229),(pn 337965 253795769385276296),(pn 14932 961636505167870090),(pn 308824 23982245639676305),(pn 469991 120396854160149062),0x16520408a]]
def g219H7 := limbs80 #[#[0x8090000402c95b8e,0x257a000]]
def g219D8 := limbs80 #[#[(pn 645280 368535694603580705),(pn 135243 179143026475172740),0x2a851c612]]
def g219H8 := limbs80 #[#[0xf280000d30031c01a8,0x460000000c30018000,(pn 997747 493458802230036480),0x5]]
def g219D9 (j : Nat) := if j=0 then 0x5430211bf else 0
def g219H9 (j : Nat) := if j=0 then 0x12a400c802b19 else 0
def g219L : Nat → Packing
  | 5 => (1,4,4,0,0,0,0,g219D5)
  | 6 => (7,3,4,0,0,8,0,g219D6)
  | 7 => (9,2,4,0,0,9,0,g219D7)
  | 8 => (3,1,4,0,0,7,0,g219D8)
  | 9 => (1,0,4,0,0,0,0,g219D9)
  | _ => emptyPacking
def g219I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 2 0 4 0 0 g219H6
  | 7 => lookupWord 2 13 1 8 3 1 g219H7
  | 8 => lookupWord 2 29 0 9 4 1 g219H8
  | 9 => lookupWord 1 7 0 7 2 1 g219H9
  | _ => fun _ => none
def g219 : Forest := ⟨219,9,fun i => g219Y[i]?.getD (0,0),g219C,g219A,g219L,g219I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P5_0 : block g219 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B5 : block g219 5 0 1=true := g219P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P6_0 : block g219 6 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P6_4 : block g219 6 4 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B6 : block g219 6 0 7=true := (@block_merge g219 6 0 4 3 g219P6_0 g219P6_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P7_0 : block g219 7 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P7_3 : block g219 7 3 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P7_8 : block g219 7 8 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B7 : block g219 7 0 9=true := (@block_merge g219 7 0 3 6 g219P7_0 (@block_merge g219 7 3 5 1 g219P7_3 g219P7_8))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P8_0 : block g219 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P8_1 : block g219 8 1 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B8 : block g219 8 0 3=true := (@block_merge g219 8 0 1 2 g219P8_0 g219P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P9_0 : block g219 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B9 : block g219 9 0 1=true := g219P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219T : checkedTables g219 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g219 0 0 0 = true)
  · exact (rfl : block g219 1 0 0 = true)
  · exact (rfl : block g219 2 0 0 = true)
  · exact (rfl : block g219 3 0 0 = true)
  · exact (rfl : block g219 4 0 0 = true)
  · exact g219B5
  · exact g219B6
  · exact g219B7
  · exact g219B8
  · exact g219B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219G : graphValid g219 (boundsBefore K187) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low219 : Lower true (varsX 219) (graphGoal 219) 10 := lower_forest (g:=g219) (i:=0) (hints:=16777315) (before_sound K187 V187) g219G g219T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K219 := extendKnown K187 10 [(219,[]),(249,[96,81,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V219 : Known true K219 := extend_ok (m:=219) V187 low219 (by decide +kernel)
def g235Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe007ffffe1ffff9164,(pn 1039342 595502075698745343)])),(BitVec.ofNat 152 (word80 [0x44510a204404101144,(pn 963379 68109544206144073)]))),((BitVec.ofNat 152 (word80 [0xfff800fffe1ff8318b,(pn 285874 957522129299435520)])),(BitVec.ofNat 152 (word80 [0x80602c028040213083,(pn 283365 102303294878658755)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff00001fffda3d,(pn 232302 154240311584358463)])),(BitVec.ofNat 152 (word80 [0x80300b0881400a39,(pn 231709 662111913735643526)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffe000462a,(pn 658909 645595296468828096)])),(BitVec.ofNat 152 (word80 [0x902404c0009824628,(pn 16640 482082817481721108)]))),((BitVec.ofNat 152 (word80 [0x4984,(pn 490767 537616112936812544)])),(BitVec.ofNat 152 (word80 [0xe038070110e044104,(pn 316039 282051021124240920)]))),((BitVec.ofNat 152 (word80 [0x2651,(pn 312862 544097635955900416)])),(BitVec.ofNat 152 (word80 [0x100400800010000000,0x820820820820820]))),(0x0,0x0)]
def g235C : List ColumnInfo := [(1,0,234,0,7),(2,0,233,0,7),(8,0,227,0,7),(32,0,203,0,7),(64,0,171,0,7),(128,0,107,0,7),(3,0,232,0,5),(9,0,226,0,5),(10,0,225,0,5),(33,0,202,0,5),(34,0,201,0,5),(40,0,195,0,5),(65,0,170,0,5),(66,0,169,0,5),(72,0,163,0,5),(96,0,139,0,5),(35,0,200,0,4),(41,0,194,0,4),(73,0,162,0,4),(74,0,161,0,4),(98,0,137,0,4),(129,0,106,0,4),(130,0,105,0,4),(136,0,99,0,4),(160,0,75,0,4),(192,0,43,0,4)]
def g235A : List (List Nat) := [[],[97,83],[16,99],[16,48,80,96],[48,101],[48,81,96,16],[80,49],[80,97,48,49],[96,16,49,83],[96,81]]
def g235D4 := limbs80 #[#[(pn 79229 202524097992802576),0x30d095539259171d49]]
set_option maxRecDepth 16000 in
def g235D5 := limbs80 #[#[(pn 680650 10129346301559056),(pn 535180 543144751113452234),(pn 758708 119553766539494729),(pn 10067 38168488797016335),(pn 251597 467469103533500985),(pn 133314 811215145847808215),(pn 160964 241725602865942735),(pn 341541 773366760802789264),(pn 843648 656592286398140722),(pn 159898 58820620156735328),(pn 628965 101478800712280450),(pn 201411 974824524140073764),(pn 138451 196832281743389323),(pn 392035 79689295035013154),(pn 824248 542742503983371348),(pn 1082474 944230182693514418),(pn 227932 203979367079051809),(pn 31447 521703207745639558),(pn 233541 910806848147983279),(pn 20115 774273773538648605),(pn 506111 826303117458265379),(pn 95421 53302335809111024),(pn 322269 422242681246065144),(pn 78657 531287329571112256),(pn 719522 320151403169589929),(pn 320054 79746921384251891),(pn 654057 588326494964569092),(pn 291851 797192015530846826),(pn 219058 196220153490939192),(pn 793514 792147428154097732),(pn 155069 455878972690204840),(pn 127817 208997495841659780)],#[(pn 606976 838927574534194243),(pn 648487 222259793634429580),(pn 1072858 71652212989663061),(pn 40274 238237787184710691),(pn 709042 190356737503441640),(pn 209159 750500259053143516),(pn 644262 771576456423424972),(pn 384062 440860599693511328),(pn 36481 474789741075838285),(pn 640329 763340030499369895),(pn 100369 949082852396673544),(pn 357255 978073008831091847),(pn 572246 631196454344113170),(pn 396993 330810310932734088),(pn 910352 188928267261398322),(pn 729044 520598932488110756),(pn 307264 752881192015628422),(pn 88039 977994730087949349),(pn 823119 252764953204846699),(pn 80495 18640107972364377),(pn 199713 828247728812544596),(pn 477090 828745256606049849),(pn 78865 349731931579254218),(pn 777569 613572173540435265),(pn 63232 310094995160980258),(pn 52938 204878727851567462),(pn 351855 604930275835008017),(pn 1157967 360222310328281516),(pn 844355 397563265256429280),(pn 793986 335684727620845840),(pn 617833 701984023192768740),(pn 249272 53759835674078605)],#[(pn 614523 165824411780780299),(pn 555195 278453591859326602),(pn 1193044 232058858020791640),(pn 160946 370027217855516805),(pn 434534 116221951752724513),(pn 964186 784023148831330661),(pn 158325 476492271011563631),(pn 700132 638206287512642066),(pn 732237 923873895227979829),(pn 96210 390280165928240892),(pn 775136 984266407902650658),(pn 531472 351346401659938256),(pn 65987 902936183021852361),(pn 388492 151017430022001185),(pn 1068290 889629615512818113),(pn 875821 506694339976207554),(pn 171224 944660063866921496),(pn 430374 395039322949015765),(pn 420840 804946357628942896),(pn 321743 437300958187626827),(pn 883862 521471652294154578),(pn 632213 110414164054781696),(pn 316766 373496536491497591),(pn 635832 202288579974370596),(pn 177410 540097160218225803),(pn 159364 215318613153894009),(pn 501908 680681010291233348),(pn 462022 721070769019749554),(pn 103571 267501688026619795),(pn 928097 343181887141979203),(pn 946582 661332946381728556),(pn 835411 546954632990226821)],#[(pn 795832 306413942308422705),(pn 1016002 64581198019475756),(pn 1136238 362462325630076124),(pn 643477 652351380326990611),(pn 544719 745349845836864202),(pn 192462 837420500892337675),(pn 635865 697168357891254591),(pn 327061 993127334531148304),(pn 812445 961373584880459030),(pn 419522 290586790203148146),(pn 379579 453261463805395720),(pn 908728 878264144588297572),(pn 667649 355398798946431688),(pn 330872 726273659215949958),(pn 259299 595004680916293189),(pn 1084105 987857999766221420),(pn 1062723 611801597960980578),(pn 521427 494804554071762004),(pn 1078331 343216434264328384),(pn 153619 623865179804075309),(pn 952322 680265395676790092),(pn 715482 131970655381506978),(pn 62364 58111580543410613),(pn 200742 199646126745932818),(pn 940447 677565209558821166),(pn 1031174 914128653060502116),(pn 116363 676599261715579168),(pn 636870 746440817537989323),(pn 584617 537837555647708753),(pn 624561 733844855179268616),(pn 518599 191148540217862794),(pn 588283 436091719011525848)],#[(pn 925914 255490451448930469),(pn 1046395 629428915423848624),(pn 950054 240169498014270852),(pn 307518 252471673094802007),(pn 653186 827772741764926116),(pn 297632 490475024682375293),(pn 101117 6621212574533308),(pn 708747 187457002110759082),(pn 521287 892606937292043032),(pn 363495 798762645985193932),(pn 459622 74496772815391393),0xb94c2a843766264dcd,(pn 980248 565467847588531243),(pn 100397 986101733616560660),(pn 281029 564043258763435190),(pn 723223 368002429299575344),(pn 397688 970316683366539574),(pn 837229 296173520789553490),(pn 547210 422595260847528707),(pn 9886 485448868594587853),(pn 122834 585471170435088576),(pn 57284 356808995500622136),(pn 915405 373196681554901092),(pn 926958 770916098138210575),(pn 491362 576897505119442562),(pn 673560 826279537011286860),(pn 538501 894819437854572662),(pn 407489 236679101689661328),(pn 383877 986929369671209698),(pn 353316 770222919271101072),(pn 686794 8817273004015703),(pn 638414 575956549658762571)],#[(pn 243319 817258760428276817),(pn 183080 988085719084634527),(pn 457675 43536839110672695),(pn 1164628 543854357713402727),(pn 756242 611695290838575040),(pn 775326 241733412957724930),(pn 446467 792666314452045473),(pn 685075 919515330042045220),(pn 88735 56892507023778958),(pn 653721 294650971473100439),(pn 634280 486685761967398163),(pn 393918 783551740613694538),(pn 504137 313775998901488286),(pn 157658 279313960939992662),(pn 18890 619052091610388843),(pn 646983 807821881345572864),(pn 472312 903308434762470976),(pn 306953 965519307200790529),(pn 205460 162031463866302608),(pn 76738 455346701545275648),(pn 306953 821386526938890244),(pn 11806 204473148032696321),0x141000,0x0,0x0,(pn 911417 597024081207623680),0x70]]
def g235H5 (j : Nat) := if j=0 then 0x19f else 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def g235D6 := limbs80 #[#[(pn 341228 179088222840717584),(pn 322145 135409685513199989),(pn 439568 653782743271162912),(pn 38093 495196609830732652),(pn 1015753 88592389707013457),(pn 398210 171672579341074704),(pn 322179 705095692848419155),(pn 401790 46178822394824240),(pn 396993 96275865467372492),(pn 1088913 989437981118565750),(pn 1005071 158110572789448976),(pn 322205 605878825866910563),(pn 1061784 16982273456200018),(pn 1004997 990323166117118519),(pn 1084195 82810615806695267),(pn 399427 944917313914225168),(pn 624401 936063298450372964),(pn 420681 836249357051317584),(pn 1002932 53504770085241742),(pn 961412 434585931229794672),(pn 435440 600916468310035984),(pn 38727 34002145184364900),(pn 422486 161236297052438867),(pn 397011 864406655148262174),(pn 862868 740480266431991122),(pn 134975 151449567756894496),(pn 643083 909902044263860611),(pn 1061783 439695064721608016),(pn 402029 54586126768570935),(pn 677520 484339418031035250),(pn 132616 328096531899304272),(pn 397507 19174030349130115)],#[(pn 1066482 478428959792269410),(pn 38093 165886315476369979),(pn 1053532 20455347136615761),(pn 397011 133283633373413648),(pn 322077 114219865052084598),(pn 1061763 784561089227101472),(pn 340324 629238606626833079),(pn 753071 453264240670802293),(pn 397601 428642697356542224),(pn 322002 763167167129973105),(pn 440748 957173194017817376),(pn 944787 751834934281782110),(pn 900056 798330469052926800),(pn 398782 20578408166883600),(pn 321856 348892581012829575),(pn 421897 537651263309989664),(pn 944787 679214962594825021),(pn 679881 672857340314783077),(pn 361003 88884737645510928),(pn 322149 747114120760512851),(pn 361650 471506393750095648),(pn 944788 35509485077545976),(pn 1167406 37777393796861265),(pn 398782 20611390832410896),(pn 322149 747149305132348291),(pn 440714 369528081583229728),(pn 944787 749586950546539386),(pn 1051154 657750776138827090),(pn 399962 612089738668835088),(pn 322142 827370676700965767),(pn 462003 65110316890541856),(pn 944787 751834937503007358)],#[(pn 753669 205346732571233107),(pn 422393 852883368429781264),(pn 321857 501836075852356483),(pn 462318 965602643050338080),(pn 944787 895949612330271358),(pn 1199852 653092990629055861),(pn 341541 773886974051270928),(pn 322149 745970096091681107),(pn 440694 211416091509687600),(pn 359214 307962895580021628),(pn 1195111 893909242934859041),(pn 398210 171404934209388816),(pn 322260 390458517888160083),(pn 439568 960027630105871664),(pn 359214 452060543009440636),(pn 1121973 977518601398505778),(pn 399390 763159228292317456),(pn 322002 187271031227022215),(pn 461411 57932159374149936),(pn 359214 166102308710269630),(pn 895924 154029547790402899),(pn 400571 354779944664482064),(pn 322002 763171032600598885),(pn 462003 659585656126263600),(pn 359214 307959102050157182),(pn 829225 916731684423077716),(pn 439530 877990961292820752),(pn 322078 248039571329512321),(pn 1059402 619333987418886448),(pn 359214 517941102197359548),(pn 1047041 72683477751432565),(pn 341836 921377141539782928)],#[(pn 322223 516058167205159250),(pn 459583 965577877539554864),(pn 661445 763429503095554812),(pn 1195795 576642949771823441),(pn 398505 319555805019160848),(pn 322149 746023147527697236),(pn 440750 992800124694251056),(pn 661445 621568366469989214),(pn 1018100 974410567084541778),(pn 1004148 820669430917284112),(pn 322002 763171307478186375),(pn 462003 947816032277975600),(pn 661445 762862759612269182),(pn 753669 206208749624499028),(pn 422117 151796448698351888),(pn 322078 862764702669134723),(pn 1059378 425996789183534640),(pn 378103 704089729930904316),(pn 1149108 20050012712339280),(pn 421840 450487490937422096),(pn 322292 633927290668629892),(pn 421804 763499075842901312),(pn 378103 990594921872769980),(pn 1185706 594479433220216097),(pn 643791 675468755026379024),(pn 322002 191439296988049781),(pn 1062921 353780806214305088),(pn 378103 990591674877493998),(pn 1166815 741439269275568465),(pn 398228 618395248057712912),(pn 322002 765419551059211123),(pn 704021 501082745390318912)],#[(pn 378104 26605078733669356),(pn 1186351 996334832548450641),(pn 398228 618289181692854544),(pn 322149 747430264713114485),(pn 459934 183499300915987776),(pn 378103 758131277265650428),(pn 1018100 397685931858337617),(pn 1003872 119438506822271248),(pn 321986 49747683631690113),(pn 461411 75946669538101568),(pn 378103 632033787307901630),(pn 980322 60298125627494754),(pn 421840 450494640444211472),(pn 321986 625666376702614403),(pn 1059402 637348727374058816),(pn 378103 704648304386392766),(pn 1122598 918412585811447141),(pn 421840 450758246749503760),(pn 322077 998073316515953540),(pn 456710 614972267179382080),(pn 680335 444932382486184638),(pn 1166816 894642248859126097),(pn 398523 766300428484542736),(pn 322221 206891351520440693),(pn 460821 68366686983637568),(pn 680335 87499845067621054),(pn 1018100 974428159270586194),(pn 1004167 267413504626852112),(pn 322078 266034470687209863),(pn 1059383 325913252483140160),(pn 680335 339118685185131260),(pn 1018100 976679959084271444)],#[(pn 422135 598399820856361232),(pn 322217 208841673043016578),(pn 454958 462515727362790976),(pn 982566 827794937611043708),(pn 886481 724109660000472400),(pn 398818 914066555049148688),(pn 322243 96636515721008499),(pn 462000 795296274866063168),(pn 982566 541277601649148541),(pn 979122 462924030891872625),(pn 438959 29180807241335056),(pn 321923 213858273175068005),(pn 440773 204553267321083712),(pn 396993 27595992893244191),(pn 1090094 581058698602744689),(pn 418317 122514529691189520),(pn 321895 545992330336698245),(pn 1060602 846649141366723920),(pn 396993 306814789477220927),(pn 1129054 103416473636915537),(pn 398247 65104153501319440),(pn 322260 389332652340802434),(pn 1023961 848311510839149904),(pn 396993 384484251134870460),(pn 1129054 391646849788627537),(pn 700478 519796189434822928),(pn 322150 322765134289629540),(pn 455839 24329438410163536),(pn 396993 233631290163741436),(pn 1053810 446829361698261873),(pn 1040488 906562804192198928),(pn 322149 745495141428195667)],#[(pn 440196 185354692244391248),(pn 396993 489719575254942588),(pn 1122561 967521135363181874),(pn 361648 724617309962191120),(pn 322002 186954406238026118),(pn 459898 460947156971342160),(pn 396993 170021451194188510),(pn 895334 703805203235603522),(pn 78306 735645130997711120),(pn 321856 925054867448985990),(pn 399411 587129090012940624),(pn 396993 170021193496151002),(pn 1183914 991633563157661250),(pn 682769 645729468291301648),(pn 321930 711468212333803909),(pn 462573 238837539968452944),(pn 396993 98246723702375038),(pn 1166868 776971973482088786),(pn 399427 656759813693849872),(pn 322258 388609617393314146),(pn 134977 510832773058087248),(pn 396993 490317743940191194),(pn 1094227 804652714452159826),(pn 399427 656480814765785360),(pn 322189 503801516947831140),(pn 455212 987952302173538640),(pn 396993 453708679659668220),(pn 829225 626284692804605522),(pn 1003890 566498650933248272),(pn 322188 926777814690986850),(pn 457869 319098985051146576),(pn 396993 422185956169237214)],#[(pn 1018690 117053130749088594),(pn 418317 122412295510901008),(pn 322221 801383836821416050),(pn 1005091 982045578345679184),(pn 396993 170580879274427294),(pn 829813 346036064755503458),(pn 418317 122622577109713168),(pn 321995 271729954968992645),(pn 1044641 801339405518604624),(pn 396993 170019578588447550),(pn 1051153 252117518739702898),(pn 134975 133465952922190096),(pn 321986 337168836405213572),(pn 455249 881440344379607376),(pn 396993 240384441189417724),(pn 1047022 569679593132625219),(pn 986181 691871544468652304),(pn 321856 925900391890745734),(pn 419501 244346864322284880),(pn 396993 377728853841298358),(pn 867589 955167514266043731),(pn 1005071 158181508469309712),(pn 321930 707282371566860674),(pn 459069 510385306565446992),(pn 396993 240384492729025214),(pn 903006 551993431538144115),(pn 704020 294784220452438288),(pn 321930 711488003543251828),(pn 1060582 94062100321505616),(pn 396993 421940234647782078),(pn 895335 318546552542074212),(pn 1025141 215460495435579664)],#[(pn 322002 763206251332172162),(pn 1060600 540806203287392592),(pn 396993 239821818727252730),(pn 1037579 333034829834227316),(pn 1044030 681424955355513104),(pn 322150 49491414810489217),(pn 1066483 34552950698398032),(pn 699224 695288117005140798),(pn 980932 534785682063085908),(pn 436616 292637281670218000),(pn 322077 93989452396230530),(pn 1064122 139542094946339664),(pn 361575 387058661530813087),(pn 753665 778690157376279408),(pn 420643 717902489807538448),(pn 321784 291318903377424258),(pn 1061763 804827154411524402),(pn 361575 278411520049169079),(pn 980924 484286887495605605),(pn 441894 367006682129942800),(pn 322146 249013223393656709),(pn 1058200 412687062957147698),(pn 663807 17023242036855546),(pn 679291 376785297841720677),(pn 441008 923291147275127056),(pn 321784 865547921954306944),(pn 1026358 468126478337163330),(pn 78233 568625149618701118),(pn 826269 268411734881572211),(pn 421547 608425320798030096),(pn 321784 291319745191116149),(pn 441362 637924177129346114)],#[(pn 78233 289439890840503071),(pn 943742 764373534283530613),(pn 441617 666091594359572752),(pn 322240 790794058410295173),(pn 1061763 822841552384658754),(pn 380464 744905948600222391),(pn 754250 892000836804026213),(pn 436305 3552350282254608),(pn 322077 95115062393038162),(pn 422433 396201062307055170),(pn 682696 609600301032555435),(pn 821548 55413319800314194),(pn 422137 904226884484925712),(pn 321784 867781047250124167),(pn 1058240 782953850012014146),(pn 399354 210835246679868030),(pn 895334 755598798107821168),(pn 132616 256058732291901712),(pn 322149 743242244250204534),(pn 442556 217926559962349906),(pn 399354 497642298335314750),(pn 1053532 591623050196551536),(pn 1039310 620926107286063376),(pn 321856 921446272434240354),(pn 422486 160374090991255890),(pn 399354 497905081614353214),(pn 753661 168165223228119920),(pn 1022782 338085157421271312),(pn 321927 248517859893738885),(pn 462611 287499122247830866),(pn 399354 280074239187108415),(pn 866997 931102997147163507)],#[(pn 1025143 521129233935321360),(pn 322061 548111647407271298),(pn 455547 337440129292538194),(pn 399354 210273943594746493),(pn 821548 55149436875966821),(pn 441931 260630617606670608),(pn 321913 991630297496215427),(pn 1062964 32142307283556690),(pn 399354 497934225114940015),(pn 679874 773960636858500470),(pn 441931 260766682725304592),(pn 321784 863295881622642563),(pn 454369 51662662147365202),(pn 399354 210270647207346751),(pn 979122 462662346807841654),(pn 422156 351127055572224272),(pn 321923 213858017624387458),(pn 1022817 575969712438613586),(pn 1003817 407146698006086462),(pn 754254 345716393497693552),(pn 435438 6860675130673424),(pn 321857 498470524446899044),(pn 419536 410704759958652754),(pn 1003817 406583749126406973),(pn 979121 310022317243239793),(pn 1023372 633977396205013264),(pn 322070 193333532342517125),(pn 462611 863959607746858834),(pn 1003817 260250832138682943),(pn 679291 375976057408967012),(pn 1025733 816939592641497360),(pn 321856 342175718165773703)],#[(pn 155089 652271370294647634),(pn 1003817 399863539426149175),(pn 679878 233288100366126454),(pn 421879 649823044541974800),(pn 321923 213857759926349698),(pn 456415 505347737793434978),(pn 418243 928950968596841147),(pn 679289 662936941082317683),(pn 138537 660845918849960208),(pn 321930 129152579939892597),(pn 455253 360470982437229922),(pn 418243 928950985776710333),(pn 972038 915207434339749749),(pn 422174 797728223896111376),(pn 322042 525471162917117827),(pn 1062963 473695893362168674),(pn 400535 158781287681245759),(pn 752481 730593009640538994),(pn 421862 355863591088114960),(pn 322189 535347608281341827),(pn 1058241 666785646782813523),(pn 400534 802452665305678654),(pn 679286 207533634568457590),(pn 437800 342813092443147536),(pn 322070 751796379884583808),(pn 1060603 426487833908844371),(pn 1023887 457415735419355711),(pn 679879 381724697043276146),(pn 441360 564350047011835152),(pn 322150 319703016954716035),(pn 1058828 524097654541369701),(pn 421785 730832806263931766)],#[(pn 1121695 616839307259398000),(pn 1039332 526498726336107792),(pn 321930 709548487580252547),(pn 1042594 236391221639629157),(pn 421785 594612663578805047),(pn 971759 906799243266753906),(pn 437230 799793208059860240),(pn 321913 126934791395663747),(pn 454069 313463442337024357),(pn 421785 592925188108075710),(pn 972645 638745157609048690),(pn 1041693 709459252851348752),(pn 322070 770373197919214707),(pn 459086 827851370538584421),(pn 421785 594612664652546623),(pn 679286 204175726190396275),(pn 1042874 301220704799266064),(pn 322069 922571667578347392),(pn 758958 252435363903425893),(pn 1026248 640656616746926903),(pn 1121974 14673572876652914),(pn 1006215 144297631970542096),(pn 624088 380822706790791558),(pn 1065324 24463123160618288),(pn 397288 588104966022382398),(pn 1112528 126569713936729425),(pn 436026 284979818979475984),(pn 624452 661794751384566116),(pn 1046394 242308106206136656),(pn 397288 570087836987442078),(pn 829815 669893747473486194),(pn 400608 536568818725896720)],#[(pn 624420 382245521718163812),(pn 421272 132059724903697744),(pn 397288 588105019709473694),(pn 753665 782101117189888371),(pn 420678 594112219699823120),(pn 624438 861659384423823732),(pn 459660 959398635744104784),(pn 397288 386038972853797806),(pn 753664 630305512489884020),(pn 1046392 152828597684748816),(pn 624162 164458719663552899),(pn 401790 47586205865166145),(pn 379579 712668322110129101),(pn 811516 465979137700762961),(pn 420661 300009861395056144),(pn 624088 948875511930338677),(pn 454364 439132045380010321),(pn 398469 36736997634884222),(pn 679290 814714129197406066),(pn 401790 281068160865355280),(pn 624127 2004296693349766),(pn 461413 401211504740356433),(pn 398469 37316974986150559),(pn 1075967 854130323938215268),(pn 420679 746999949774374416),(pn 624292 735614076020637063),(pn 1062944 431632243374281041),(pn 1002931 963430060435194527),(pn 976776 250792623881949552),(pn 437798 325200455088293392),(pn 624273 962374972245327204),(pn 460823 681861898337604433)],#[(pn 1002931 946561340156953247),(pn 962633 364947411588748644),(pn 1003910 454148347009009168),(pn 624015 746765770149524865),(pn 422486 160655905234731346),(pn 399649 645266002711692190),(pn 980341 675746368810227568),(pn 1040491 500497648945023504),(pn 624292 408554447807769954),(pn 420717 2606919601210706),(pn 400830 201964583168000815),(pn 1104299 747186731487449444),(pn 420682 52737133141380624),(pn 624088 372976629396061831),(pn 1062964 33549621504364883),(pn 1005292 859604958071767615),(pn 962611 459441022996943216),(pn 421272 348283609056890384),(pn 624162 159917757042048391),(pn 462594 13098188579098979),(pn 402010 612345651612631615),(pn 753661 170419496926942065),(pn 1042854 989776676476768784),(pn 624016 318199541331983750),(pn 420717 4858478928189780),(pn 420900 277530080307594031),(pn 812105 641557571889649009),(pn 438410 526713453315723792),(pn 624145 443155175153516421),(pn 455253 363004248637691236),(pn 422080 725069971008799407),(pn 679288 510019010014612849)],#[(pn 400627 577375761319171600),(pn 38587 567622913876752260),(pn 421305 569615725668974931),(pn 400258 495888134486655918),(pn 980302 476415779113130864),(pn 1039311 503563159587081248),(pn 38728 781947456906393990),(pn 457299 778989407030579539),(pn 400258 370950065581753255),(pn 943705 293598643581492580),(pn 441932 143199809440140320),(pn 38442 299551801288490884),(pn 439591 481139406217514835),(pn 1004721 10541403063747375),(pn 750711 422437178081680740),(pn 439589 406948702961880096),(pn 38581 227153874523839861),(pn 1062962 898097560822863203),(pn 421508 885011984777511607),(pn 1094261 276553876654658419),(pn 1042874 30838154903524384),(pn 341147 600087717044190596),(pn 399391 987481477806115152),(pn 397011 931961147775026138),(pn 829225 589130013322857009),(pn 398247 82838765207896352),(pn 341147 548576696794835282),(pn 399447 327713393461773648),(pn 397011 653355947952473050),(pn 867003 422114661406165601),(pn 1021599 458854579773718816),(pn 341147 548048931213470578)],#[(pn 135013 251417071927280976),(pn 397011 684877863989052282),(pn 1164453 729553112376413553),(pn 1040488 924575003409989920),(pn 341147 549422221236595026),(pn 1061741 933113563183139152),(pn 397011 936499967207965434),(pn 1164509 899573565087141202),(pn 399427 674772290205466912),(pn 341147 550020355562104967),(pn 440197 338293786889800016),(pn 397011 936516460956124026),(pn 829220 169047861778828627),(pn 401788 857767433384313120),(pn 340820 172089049769425780),(pn 1066486 170201917120434512),(pn 662644 874398397074014783),(pn 679291 376784215509962085),(pn 442188 380004758589064480),(pn 340742 927487336230485893),(pn 455527 736666346332456273),(pn 398192 345162517767815869),(pn 679290 815839771171364707),(pn 1026322 977981377272956192),(pn 340812 679807911968044417),(pn 457910 825416326269753681),(pn 700423 662721232249586239),(pn 980888 737561897367635813),(pn 435436 871988735151785248),(pn 340968 289302089466444643),(pn 460248 373766924169233233),(pn 1002654 975205696274203295)],#[(pn 944313 442819492879928694),(pn 422173 662931055271052576),(pn 340931 991402640441014145),(pn 461446 837922759040681299),(pn 400553 316188331080712767),(pn 821548 55150553436920692),(pn 1046395 341237494812593440),(pn 340746 964402004118011268),(pn 1062964 609746491548228435),(pn 1023905 624938825903276607),(pn 1051744 410390312813200757),(pn 1039332 544381181302773024),(pn 340820 175479966178143090),(pn 1058235 922461817065031013),(pn 421804 33478735401616062),(pn 979726 881500570004619889),(pn 438411 409155113056834848),(pn 340817 290364753428544384),(pn 459087 980790467329379685),(pn 397307 50608357072732735),(pn 1094208 221875926796159329),(pn 436026 303073366203253280),(pn 643199 764472494033722243),(pn 418319 500103778453275984),(pn 397307 43855158802416570),(pn 1094249 711287493946872147),(pn 438387 486419787728634400),(pn 643121 379289093812976518),(pn 1060600 541105463960621392),(pn 397306 765233450199319290),(pn 829222 496283243806328694),(pn 417137 989922122723836448)],#[(pn 643308 677256491435882354),(pn 454364 439149946215957841),(pn 398487 591566880433275518),(pn 679290 816965946208276836),(pn 441930 413950039925016096),(pn 642905 785256916615487363),(pn 418354 665335431965301073),(pn 1002950 410176333168018238),(pn 1075929 790269240152300898),(pn 421270 60718860742247968),(pn 642974 958293743944924551),(pn 454327 563675957908031841),(pn 417376 821091812039492286),(pn 829218 999256824850285908),(pn 1006271 655403081905309216),(pn 642905 211605417594518919),(pn 1062964 33567213690409299),(pn 1005311 306349031781335615),(pn 962611 459441040176812400),(pn 440161 832229486147227168),(pn 643048 745234323982643074),(pn 457871 646632918632976739),(pn 402028 988165696649724599),(pn 753661 168167714372307312),(pn 1041674 415906511289405984),(pn 643324 836753599313471872),(pn 454364 442527540209109332),(pn 402029 55713126187041658),(pn 976799 903138232589981554),(pn 1042855 7596491492905504),(pn 642905 211607618765503844),(pn 1060602 851451679305750868)],#[(pn 402028 988723735292314427),(pn 679287 360456530484135798),(pn 1040513 424083859587569184),(pn 642905 209355837205183876),(pn 455547 359131428360409445),(pn 398247 405626222506967615),(pn 753663 472881301776059248),(pn 1039309 540028887098279248),(pn 397414 786298085657672067),(pn 1043462 363836660508347729),(pn 700479 183608723191186231),(pn 1092437 911187954032546160),(pn 1021895 813446334359881040),(pn 397632 668181139743765892),(pn 462612 727595205039852113),(pn 114905 702613358004748863),(pn 979751 939243075469970785),(pn 418041 646367157291943248),(pn 397414 781233477402034055),(pn 1066484 783145940802703457),(pn 417136 942485546655367743),(pn 1047023 196824601593237360),(pn 399447 328341407819990352),(pn 397665 527552071061823347),(pn 1042575 785213681114892641),(pn 417137 6664845943456567),(pn 811809 35608508348108898),(pn 418336 793960372517569872),(pn 397633 244360159372566387),(pn 1043461 228929451348822369),(pn 417137 259394449429316407),(pn 1010424 823931264512675155)],#[(pn 136175 396881277658694992),(pn 397701 282791696546717540),(pn 723540 499380610649673057),(pn 417137 151309741999604535),(pn 963202 42933994763718244),(pn 1021914 260436647134463312),(pn 397669 561088762203272578),(pn 437799 568987763128486497),(pn 719368 362494517203780443),(pn 1051169 681549194715596130),(pn 437521 408074344963867984),(pn 397632 690153797293272453),(pn 462297 133347854319192929),(pn 1021599 924913403891892799),(pn 980924 480397983854231922),(pn 437816 555702480672752976),(pn 397342 725893163433131908),(pn 1060601 136477422769000289),(pn 1021599 781927416405246527),(pn 820958 65037464274600564),(pn 1039310 692740438407611728),(pn 397414 785172186824571265),(pn 454657 282109009193451858),(pn 399428 176548969669018334),(pn 1165062 759214271573657456),(pn 1039310 692809705756379472),(pn 397522 581629724053436804),(pn 455526 873154062345684562),(pn 116086 79202603552817851),(pn 826268 112147783717618033),(pn 436341 969375169723074896),(pn 397407 290621123374149474)],#[(pn 155083 905748683233544034),(pn 1022780 652771307493344055),(pn 679878 227676261737434481),(pn 438998 300244700544469328),(pn 397342 724768364111658884),(pn 1061776 540514319401866082),(pn 417727 293187921987584695),(pn 828039 306104559502233970),(pn 1041689 746291580765308752),(pn 1001805 62052826753596803),(pn 459087 976902594214612321),(pn 417727 309228974150599231),(pn 679287 358219350739127156),(pn 738278 852680465134226256),(pn 1001948 21785024774470016),(pn 459085 672185484908807522),(pn 418907 902537165959938623),(pn 679288 510016054950758259),(pn 1044052 82322576922479440),0x12003000600008fd83,(pn 17267 17190302499856390),(pn 446290 439586765913768203),(pn 19463 655464205087152704),(pn 313908 919481225766375432),(pn 232000 143393605840216228),(pn 680274 143076077666307204),(pn 835979 60114947665096323),(pn 86114 508725660526117955),(pn 328297 214317204595819696),(pn 908292 410397729565725265),(pn 329294 463365828307159061),(pn 448947 257250800826384752)],#[(pn 354640 123783874606536704),(pn 612031 146803128561669190),(pn 125740 655181219082401895),(pn 898557 124468504691279534),(pn 1059933 902779122259095681),(pn 941671 509421306820380444),(pn 588855 417233458897342941),(pn 260332 17895707486265228),(pn 463309 27955864110239560),(pn 166694 845605472328872071),(pn 344899 648757794644560098),(pn 833889 845166574143574690),(pn 952076 118258285741175333),(pn 747359 840916210932453994),(pn 251036 885784432136562636),(pn 314545 403934433821757706),(pn 201007 924421570054458535),(pn 872656 963526575249951402),(pn 1155546 906591458171596434),(pn 961152 460186017891833132),(pn 908520 271456715346322158),(pn 411754 729593298787512404),(pn 1148200 39180270807751628),(pn 245946 854770020801755337),(pn 425258 570662227970034964),(pn 551858 807325921864636275),(pn 671151 943120432061606967),(pn 1090932 972574856708346763),(pn 827495 929025813843098108),(pn 546504 312412582011186510),(pn 288229 453981753733299439),(pn 1069901 589940107977543505)],#[(pn 344662 707937257069541635),(pn 76097 447034710869926207),(pn 29885 279219625498977291),(pn 860699 500711961918325165),(pn 20117 398058531747541328),(pn 327855 478830225990899985),(pn 526870 87452953061544298),(pn 118649 781738762755185876),(pn 690798 924714905756112200),(pn 191045 709779921726198931),(pn 1021417 344520838233541209),(pn 1004970 773637958473137170),(pn 368809 790859091936899380),(pn 1171512 458172899476968341),(pn 402673 188277273047154708),(pn 96906 644442470539355217),(pn 365488 931029875367191845),(pn 100721 46606059917759381),(pn 327385 121483747888548117),(pn 405779 281891544781908309),(pn 532847 197307088824325514),(pn 384288 733421560882617493),(pn 407716 358915197450464344),(pn 508054 232856562187621785),(pn 1172840 56060080531856161),(pn 1085149 831343063048765910),(pn 442084 730667266526213490),(pn 1103107 756095487348627309),(pn 705956 171773382383991493),(pn 718526 73388542836861791),(pn 642649 730545992511804941),(pn 993524 165016810390184477)],#[(pn 105042 170332028295591448),(pn 478390 57840850378186129),(pn 485695 90036798792538466),(pn 819953 631074671842138646),(pn 1031826 260451940282022504),(pn 811779 803104063045359269),(pn 1196748 495634962919877393),(pn 787622 585833477262196954),(pn 518680 246548191628813746),(pn 1151588 758566754624936836),(pn 442721 208155476698709478),(pn 738007 24153872459111792),(pn 946375 625072458353461013),(pn 932424 819436589757985329),(pn 865325 14451968237057308),(pn 551665 38186369869153743),(pn 438542 334248160003775811),(pn 84336 742826652878624951),(pn 141624 281424484345172855),(pn 1078314 629475792312186755),(pn 583098 546704902319143213),(pn 791828 697669856006742686),(pn 583985 706500549814977003),(pn 966298 351861493422612217),(pn 764831 396654951756854151),(pn 753503 245123155788787325),(pn 1199627 822864323166488551),(pn 318777 464579885528678333),(pn 340626 82739912251544736),(pn 617634 661992648793025033),(pn 306381 144706904598257857),(pn 47588 585702350127501608)],#[(pn 460680 193806755740864901),(pn 138580 291658471563769961),(pn 139461 573694974055384978),(pn 947233 554906528718818082),(pn 651283 576949877072562725),(pn 823511 837694196480844416),(pn 539250 841143821419031688),(pn 166860 967642405554823820),(pn 273175 789347901887953113),(pn 1169076 690571452821573298),(pn 344873 704817470317592995),(pn 687588 944655857570860610),(pn 184847 225386317004072053),(pn 350871 569831778157218345),(pn 175439 217078994485961107),(pn 410427 942462911975541067),(pn 734737 444221212954367442),(pn 271335 880327608174995557),(pn 719245 489650987175487070),(pn 691351 296750459502077465),(pn 502513 60313098786596233),(pn 183187 342764212662741402),(pn 529084 804714726071073204),(pn 300403 386176063826926654),(pn 46640 825745490223682471),(pn 749573 828535464941738617),(pn 1187230 43448973212952500),(pn 842966 196594086760578873),(pn 795398 357988691602328992),(pn 663680 464533742980520481),(pn 121087 495132803350111070),(pn 1106719 998323055704820265)],#[(pn 789863 936170590743197336),(pn 686702 433460195306482143),(pn 768152 11362500902298810),(pn 203000 334921632030832554),(pn 870001 118798411268766405),(pn 1131883 190334360881704522),(pn 580997 217424401976983467),(pn 838787 728057747446494915),(pn 196801 445213335784991853),(pn 712154 656740966000675675),(pn 1119601 226113394427098291),(pn 1004596 940786601410304838),(pn 655042 645638294206395718),(pn 53987 689989852164220525),(pn 867123 656442781787167452),(pn 650175 650815954059734518),(pn 712587 28695044688896715),(pn 522222 298402338424911033),(pn 1125910 134185029077253035),(pn 135698 208206336682015666),(pn 887019 707088176116648111),(pn 898780 201435437188613877),(pn 1156681 19256374074961827),(pn 14161 45818987283414427),(pn 227904 969612508831682496),(pn 38297 507968828173548562),(pn 825282 184462403361423903),(pn 1039947 940305248721842032),(pn 926452 6501421490097934),(pn 379877 458955589835567386),(pn 713482 903384014487753852),(pn 234324 838520960811363269)],#[(pn 146328 234936771597290601),(pn 348441 639607978018326523),(pn 135190 599415293119599602),(pn 960100 880921304867954473),(pn 950138 17664816274617058),(pn 676291 997378656915632956),(pn 244397 365429742337227725),(pn 304832 496470144629730550),(pn 254136 128109894270505019),(pn 1044195 557315484056358644),(pn 995742 165843106025583431),(pn 258343 539674584659834044),(pn 147860 830958969262132749),(pn 856442 349824458653767380),(pn 426145 689868572296678746),(pn 1028722 701215944238749387),(pn 517103 19532602541176821),(pn 1023414 11441486822388576),(pn 732970 340084325031130684),(pn 488345 97387257670887213),(pn 623405 44047041682382810),(pn 44936 415357163618435593),(pn 9620 265838228210811906),(pn 208080 142737634538817924),(pn 416011 409775641594171488),(pn 265043 684967157319344328),0x9040204c9420284020,(pn 158277 820239514232366340),(pn 174884 650499292313322626),(pn 160860 231849458514856071),(pn 42559 306479276531520660),(pn 614525 903756784583115777)],#[(pn 633111 4555136928582404),(pn 56854 92512323934229000),(pn 916151 780200298535198737),(pn 624588 957590164657578256),(pn 153477 416274428244136458),(pn 38149 30960601245966440),(pn 75557 899826188200837120),(pn 14203 995206423232512136),0xc3010480040120002,(pn 9666 386628599617683456),(pn 18963 686396877052313602),(pn 306954 411395600032727598),(pn 151265 607319722607509536),(pn 179488 127572414132482080),(pn 5035 979781499450033154),(pn 75560 206160825463873561),(pn 647002 266974289131608068),(pn 387236 359725511539163656),(pn 5017 811643356189622272),(pn 14204 9842847688737024),(pn 618722 245232560800007169),(pn 605662 236402619718373634),0x1820000000100c80,(pn 912625 137059120508096577),(pn 312123 548751716304339072),(pn 690365 145562735117934624),(pn 609194 554555442328768518),(pn 614058 680293013953020944),(pn 85039 490224337713104388),(pn 155914 200302460709408833),(pn 23907 280125778054874161),(pn 155994 968102277478491140)],#[(pn 114556 606842717243245696),(pn 913796 380329561528213570),(pn 158237 252654228991658016),(pn 38369 227959259625423809),(pn 609339 839830495133718546),0x1048608016040c0,(pn 113928 298645594417285136),(pn 681249 968564092239616018),(pn 153476 911821397564604578),(pn 306954 73592633101402184),(pn 75707 768291586046189696),(pn 226677 68009706736322560),(pn 38258 763394910128443432),(pn 99467 172494412349768714),(pn 18901 586261842822432788),(pn 1079669 483891590529974805),(pn 613907 932138264814682250),(pn 758100 85984225216446978),0x141090385044401080,(pn 9593 752617927261077634),(pn 302306 940023447356571908),(pn 793952 477040698701579554),(pn 614535 120460409445810176),(pn 691863 583316786796298498),(pn 75569 393222437786636352),(pn 7102 288085353490284544),(pn 49624 194476387391776800),(pn 306954 111868844908765505),0x28585008401040a080,(pn 699205 390327574198497313),(pn 302240 822390918748310026),(pn 47371 239069375523192912)],#[0x20e141030a0818507,(pn 4768 629154247404945793),(pn 122929 107010937790955648),(pn 38081 582853353140912388),(pn 618648 744230391654647816),(pn 9593 172753001524764672),(pn 906805 45369204698579456),(pn 151337 383386855523634049),(pn 324681 720036844751030304),0x4c24100001186020c,(pn 911444 834227262366711808),0x10400006080000030,(pn 114039 510358959837094977),(pn 10635 196759989929115792),(pn 9592 320640375819665408),0x8101000a0800100,0x203040008000141000,0x10002000000000400,0x410002000c107820,0x40c9410102030c0010,(pn 75707 824657364592628752),(pn 18963 829456761531271428),0x200003040a08000005,(pn 604463 198046486844735488),0x100000040800004000,0x80002c1000028200,(pn 606842 540356891949664256),(pn 4727 176705711468986368),(pn 605060 177226181436776456),(pn 913796 578026149979881472),(pn 151134 608243545347201056),(pn 308734 202687101119758448)],#[0xb04000800f0704100,(pn 151120 339280805128863776),0x18208000101080,(pn 614000 172051098952007680),(pn 237598 981688687637594272),(pn 340938 506768693210644648),(pn 151856 56250561678300176),(pn 757951 711129951973433372),(pn 306955 697193015062822914),0x8000000064a080,(pn 389669 22938940483764484),(pn 113339 107178068056244749),(pn 75557 863725916473132032),(pn 642538 727965182690066432),0x200041000000200,(pn 151115 772559647544706048),0x800104001800,(pn 75557 864007393865629697),(pn 378999 886359081974236160),0x20006,0x200000000040008001,(pn 9444 743389110413819936),(pn 38074 88810795556175872),0x201910010081000408,(pn 226971 44927035377058816),0x7040a0240060501000,(pn 306373 145549204726484488),(pn 378983 781900925852483616),(pn 40168 2381195927750658),(pn 189561 79646124037374486),(pn 160709 480237036894032940),(pn 453975 818998392642748940)],#[(pn 42578 114001671524583944),0x241002a086012102,(pn 151116 16808277041164449),0x204040000a08001000,0x410082000000010,(pn 153476 910710855664009216),0x203040008000040,0xe080070400000000,0x21104000000800004,(pn 227854 182798529774231616),0x2a08005040a080090,0x80150400a820014100,0x608001908200021040,(pn 9444 733107576323968016),0x100000800100000000,0x400082000c1000608,0x102070400002000000,0x800000000704000,(pn 37778 931862957161971712),(pn 78740 224316251931214892),(pn 151415 496243744031640832),(pn 311685 411245900607793664),0x40a08185040a081400,(pn 760310 227817773013794868),0xc02102c105820b068,(pn 623358 896969007739437056),(pn 47523 443332878820313936),(pn 37778 933270400764747784),0x8200341413001018a,0x20800100,(pn 793973 247959388064317440),(pn 606842 553312847872416800)],#[(pn 18889 465946906309968032),(pn 4722 366482886959300611),0x80040400082000,0x1020000000004000]]
set_option maxRecDepth 16000 in
def g235H6 := limbs80 #[#[(pn 9463 252070872431789100),0xc1204010d08040702,(pn 4852 729403929837044481),(pn 5663 514662701984187408),(pn 4742 415101035816223489),(pn 142095 774003041843682311),(pn 38056 139133676340314890),(pn 481792 62888950620750612),0xe024984d00041908,0xc02e1222a123c122,0xb054e076007a0000,(pn 796229 507338964054310912),0x2067700af4450000,(pn 620177 485619954855837696),(pn 834634 918216334504407217),(pn 1136147 698050364575186944),(pn 342168 989231520912789533),(pn 20143 844528491374862367),(pn 1135901 232367960615596224),0xa069321200000000,(pn 227006 809123750699626657),(pn 78297 243413501530939557),(pn 379043 697385256069031184),(pn 227915 512046715369518090),(pn 908408 786784579668059137),(pn 775353 547099973506207889),(pn 543734 80662590441177091),(pn 151593 83961056992228867),(pn 628413 722524760386293805),(pn 229055 541642961663636669),(pn 689469 18199656781062251),(pn 756394 980293217837383680)],#[(pn 756266 957768315287478922),(pn 906769 595619292436406302),0x9346f340c1327812c,(pn 152107 259934947373559983),(pn 789788 160331299602546747),(pn 228760 425318066478807062),(pn 907579 808557616774600506),(pn 531132 530700625259962517),(pn 379554 466222922652102818),0x902a7326c2048046,(pn 304518 278935021060215385),(pn 229101 698318912247099394),(pn 153716 718419148575653999),(pn 229016 327799033088094248),0x15130000e0b90000,(pn 229831 487088958306713719),(pn 534406 796790061096296592),(pn 379919 933671550522229947),(pn 607785 660176795780968632),(pn 1095623 641155578486666341),0x153407e1b4f533e013,(pn 704011 953965218741903514),(pn 760744 928996701601104926),(pn 760835 959566720779485184),(pn 86704 333975134694826011),(pn 624473 450883060281769984),(pn 680113 7435057481580544),0xc09e90140000,(pn 680146 776497108806139904),(pn 302513 99760798839148604),(pn 185261 812661733950083136),(pn 302360 582376756467884088)],#[0x8048000031178098,(pn 765580 234550038208442544),(pn 454723 792024084745814016),(pn 758403 450319619303866368),(pn 238440 499461646252660484),0xf00870330000,(pn 1134726 190380490758246477),(pn 379629 535423388306112512),(pn 453789 904213257663152128),(pn 1135876 939582881226944594),(pn 330746 675764046856937522),0x340f000094710000,(pn 458530 717440202507837542),(pn 153159 887243478319468731),0x4000801c108ee12d,(pn 78286 833853201961653438),(pn 1059616 737931999451955287),0x7229040600000000,0x7064b21047033214,(pn 230200 667909626380554357),(pn 228688 940668439324780352),0x569f60a89079109d,(pn 766039 135183783669544039),(pn 1133773 784258339800694967),0x6263607d6056e226,(pn 686278 913018276719493120),(pn 324594 902612154240729184),(pn 758026 444249006900058142),0x580b]]
set_option maxRecDepth 16000 in
def g235D7 := limbs80 #[#[(pn 220984 518177734043664656),(pn 51704 642912620406382660),(pn 620339 947802555445369169),(pn 79647 9060002005816580),(pn 19625 872767854029722952),(pn 609424 708942824891865426),(pn 227917 499374428084860628),(pn 359206 506960125115193685),(pn 392033 946189681491179365),(pn 421490 375604635308389851),(pn 311754 872695571219808115),(pn 134607 89374062849392221),(pn 335883 233894665688735575),(pn 390924 629842609764966341),(pn 441283 318816879833286633),(pn 99552 542920416956653950),(pn 478382 892037357504071807),(pn 1177737 856561345721803295),(pn 1191371 654157820573911174),(pn 451415 516717871489188385),(pn 112854 167409810748498056),(pn 641985 987690601122013218),(pn 160497 361613778737211400),(pn 644300 262828104198408706),(pn 161146 524603788513979008),(pn 40250 323975176197424416),(pn 10062 581064162793534152),(pn 758094 156393608038493754),(pn 793986 196715201299987338),(pn 802959 672021990352347810),(pn 351855 645536491072124984),(pn 87963 909270930138918698)],#[(pn 787014 346979939983833035),(pn 838995 428555929808867058),(pn 521425 44973211844100988),(pn 1034837 16665292525342911),(pn 1146449 589337195835049015),(pn 1193472 782743024883208461),(pn 900463 581183085841286210),(pn 188520 132238419004016912),(pn 47130 69088401367642692),(pn 316079 881974173559427217),(pn 78800 933422066078401572),(pn 322000 279207398438560009),(pn 684927 241857271332670018),(pn 171240 744834121344839700),(pn 345041 136814582480198853),(pn 388491 306779330872076097),(pn 399354 281599039767571905),(pn 779859 378833274624606070),(pn 62738 574462931506944980),(pn 1035715 806096844103638935),(pn 554150 643138911988225013),(pn 440178 820000072912635135),(pn 1011569 657883924041441599),(pn 1160988 731744746740287597),(pn 1177950 624619993798124051),(pn 752506 476448181970954373),(pn 377036 284420530967845409),(pn 110935 72425904205383304),(pn 628064 391068514697392802),(pn 159215 926041109805477032),(pn 643716 947759895579355946),(pn 312259 947585073069135562)],#[(pn 78063 834119899228334992),(pn 623970 223818542153511590),(pn 760457 203536229536049738),(pn 794577 208443970203929362),(pn 803107 175907102305482406),(pn 654123 976332536394743225),(pn 162977 591797344134807406),(pn 947586 335486894621865451),(pn 843720 677134826293235066),(pn 815097 931131704281940798),(pn 1110616 421460022143619287),(pn 1033103 651441080519525427),(pn 449550 202161397492916493),(pn 754080 601574359547848771),(pn 225705 615911948149672464),(pn 63692 691760801616450180),(pn 314013 982317655171126433),(pn 79536 346623151810598200),(pn 624310 105226754902082894),(pn 1062716 848585964720085331),(pn 265695 278527055608246484),(pn 368654 698109853267630389),(pn 399117 640015992780216173),(pn 1006473 523678873268778457),(pn 856081 353486331984345456),(pn 252979 861856977703485277),(pn 1007718 262038310907571159),(pn 544720 898152724024138489),(pn 417137 413392483260335359),(pn 1087126 877661052407398845),(pn 1160988 570741060061499501),(pn 1158784 417276487904298003)],#[(pn 867014 630222999300219142),(pn 377040 875576674404173889),(pn 131586 201224619071554064),(pn 32880 553520278352343172),(pn 310455 596983795613027361),(pn 77583 994156950081112728),(pn 623849 974330791413097126),(pn 458161 599693181689711273),(pn 719011 955340072781331242),(pn 784215 759048336523898010),(pn 838295 275982462544767790),(pn 814036 863909286957136616),(pn 506035 785148799694106426),(pn 655413 999088815256412142),(pn 1089437 330414688635728891),(pn 874413 213190851709242622),(pn 510799 729253787065680631),(pn 389938 846116694257115359),(pn 986470 201927494490146879),(pn 890934 650860919269364239),(pn 1055087 648809031816250499),(pn 226002 780172055608639776),(pn 55983 970036150611365960),(pn 618569 483736782839647314),(pn 154061 352539070326949140),(pn 341112 186964691813623109),(pn 387454 467235171314031185),(pn 247970 265709659161458388),(pn 364226 290968881382022549),(pn 468845 323971015473026861),(pn 421803 969135681320777159),(pn 407682 447466030017477488)],#[(pn 139699 543729876982906844),(pn 346218 308312540254326743),(pn 393508 398750406176677349),(pn 419498 20522739566184313),(pn 865470 656760019186631102),(pn 1008323 352820168439959647),(pn 1206386 249365877477131291),(pn 299237 684943584880111876),(pn 490357 496727995358549057),(pn 122589 518297186647319824),(pn 30647 343615876035684804),(pn 308131 932993357675702897),(pn 77473 324953705911294620),(pn 321558 871503518443484839),(pn 684835 190871336985217194),(pn 775676 246766545115527978),(pn 958941 306025700111658714),(pn 833683 592204919310384026),(pn 813474 244969336648100580),(pn 87559 884354295813076664),(pn 41369 737262628510678830),(pn 1089403 174407029107472299),(pn 875042 816289081302256574),(pn 823371 187759350197601014),(pn 1183520 232856262415831199),(pn 1184902 442095828812256307),(pn 888840 963843033872504073),(pn 902821 886765510704833859),(pn 207409 183873981722741072),(pn 56278 868279614369649236),(pn 318588 27806747615893653),(pn 381253 731522234512360997)],#[(pn 397526 443291941992350089),(pn 703816 705132364130257506),(pn 138175 244842346303288280),(pn 639006 738979505934687382),(pn 466705 506113819826452293),(pn 399059 134815397842517453),(pn 402291 458289895653965157),(pn 177458 893871695458844505),(pn 307549 32853453989769175),(pn 388563 446627825214431205),(pn 440693 23149426500732909),(pn 854978 994542077091651967),(pn 856134 164258243393652863),(pn 1196931 405541897254478367),(pn 1203409 235530925855737989),(pn 602809 368468292365779489),(pn 150622 939152042903625864),(pn 642118 788710513458321442),(pn 160529 665652430973052424),(pn 644595 335227621585342850),(pn 161148 829039422978303072),(pn 40286 919310954569572512),(pn 10071 801885332672000680),(pn 606980 860841597710854698),(pn 756208 124881374573218194),(pn 793514 941045250416703140),(pn 387273 394647291790621874),(pn 776839 122211355554283306),(pn 763254 941738665496559562),(pn 804721 378201111370993650),(pn 825123 16031281470522334),(pn 1107738 549261904881193151)],#[(pn 1184219 297834779649524795),(pn 598304 726104777185038605),(pn 1056272 852080175399371843),(pn 301558 914506985125003536),(pn 75343 755881750066712644),(pn 321058 746962810243273745),(pn 80269 298426720996594948),(pn 322298 239078382257382721),(pn 80574 568776794819103056),(pn 20143 608417201499435604),(pn 307267 375022356178050197),(pn 379048 298245829966140469),(pn 396993 528444767994635597),(pn 99248 382094149568428915),(pn 327043 550429393709039253),(pn 988455 252310073971081126),(pn 549345 267985573832957925),(pn 402083 987941650709645307),(pn 1011421 219328148040196606),(pn 1159697 243482408722925679),(pn 1196608 911777581989634587),(pn 1186875 269297611336992902),(pn 452597 263511762366468641),(pn 132181 604464401972757640),(pn 632750 275931488073163042),(pn 159367 822833621536417864),(pn 644304 874522918727215634),(pn 161002 449668833353083524),(pn 342517 798106252969700513),(pn 85625 163436724133475016),(pn 776983 766488687566630578),(pn 798709 422233320177003440)],#[(pn 804140 123220781392983776),(pn 201035 66200948547517112),(pn 88037 698253833832021998),(pn 938148 521193434559823731),(pn 876778 971968634683985402),(pn 1107589 937616629186970367),(pn 1185953 32347772202324207),(pn 1184330 50350221156828215),(pn 598470 764816938374041869),(pn 1056902 351725288226104387),(pn 299484 377500397263472912),(pn 66090 876541594838127172),(pn 316375 156543092499518609),(pn 79093 746351576664782116),(pn 322152 433918944015166793),(pn 684964 133806102426783570),(pn 171250 326770094173938900),(pn 647273 168275749101067573),(pn 464049 751454341403760197),(pn 418244 36286495418217877),(pn 1011255 373649554828558197),(pn 403929 570829307859812316),(pn 1007676 757435891032027095),(pn 555331 235881013148261373),(pn 1041672 957229885997745661),(pn 1017177 468152691623076223),(pn 1122768 375056316997470319),(pn 1055215 537186939356750367),(pn 902499 339419385665988743),(pn 528446 585568861346277921),(pn 132038 147646296918510216),(pn 632750 26192823643452066)],#[(pn 160538 920554063249155600),(pn 40132 410925445204683396),(pn 312264 558760918501788321),(pn 78066 139971704602158248),(pn 623979 444870609482070442),(pn 618786 758471444835806858),(pn 759159 320289959829432994),(pn 199234 563034947892542186),(pn 654271 559569402524532665),(pn 768030 797448964916441066),(pn 933419 237172792707526651),(pn 804761 153439008253087226),(pn 824542 664168898943271870),(pn 1036608 228355949302517951),(pn 1184330 59357420210259007),(pn 1202892 171701878623871245),(pn 1056270 553556058876753986),(pn 264068 214849631198465552),(pn 66016 981654830807864196),(pn 318735 106405159841092833),(pn 80265 101109250630161976),(pn 624237 502699360885347666),(pn 156095 982621461415564628),(pn 416804 90561056378548693),(pn 708666 238238395457297494),(pn 382663 288558315455371061),(pn 400258 460289025036776853),(pn 100064 615062361728351088),(pn 478363 336121213811523549),(pn 997950 999844040282763223),(pn 544718 665488802114705397),(pn 399427 674531324637021949)],#[(pn 694579 947604130155086331),(pn 1081519 943241407865589887),(pn 1177369 498426503737123871),(pn 1201110 526293892787734791),(pn 602232 385316024880890433),(pn 150705 670281595770806416),(pn 37658 42883919338186788),(pn 311645 407178283334314505),(pn 682376 711560082706295426),(pn 170593 602555168279929504),(pn 42648 390857536629565608),(pn 652899 401143883894012138),(pn 465456 305194026317818417),(pn 796384 561674064543869868),(pn 803559 192066404119215840),(pn 503121 235609547255839536),(pn 125780 311153224554966954),(pn 957028 906742456496175099),(pn 883860 251878735542881786),(pn 976543 700157926873531262),(pn 807757 743467740797411551),(pn 1203228 704192252223768639),(pn 1202935 971599692579754509),(pn 1057445 375537342586360962),(pn 264362 496805943302243616),(pn 56574 842447999376773448),(pn 620976 397091792524499026),(pn 155241 795681737666024980),(pn 340895 509220868123744645),(pn 991918 243705038902249811),(pn 247988 712522177503389012),(pn 704236 713905030348889205)],#[(pn 478290 637852882803603205),(pn 421804 256793216209911233),(pn 407682 519383436322864497),(pn 253036 357262778233372636),(pn 327328 840165005273886711),(pn 388786 32544879749636069),(pn 400608 554660596789872633),(pn 704910 196377643674518014),(pn 1198472 390740693603127423),(pn 601296 150265553182311447),(pn 603818 793874189168816391),(pn 528156 27130769419439169),(pn 113148 532044897241703184),(pn 33008 490687781717780676),(pn 310483 244590702054238769),(pn 77620 820154875309083404),(pn 321563 482061438210187971),(pn 533737 908896394905307817),(pn 737897 423236200912564778),(pn 788938 409565854539689130),(pn 839476 155824762162506534),(pn 201014 674385636999166632),(pn 352485 105493635466788024),(pn 201458 71962417790778862),(pn 1075118 45890472812492779),(pn 872101 28708886297840634),(pn 823668 758675620724507518),(pn 1187723 784670863798182111),(pn 1203108 802046820703360047),(pn 900379 393253957155706125),(pn 1131787 483642479074678083),(pn 226296 919860257734870352)],#[(pn 56574 518195440585953620),(pn 318735 601724159478077525),(pn 381915 373349094062589461),(pn 397856 746856563596542341),(pn 401677 754445978284673377),(pn 100414 757119681911087704),(pn 629566 617101633574639766),(pn 459623 392773900815300389),(pn 417137 231074722832055629),(pn 1010978 703872908585271139),(pn 328302 522911195983378396),(pn 686538 542777601907781590),(pn 390044 84966508076866557),(pn 418631 942287796648707965),(pn 1016074 716748207092310463),(pn 1160860 617850613598955615),(pn 1196582 89467398672394775),(pn 601450 764246529203776134),(pn 528134 715868702966483617),(pn 113149 112952040217035432),(pn 637488 551314079292436650),(pn 763835 624096586714934314),(pn 795420 667413556286356234),(pn 198855 456209665130211010),(pn 351945 386083732319821993),(pn 692451 563086050567829546),(pn 777575 800350128810732650),(pn 798856 425360154911564722),(pn 662506 129732536730843845),(pn 203405 473165993379561144),(pn 126409 227548104059830254),(pn 1098857 130898736897341435)],#[(pn 873274 234426205215722494),(pn 824552 355844944424157950),(pn 1150168 663694987768713407),(pn 1184902 478133421924308023),(pn 598434 11503320951715085),(pn 1056305 173429812414782787),(pn 264224 443770794817193808),(pn 66018 785249724544934612),(pn 318736 223273682484680885),(pn 604868 744369393190639149),(pn 1057868 316000634469548048),(pn 124555 874845311119726081),(pn 609665 41948136417267232),(pn 1058015 894738446930870420),(pn 268592 520280009185889797),(pn 614535 128754913085496736),(pn 1133723 642763697214980374),(pn 417351 676317163220962825),(pn 618888 697720289194683744),(pn 756072 678936931923132816),(pn 577916 820616886249518605),(pn 624275 306872478378769952),(pn 151775 794892987073561120),(pn 736121 69925342554699282),(pn 629071 606703097658232480),(pn 756402 424479913958900388),(pn 908492 634852990751831574),(pn 634605 798815350668157280),(pn 76545 370796674680619834),(pn 1087947 965686521757806107),(pn 639771 49290661326517344),(pn 756729 864179893223752644)],#[(pn 32503 812715900969154079),(pn 644788 714553764747969825),(pn 756882 54533351073317966),(pn 183624 224052083730542115),(pn 649511 222904420831892577),(pn 832589 802628970101540044),(pn 334744 491270879527040551),(pn 654307 522734971383489633),(pn 908297 550724591277311312),(pn 495309 923811974159140395),(pn 659398 979478244154717601),(pn 304000 666610271240979930),(pn 670042 744043049397536304),(pn 664711 806157875579504673),(pn 606391 229537157956241000),(pn 823524 410684858424778292),(pn 669581 892964789695076449),(pn 1135457 689555163452016366),(pn 998257 230913734572809784),(pn 674968 508872653210708705),(pn 455602 941714933387429760),(pn 1161183 990820248531951165),(pn 679764 813207009558592481),(pn 304630 181033413060134912),(pn 98655 711642579867057729),(pn 684782 469462776277961570),(pn 758138 777114391557441672),(pn 263943 726848122619620933),(pn 689578 776049069880581346),(pn 909406 694990051092924684),(pn 415064 138186504672708169),(pn 694596 441312242019413282)],#[(pn 909551 967673737370339726),(pn 570906 988067549365077581),(pn 699097 588734013592911202),(pn 909694 934232933014833678),(pn 719665 999980718962832977),(pn 704189 38721612034690466),(pn 78724 458940874303277720),(pn 892037 636968160355364438),(pn 709649 443857501482737570),(pn 607795 530856015196785452),(pn 1038435 537710683777750618),(pn 713634 68934066700906274),(pn 985707 62894730253634454),(pn 1165943 323979192082562653),(pn 717618 685003020334890082),(pn 79132 605679521707002880),(pn 89247 729171336006770273),(pn 721972 244960853575174755),(pn 910405 155554009779473528),(pn 219116 842798666501748324),(pn 725956 867785481532315683),(pn 759427 782834614418541798),(pn 374959 692679711127008872),(pn 730826 956844264183146723),(pn 381774 513164842060680552),(pn 507190 61610468596137580),(pn 734885 364393181004281507),(pn 835248 520826604691066326),(pn 641781 613776063683884655),(pn 738943 771942235264369827),(pn 1137602 189139403277012544),(pn 755121 796177411289222770)],#[(pn 742633 235602203753435363),(pn 231030 37837579130703528),(pn 877907 143901057864380022),(pn 746322 692506841520922083),(pn 533379 94323623948390158),(pn 1003053 602808545224218233),(pn 750307 313079463499655971),(pn 911286 14605951833673592),(pn 1125838 950529992641904252),(pn 753996 772235763639777251),(pn 835841 140565291784146904),(pn 23169 619470621459082879),(pn 757317 287503046724158180),(pn 835949 518423785847197750),(pn 134148 618628335084334722),(pn 761080 538139310047235876),(pn 1062743 17097296446886044),(pn 261656 404894644365889157),(pn 765138 945688295587847332),(pn 382846 762886591081353480),(pn 389164 119103359676628617),(pn 768975 987804728266992164),(pn 685198 125286011709428082),(pn 511949 466827006251785868),(pn 772739 238441060311643940),(pn 685311 114971268130869718),(pn 622928 465986919101619855),(pn 776428 699849160261255908),(pn 609863 935298711542829626),(pn 736268 576324075397928594),(pn 779675 423636617603731044),(pn 685537 94552887206154900)],#[(pn 849608 974900404140297877),(pn 783217 306588459530082980),(pn 610082 996929079774286578),(pn 955865 535517654216627864),(pn 786316 456423189752997284),(pn 1063520 110047133757150022),(pn 1045593 164904523289691802),(pn 789489 390982140114136996),(pn 1139186 351561166956925852),(pn 1168378 368510782631515805),(pn 793474 9303030998662308),(pn 459292 403334216883442698),(pn 94044 101061748410336929),(pn 797679 993056543474617061),(pn 988326 580494530011731066),(pn 228635 653229542521341604),(pn 801812 192085492200282277),(pn 459550 665562419946329322),(pn 353782 184199022166951592),(pn 805501 657997397944084005),(pn 535223 825027710432449872),(pn 467122 510715557848141483),(pn 808969 751721076499067429),(pn 384211 863607615638082988),(pn 580462 765174499424288430),(pn 812437 843192955238268453),(pn 459885 23002530937378314),(pn 696164 274934669085560497),(pn 816274 883057519377959589),(pn 837794 249127865888806514),(pn 818949 478540928494499508),(pn 819964 346717487864928101)],#[(pn 90020 894043828634261208),(pn 632950 177084956519744514),(pn 379285 887730652983592101),(pn 307287 21406742546227202),(pn 94763 285688479729849617),(pn 175045 843343478725298241),(pn 379047 250919705056445507),(pn 307263 472294567454246996),(pn 80650 681754416883974737),(pn 95633 127774632842413059),(pn 458973 782699672626793504),(pn 28685 696430602423722000),(pn 340017 390110469683201152),(pn 19306 995796493475005504),(pn 643722 211319899658421316),(pn 155852 363735266405386288),(pn 9777 929631917360038017),(pn 58075 556875476593083716),0xc5a88301841210081b,(pn 105128 284413199246213425),(pn 303563 181173082356384770),(pn 155852 307581008484501580),(pn 636432 563523300316166722),(pn 459864 665671716359717891),(pn 765707 58311018718959764),(pn 482868 985216657678099456),(pn 99504 408330984260114504),(pn 232910 968788571769652230),(pn 912671 259857767219893312),(pn 28427 609332798356869376),(pn 188901 655938304521276684),(pn 614001 178046995852965442)],#[(pn 682755 521570003210011652),(pn 308153 149128232158629976),(pn 151489 294369428233855236),(pn 232614 92489336729899280),(pn 89809 455282180208083217),(pn 307267 561422291366061073),(pn 175042 316466434412925058),(pn 162055 872234574611480850),(pn 175392 872984663390702609),(pn 208670 803231793830184129),(pn 21329 265137306211191842),(pn 151489 869704008458899714),(pn 191256 241482219144750352),(pn 76743 166481553289269641),(pn 624607 331925786329629716),(pn 75710 62964523498063009),(pn 303414 424646271885447176),(pn 312066 29885377087029344),(pn 75710 76774601342390697),(pn 623427 389106028574954644),(pn 104188 964726925474480384),(pn 932764 334141834820583952),(pn 779264 405286441349853440),(pn 340920 78180378168296451),0xc444021811100c4420,(pn 99484 181469011283890449),(pn 233781 424611427518530322),(pn 629329 341518219768255556),(pn 56748 257928274953445640),(pn 458086 357191923656037909),(pn 779486 990106279366640161),(pn 314411 71083632755295235)],#[(pn 79196 772969268095234696),(pn 609500 172502013106528273),(pn 322325 805172312357782437),(pn 327097 743064523443799112),(pn 322526 913424014276838532),0xc94484432512110e94,(pn 321417 235898589526380817),(pn 378989 582260727116440849),(pn 19204 219426475235098689),(pn 303137 242576084692920644),(pn 1059073 983506907852194964),(pn 20739 346869661129048424),(pn 193034 315320109330205708),(pn 76546 226022581294682401),(pn 382979 253404689916236048),(pn 75853 319081295036551462),(pn 231409 846837202588537109),(pn 780375 894521462113972305),(pn 360083 997994270798955523),(pn 232157 229257132245782164),(pn 90020 999498567745026641),(pn 340717 200015878055527445),(pn 23692 902573315961143350),(pn 316549 21874562545574048),(pn 14929 217722273264439312),(pn 77154 734389876643602689),(pn 4742 3870510419821072),(pn 75856 545430955146619473),(pn 382533 90867997330129573),(pn 614204 57370639447639073),(pn 383415 636687965619774820),(pn 14555 854685314772910145)],#[(pn 397864 84211534659929284),(pn 323579 256612916789350920),(pn 96002 63501016398110993),0x14484441202001125,(pn 99317 293811728874885393),(pn 322030 742835374611251975),(pn 156147 401458462764061768),(pn 23963 476952419829825873),(pn 360083 989303730884920323),0xc4c944030403160c94,(pn 14188 219088220846051633),(pn 80603 120363002775672068),(pn 330992 599844181896343616),(pn 228167 858729957864833092),(pn 323588 480251031011477572),(pn 20147 407245714100588928),(pn 14766 998063675746618384),(pn 80580 301753633135993105),(pn 6217 760849230902596880),(pn 329482 129690127330723889),(pn 396974 527025082200555778),(pn 4731 969286490855706640),(pn 80613 644175562298630481),(pn 231715 398197983785981717),(pn 20144 138688602112803904),(pn 303785 894904517073372481),(pn 907893 710802696804831244),(pn 623739 973838458465830968),(pn 20444 198965514441082436),(pn 20167 192319265932120076),(pn 66487 271855801468276993),(pn 396704 212241355086398736)],#[(pn 26046 952675880044085297),(pn 99465 642378986270032145),(pn 20887 551274054262539268),(pn 321159 332045550358630412),(pn 56819 454244842398351621),(pn 327107 196963132506837092),(pn 58223 131636833851590081),(pn 80386 677646386359767569),(pn 75781 550856658508402769),(pn 609799 860301237961606418),(pn 321269 797754166386901040),(pn 56822 984169476070114628),(pn 623740 45894954096269328),(pn 303416 671722708226064452),(pn 27227 610988622124157016),(pn 341712 116940579279012032),(pn 381428 65564324600220676),(pn 312895 188167218524337153),(pn 160672 187999813774635141),(pn 114248 761149472408372231),(pn 188901 631310467084883080),(pn 644660 58504040731117616),(pn 160709 812210177196220481),(pn 321750 998085118548279814),0xc24185030981410c18,(pn 7125 130342680829764624),(pn 19111 261510607323553923),(pn 227118 718169234879340545),(pn 154750 27311217908647432),(pn 170153 204334698630881377),(pn 19335 808789474661630727),(pn 936804 711670273379011722)],#[(pn 175392 799115037918105696),(pn 39625 345310974351049090),0x3068009081a0030580,(pn 922632 442579732474372118),(pn 75711 802685450656153696),(pn 643465 672459523915268629),(pn 323540 120151826435015704),(pn 651789 203324096900825504),(pn 7254 795466275643789336),(pn 75789 66216461369901153),(pn 387899 343001712253477397),(pn 1024827 494191101632336952),(pn 614204 306245336397140224),(pn 246459 172174867762038337),(pn 396992 496666015219126280),(pn 644663 54809596768129224),(pn 38019 322788082853397953),(pn 114369 836004545130561541),(pn 538951 622863747988087856),0x851722060c0e040831,(pn 434905 216637268289196228),0xe084c482080708201c,(pn 318787 570699251602954289),(pn 79694 583276542471184480),(pn 916287 178385517615014017),(pn 61464 589591442029068801),(pn 623359 366594276013588481),(pn 913796 939617077351686512),(pn 28981 495712924722929744),(pn 108767 484274828940525955),(pn 38690 973944296941847425),(pn 230244 265853134612007960)],#[(pn 8291 956420852892922434),(pn 28566 231114431694135329),0x582011508201c21722,(pn 502060 728369163838555660),(pn 611611 96620690321187088),(pn 20522 891171527758233924),(pn 96958 465405271255843346),(pn 303430 512483522346165516),(pn 458092 684410205205697608),(pn 109297 553274797419417712),(pn 75642 333277360543368194),(pn 633024 560788198499139971),(pn 302381 627627318381028643),(pn 303135 364856030799334152),(pn 154667 915270836925782100),(pn 381372 995408190471929908),(pn 312902 903128839465038370),(pn 61544 404609592349688005),(pn 47555 994506622541185349),(pn 19853 889419784812168982),(pn 986974 992222879679780114),0x170c16041c31640250,(pn 58513 83479266890760467),(pn 232281 505179462938330374),(pn 929126 2688914778292308),(pn 321121 812587651501478032),(pn 699799 236679234465645336),(pn 908180 535213805289867302),(pn 936209 306381005700220976),(pn 623353 964436699599864144),(pn 132841 962506059841404931),(pn 47543 79609719182657620)],#[(pn 608115 528111494079453220),(pn 316786 587032236992758081),(pn 39330 197106592812516137),(pn 133154 939935110511924489),(pn 567283 632377710565153876),(pn 464275 797858008932042768),(pn 761560 284372014430691456),(pn 619017 897628892970124673),(pn 179837 902874504893302096),(pn 685343 110827452187085920),(pn 78514 82114921801733153),(pn 153483 865801133287081988),(pn 381363 457774847278471176),(pn 932732 17451394395042320),(pn 4945 746187001321800136),(pn 6534 916927202240169765),(pn 19783 146749159469581056),(pn 157323 201372261909535892),(pn 623375 561187786476493872),(pn 341230 547304325562073200),(pn 104575 210277445944103105),(pn 80360 942632244007535042),(pn 311805 631486712040424513),(pn 85316 266780672845185352),(pn 328242 882051225582321729),(pn 915014 826928219643976),(pn 100396 409164421481399621),(pn 21327 993993486445773593),(pn 473417 295500652044158226),(pn 310552 468555847230837809),(pn 28427 300985550501085569),(pn 38225 217229531266826243)],#[0xc3014183190c060c15,(pn 155839 682681723915096592),(pn 38018 763234239263933186),(pn 227292 710239302400021769),(pn 327107 108843072874940516),0x80b00219024100106,(pn 416182 838861254376113177),(pn 379869 567961231919679488),(pn 377846 190661863095935345),(pn 153642 955108600950867296),(pn 388193 327609017767364364),(pn 8321 949572984394612785),(pn 605644 669039166593466754),(pn 103895 526490826856269090),(pn 77338 372325200889186338),(pn 643500 995502427449345057),(pn 104005 196459017755562160),(pn 302620 295714594130805761),(pn 416751 307940162244855075),(pn 680921 493603854686888200),(pn 151420 479426425327736964),(pn 304675 722248810039628834),(pn 381921 463615968949579986),(pn 14360 792535534786408993),(pn 160566 527208550207718724),(pn 397861 776671310088246536),0x310150810542151008,0xc545d0031511085609,(pn 316786 301064637784805748),(pn 39482 93090128006219205),(pn 233486 236087002998183953),(pn 533931 983479885459654788)],#[(pn 645811 666113121536985121),(pn 80508 820620347779911877),(pn 398009 350852612188143893),(pn 231421 359587048358809612),(pn 530985 313101535621699648),(pn 926824 380664438773526865),0x1917120c605]]
set_option maxRecDepth 16000 in
def g235H7 := limbs80 #[#[(pn 170411 22563131471691776),(pn 85353 156957154317441026),(pn 19923 708601248708046888),(pn 718318 965086297931124760),(pn 681939 812543335495656144),(pn 302267 773076743525531936),(pn 4763 898691827631161923),(pn 609185 298817012855811586),0x141a0805004020702,(pn 94502 706129658617268269),(pn 47943 485644847390392358),(pn 151227 635449538820444160),(pn 680030 143555929810960528),(pn 377813 531111526473154562),(pn 154662 714155287378477056),(pn 305775 574035143814283265),(pn 621007 342432233782641030),(pn 4727 5190623950288128),(pn 108919 324315355986270727),(pn 727742 572585103936985088),0xc0102858181c0d008,(pn 39187 88122159262880200),(pn 983885 81665284442423392),(pn 31879 469702860377589410),(pn 605670 201027330846523721),(pn 605751 926012549385486465),0x80828152a07004391e,(pn 28398 784281166834600960),(pn 340545 522492311076892678),(pn 303264 488770913465098241),(pn 983507 329028766130385160),(pn 611697 502386275598992961)],#[(pn 489650 439058705158210049),(pn 321138 225916757229575872),0x7c3a0380432000005,(pn 49738 385246540564143362),0x682c38e51a1401001,(pn 122800 336014777044700260),(pn 703079 204920041552220188),0xe41709000db11228,(pn 377789 662029043292258560),(pn 306682 554005289308897536),(pn 12420 434800065114914882),(pn 610506 652256527919941632),(pn 21301 714294650446807811),(pn 80354 611871542279170088),(pn 425123 664627364431659024),(pn 246153 713771325581951076),(pn 569414 155754255293751360),(pn 611995 931159349245640995),(pn 849755 624965781271675616),(pn 302925 518154525478853888),(pn 610380 707324527689866263),(pn 876049 774171803384693009),(pn 807897 919059894149521898),0xd022e010e981d7b10a,(pn 21250 649494259578003456),0x1c0948811ca2,(pn 194370 969346107300417696),(pn 1041289 476023439466954752),(pn 653165 790940820133645448),(pn 60311 695790436577148544),(pn 908394 350959708547861316),(pn 58012 168822658460681608)],#[(pn 1009716 752991314399880840),(pn 309999 431162064810283649),(pn 60948 42472390276435808),(pn 907509 609203458390360090),(pn 869063 872055714164441104),(pn 154810 192355768791724130),(pn 122947 721513960730776864),(pn 30178 934371502356807136),(pn 1059363 585382988001587408),(pn 1024792 366454769022862275),(pn 268330 135286125731033359),(pn 289209 771957937543733778),(pn 272409 139779687290014160),(pn 5343 444832270025492067),(pn 1051354 668485819375355205),(pn 752498 989745849910256963),(pn 10007 409079484692824712),0x382d980761e80d84,(pn 368831 695861848320951992),(pn 340010 407049893959574677),(pn 134292 599446388797868654),(pn 165388 940855595426276624),(pn 1062906 5221409990658424),(pn 984711 880871517448974718),(pn 986975 896970382648389676),(pn 482899 198502041701574144),(pn 33132 658265695260246052),(pn 841481 269541887658688515),(pn 346548 699964426058993823),0x20298c908d00503999,(pn 659602 878774963452170240),(pn 769968 252662645864317584)],#[(pn 529109 113188412198748161),(pn 30702 182587971357687928),(pn 622914 252056251206565888),(pn 97926 507020412954819969),(pn 58466 955352647988734692),(pn 1058141 672242213327257966),(pn 15363 86670832001362122),(pn 852682 392638744154193920),(pn 70314 471907189509751912),(pn 474116 488346419037475650),(pn 170242 245250836597375844),(pn 209631 688729374903341645),(pn 649844 454550283536655697),(pn 314593 251679475245003296),(pn 539283 645467804212668645),(pn 750951 675323940676090309),(pn 178570 287222690954754747),0xd07ac20cc310b4903,(pn 191702 542794644902678400),(pn 38067 892335859112630848),(pn 1083942 882669755842348123),(pn 513854 145333075887643656),0x28178a042741102cc,(pn 612959 949195232147452416),(pn 852498 875608452122805120),(pn 226699 957557218028634143),0x181bb102cef7283ca2,(pn 1080905 415832329794202624),(pn 342255 757808946137749080),(pn 821780 542975172994400284),(pn 868915 435101051483623554),(pn 539788 882221512156776451)],#[(pn 6103 629706889664710480),0x30936881b83,(pn 151115 736591244174985764),(pn 43704 85397799110074933),0x7133ace768010d499,(pn 7645 246214703870377984),0x47507d300801481e2,(pn 5032 85548497550770508),(pn 675300 11462261707027788),(pn 78962 556110907470243584),(pn 7025 977747361771821276),(pn 63931 226812792987264781),(pn 264452 523105777476526200),(pn 416897 504532397466963462),(pn 41025 558872875463659360),0x1003d00000e,(pn 652919 912415874377580544),(pn 845316 481028235466953747),(pn 463973 322093475599858432),(pn 233830 927935654907223088),0x10801c00003488b3,(pn 99191 261646114671558656),(pn 1076699 561543821888452869),(pn 181830 783777445242982659),(pn 317859 526082403636346992),0xb42e260e1810a28,(pn 513443 720186276104716839),(pn 1194974 898014853803129862),(pn 688654 60078761983017856),(pn 39051 221216348640394156),0x20122c110728d01,(pn 898584 667859525589585004)],#[(pn 496374 795579051164393473),(pn 32424 869324221993585152),0x806ea9a2dc03668,(pn 831189 87525454419855394),(pn 868915 437431983929787775),(pn 445673 337173031966612229),(pn 159497 486873466125682304),(pn 530604 744651371651792906),(pn 581181 706923512624645107),(pn 81314 286529887051149347),0x502848005945ca781,(pn 721314 999374029011857152),(pn 604463 347201563269529605),(pn 1020031 161426370367296585),0x58180080ed00025dcd,(pn 92676 442392616990838784),(pn 21240 276978387833586888),(pn 1076702 225051826231314887),(pn 752052 118416028945170674),(pn 85668 718062402004230666),(pn 56756 119499541869257633),(pn 457608 380244315750938782),(pn 303436 422539279691679542),(pn 1190637 115859071235056005),(pn 599962 234714265620384003),(pn 83301 613927416587100320),0x1c09ed80eb090db5,(pn 647015 2239840855920789),(pn 89782 95839401459779984),(pn 314077 124600982002934275),(pn 312343 175399475014270978),(pn 680760 589935334783222603)],#[(pn 498267 751379548291056111),(pn 69527 274743167589033241),(pn 97585 702323703456519168),(pn 472655 232873832250391824),(pn 986346 252700296929493741),(pn 294004 343317294823327868),(pn 119461 848868712217254601),0x2e027f002e0000088,(pn 465372 734946763137683776),(pn 171253 393487246593426103),(pn 870115 54429518347481607),(pn 455194 312986064210115108),(pn 532280 962385369769287792),(pn 549106 253090081451029830),(pn 66225 396491946089120710),(pn 783912 844612371124846592),(pn 706998 254880135946988307),0x182ee0,(pn 495990 732817929336522664),(pn 359362 102163934608097280),(pn 937389 746849625654297746),(pn 647942 185959233269319425),(pn 947993 825426693861432452),(pn 737046 902313747197460482),(pn 536217 584167518102618155),(pn 81406 114353027986771468),(pn 643761 482391106535860128),(pn 151744 360653210368628034),(pn 614562 322419375138677774),(pn 1179418 276548999615451722),(pn 47316 24685284426392112),(pn 262557 138189570095063792)],#[(pn 161739 614806438880744220),(pn 37831 552543052588852262),(pn 194817 907837696041385984),(pn 199225 998352119160376962),0x66454000010c6528,(pn 281628 821881618536893776),(pn 1067713 62201142448178330),(pn 491716 767331223296168386),0x483f5806e4c0ed68c,0x90a39bfb240200d540,(pn 208325 98506104642469891),(pn 221970 272671077908358756),(pn 1129385 749249207334579715),(pn 25000 53218224323729920),(pn 1061010 355334088396648484),(pn 755578 745453257274949633),(pn 1032436 145355694901993556),0xa03d049edd103eb81,0x2c0ea0000000,(pn 908926 135592147144643584),(pn 519497 900765068950864437),(pn 656408 941724199436806687),0xd02bb00053845138a,(pn 962274 404627077950126080),(pn 869257 356658864881139715),(pn 1050770 871668447473615126),(pn 658327 695236522257162654),0x60032000008016cc1,(pn 5086 129281651489907968),(pn 132580 750001148144650077),(pn 404959 758148093561798656),0x41bf8000044273243],#[0x0,(pn 151473 800900704295998048),(pn 226792 810551715418423976),(pn 566868 733615470672879665),(pn 511618 513081967665382408),(pn 16761 180899993756666544),(pn 987529 332867946495148375),(pn 869063 907764914079302202),0xf0035d2f1000005020,(pn 9371 303428102199181312),(pn 117144 967743486561119312),(pn 566743 929862596984326028),0xd2184a266901fa,(pn 323191 155504276752531456),(pn 33831 965998390211517269),(pn 5112 635136862702272536),(pn 604463 424128833046973624),(pn 981110 390312699253932096),(pn 963068 154814478679444514),(pn 310643 170201269218598272),(pn 1059931 467732382909611904),(pn 906694 382947507006078977),0x9730d76ea35f9054,(pn 84523 236803791659016192),(pn 19516 655243255617683568),(pn 907079 306157659373192153),(pn 118983 522046143593979991),(pn 1053087 725679931979485219),0x50816c03c99444f81,0x400d800000000000,(pn 39004 776741387111007744),(pn 1175899 631086870917693895)],#[(pn 1187382 907379628629830675),(pn 324671 941868798111348929),(pn 378143 852986289292096652),0x1833c412098062d,(pn 372213 711707478119415808),(pn 1136329 551294913768366150),0x1d025a8023504c3c0,(pn 1147244 519118270436999168),(pn 1057840 572984434710413327),(pn 510733 990142902136152364),(pn 238405 905621357957400357),(pn 32442 62242449390221648),(pn 531436 862345469351298915),(pn 760335 834631954043517012),(pn 1166133 682753668304369724),0xd06b6a03ef0464101,(pn 757203 124743670194822656),(pn 1022871 24560871441438016),(pn 760302 562009337024741435),(pn 754106 779562225010832397),(pn 646383 167440418935007425),(pn 913693 768475071098148336),(pn 876319 386728255669144835),(pn 1196272 591672036454768801),(pn 752479 623258383541809732),(pn 31903 668312293916496864),(pn 661514 77541423123533712),(pn 765164 711446182925763774),(pn 871944 40565821371580957),(pn 350896 488208885482573312),(pn 548011 597992243180463378),(pn 906890 220748323861861574)],#[(pn 869238 710474168482496550),(pn 323614 92775195101519903),(pn 17747 22442914975840643),(pn 12656 82516590098167256),(pn 416454 489133535649369283),(pn 559614 569897730467692544),(pn 545620 25493997941439494),(pn 691958 285785902795169032),(pn 1008873 779322085678540933),(pn 445641 317184056306174236),(pn 386654 6438382328725743),(pn 923458 460029718920068707),(pn 163361 214880667614250112),0x605dd83455128be,(pn 944763 256332408675238264),(pn 1013549 102370269147758619),(pn 505408 646556326750023939),(pn 333987 686564780340023696),(pn 175037 443849510699152343),(pn 675356 278494566961887271),(pn 1205687 550227622025496624),(pn 804426 234459546665146752),(pn 612393 872712262744559464),(pn 1037092 750589357285182749),(pn 358977 747831076892606570),(pn 805755 768637384345770304),(pn 90075 544163821095520128),(pn 913282 162887618122013552),(pn 19404 826357534074735942),(pn 528921 115217465401933905),(pn 90020 966202887327117923),(pn 631336 506446601611680800)],#[0x28ac856ec127b06154,(pn 75561 737180482371158328),(pn 489361 272887553426259968),(pn 332926 837117392458353414),(pn 158439 142618041996810416),(pn 260456 497800629190691329),(pn 127515 712482902641353563),(pn 1053687 650186292906428461),(pn 185352 884453709935042432),(pn 624348 499951817370411873),(pn 189903 465633269456046798),(pn 776875 584897099157733376),0x3063180124e03,(pn 88249 223824959397216256),(pn 438620 415191382755409344),(pn 157474 954591556544628437),(pn 1196240 145510245546983424),(pn 153855 737874191609039906),(pn 23842 427231147903074178),0x1511111959d011be,(pn 283603 125693320812430460),(pn 6017 591820717857452046),(pn 88929 809881412667310080),(pn 38175 605061066817050592),(pn 605362 478681365596340235),(pn 500666 893230016856097840),(pn 409390 437703691087376423),(pn 203947 202866640947745411),0xd64636ec002fc1fd10,(pn 377995 620700263806422355),0x8169c0886e0fb64836,(pn 303118 14674977106018304)],#[0x483bac0182e024d80,0x502e2c040f80cac0,(pn 132521 338031028536479572),(pn 306301 146514039386603660),(pn 1171146 888598775936390731),0xc0e5101835531060,(pn 910261 20829133597456608),(pn 321422 938340531502581194),(pn 550747 540302944188559978),(pn 406456 376042865934322437),(pn 38763 532827709700996272),0xe1d420f802330,(pn 576142 466103957055734755),(pn 422139 114943266116872237),(pn 237141 145415834698244233),(pn 80763 309225301243930520),(pn 1059083 575262821980314979),(pn 566683 987081669132441741),(pn 1171146 890022619328374084),(pn 51882 160336325794857104),(pn 341894 275886230538289188),(pn 547988 673612480698781302),(pn 1114514 410667890052202644),(pn 442870 748607011185989126),(pn 312774 381195499801769344),(pn 155799 190174269992616660),(pn 47478 965347551560663928),(pn 1090913 549022216817672192),(pn 175281 599447736508928832),(pn 540661 394268731247020546),(pn 388242 714786214295769478),(pn 118375 17735162358207095)],#[(pn 164862 30927690117785649),(pn 659175 978278203126130947),(pn 15648 639929699560093393),(pn 909308 695783068450955492),(pn 413833 608031374050492881),(pn 166924 977530741421700096),(pn 638423 591337350769484417),(pn 687812 327731617838700172),(pn 510275 132613206343699128),(pn 811154 801862208244567190),(pn 115772 577440213834053126),(pn 646489 252467401776535912),(pn 1058368 106177093504930078),0xe7610cd2c818ac05fe,(pn 708964 651882023158546432),(pn 414614 742547804046903586),(pn 174734 775389306155661536),0x50628c8c014f6899ec,(pn 1119276 93703127466246144),(pn 276558 322130490207258676),(pn 100982 142656876847750203),(pn 606848 318073876951092987),(pn 199179 584288668880475721),(pn 927980 530446767595716608),(pn 280980 809990072621891585),(pn 327365 431652988116628808),(pn 24007 285495878677196188),(pn 189102 86373467514472121),(pn 648145 988724160574783488),(pn 377716 141065220316502017),(pn 311431 887223102278637376),(pn 463559 836204410178921422)],#[(pn 954171 186328564818780180),(pn 135768 481134209006198916),(pn 229034 964064545374471955),(pn 320469 398209938742879217),(pn 680632 832484668711607321),(pn 1152279 957941806089077472),(pn 118360 57393594521532824),(pn 147131 599783353137826434),(pn 621288 801720937382810818),(pn 236684 986430946271646319),(pn 1175891 520182806426943488),(pn 502196 759239661346525405),(pn 142928 867810671976102336),(pn 385448 183530542162516168),(pn 171193 907586045953090026),(pn 26585 964727320332700196),(pn 512157 97680960245299234),(pn 63097 982297511236206784),(pn 457832 698713174877299988),(pn 106333 797311927777960082),(pn 730200 663096555828281344),(pn 480074 747168681116010247),(pn 167775 752041853664425536),0x3c0c83015ec,(pn 996474 535531543478665216),(pn 1034198 260890173869664950),(pn 94760 993971722029893251),(pn 606247 933439486757732777),(pn 264789 784818396129728952),(pn 533937 525940631740875226),(pn 871279 570597486820076686),0x22b9220120cf980],#[(pn 928323 832001966905506496),(pn 566791 813334501883249170),(pn 755740 627267537789329578),(pn 309040 530641260063491595),0xa4502b7aa8a611eac0,(pn 1058357 162603845910536460),(pn 69177 20172417116348661),(pn 828270 392244152654233600),(pn 325032 577334224138536193),0x881d000007014b94,(pn 755974 522315275480597968),(pn 1105165 45927834085171688),(pn 878104 487468884973764665),(pn 191606 535466938880165138),0xe01fc00003d4c258,(pn 420777 514995956775656960),(pn 99235 772954059965350270),(pn 789967 715599755067272214),(pn 324129 544567373204292160),(pn 6194 804266836875547372),(pn 1024898 2770582542749006),(pn 222248 906157104035954925),(pn 162416 577559098593974882),(pn 479744 479185485085132482),(pn 908064 400409455495636112),(pn 1086287 253326798392279221),(pn 754993 736779013822115974),(pn 298100 543644186414430016),0x580b9bc827e02bff0,(pn 229158 716540596100042207),(pn 363664 295844061270573897),(pn 993524 993964339060587039)],#[(pn 283858 609838341784743576),(pn 756895 352368892883275568),(pn 304824 375763342278524931),(pn 486472 441284562762795115),(pn 84563 361871827756314631),(pn 45766 649656148117184770),0xe5a800582505c423d0,(pn 151707 428399428981629616),(pn 887828 997550270263590912),(pn 485666 96399771639598596),(pn 179556 103530759661289664),(pn 86788 761669689668553653),(pn 360119 201628150772531200),(pn 501755 171194530738151497),(pn 541116 979624839014988081),(pn 174015 128254790607452960),(pn 907834 316593145801867270),(pn 373113 906691535221981608),(pn 36309 562128497680287751),(pn 765023 627462422951023620),0xda100cdc0248000018,(pn 309537 20417175688844393),(pn 621028 425003492452876788),(pn 1058847 202550621190705184),(pn 25424 268457051343591872),(pn 911077 916503249705370444),(pn 1154737 541303685669192635),0xc0feb910e950f04c61,(pn 48719 713620875696513024),(pn 47749 510832183881141281),(pn 227398 372984856561984084),(pn 1152495 824644672032809818)],#[(pn 74984 598309685811228712),0x1681050029a807f003,(pn 35233 281187479226947840),(pn 304535 716752753489346575),(pn 363775 566965703071236096),(pn 505721 497843537030590502),(pn 42706 600569418155127682),(pn 195936 716361991899853553),(pn 531548 633444045819743782),(pn 1097957 481829146440679737),(pn 1183250 556918464873272323),(pn 619183 660437385767289664),(pn 609889 719205608953510340),(pn 245960 995908522715643907),(pn 170005 227219564365360225),(pn 535870 576876116780236417),(pn 63324 264728239343141312),(pn 606697 561589414546671370),(pn 850245 796669376103334077),(pn 734330 550712055925825668),(pn 140490 852451690578342147),(pn 18372 957123864375670817),(pn 380187 324902758721010318),(pn 208448 640378654132634350),(pn 1122747 369658550895697967),(pn 744271 32423818646038018),(pn 20173 854916074476271723),(pn 234065 147649378429442337),(pn 1088532 996203731541557248),(pn 418096 401601395531326464),(pn 935720 349619561087189121),(pn 608789 288171693432133804)],#[0x22908f2484da40d67,0x18095]]
set_option maxRecDepth 16000 in
def g235D8 := limbs80 #[#[(pn 1008301 386338461426225680),(pn 721379 199466664665563659),(pn 624839 615560423941873847),(pn 628290 737200366549797845),(pn 79087 569237852852108184),(pn 74976 868059176202139020),(pn 1202064 860271950381893649),(pn 1082622 187516491521655056),(pn 1022706 799936141046059279),(pn 703941 577881661997912255),(pn 156131 837298160029469685),(pn 79087 560232818256707148),(pn 56476 8732342556030346),(pn 903609 294246004612094305),(pn 1101512 806303508240634912),(pn 421804 113991317929349647),(pn 633405 730825109736071359),(pn 160781 68718370925448181),(pn 381319 7250848285769561),(pn 65915 499508662994204040),(pn 903602 592898577460090005),(pn 1159475 917220547980003920),(pn 1003522 474258389947430155),(pn 609498 858766812603748607),(pn 80574 585780594640228340),(pn 80277 64477266936922064),(pn 75281 815867733843113161),(pn 1204582 840860311205925009),(pn 1196106 557344375463299344),(pn 400535 305174341360587023),(pn 703946 153679638204584191),(pn 458363 923831937642336249)],#[(pn 80277 105009663734251476),(pn 75360 863048704029881678),(pn 1208118 923168390068557089),(pn 1158181 204520912429599776),(pn 662645 90376344921182735),(pn 326451 981548970366542079),(pn 387528 444339410896556025),(pn 155834 982527851967872920),(pn 75360 2860919399904661),(pn 1208125 840697443479442530),(pn 1158494 799170302930931232),(pn 700479 362612466858402319),(pn 629568 881297364164628735),(pn 703926 981855955148673017),(pn 382499 621393944485625748),(pn 207862 524189883333867913),(pn 141812 242219729285035649),(pn 619881 369351348316809217),(pn 215188 117998700923982144),(pn 675380 481616552613447172),(pn 928058 241437417936540145),(pn 81936 581058613751275670),(pn 870753 409303059462726700),(pn 732489 140851686796009356),(pn 9590 522852846121284883),(pn 338870 422468363631534281),(pn 93794 511733666123286817),(pn 1007970 75012374167917188),(pn 1121604 395294015547144880),(pn 398626 302845623088855344),(pn 733674 777348572882251917),(pn 1175126 33330888535995739)],#[(pn 315034 751895719850729366),(pn 235446 12264509330331755),(pn 702399 382773733895251523),(pn 166519 479416222802729881),(pn 1139685 294052437322970089),(pn 10699 450825441298964890),(pn 604815 713129193360331912),(pn 643643 803792226268520576),(pn 361272 907430482608676873),(pn 389674 75494113379155978),(pn 944662 664248424527037440),(pn 161170 356255313340924068),(pn 686221 493329970057005313),(pn 756760 392532677726775296),(pn 642436 149758567293404288),(pn 350641 782285702189892196),(pn 647886 735152636428898560),(pn 624681 123701497706914836),(pn 623436 863445142125682770),(pn 151579 275153876336574721),(pn 684761 772005894149735953),(pn 624681 123406828594860052),(pn 684749 233669254762731601),(pn 20075 868041308732469761),(pn 685056 914849557079476608),(pn 775797 570350479155924116),(pn 330613 252645506288731200),(pn 76371 989568095462097572),(pn 609789 590717942393309457),(pn 625760 832289161523759636),(pn 604611 71851303553733768),(pn 116456 647417017766847010)],#[(pn 644921 884282118448908945),(pn 12122 537320602824772168),(pn 66200 257579182537093202),(pn 661512 97134007408537673),(pn 799446 223234674509615384),(pn 21445 821952688048588928),(pn 350644 405913960145637956),(pn 492463 945959287357472780),(pn 390224 750335243500790336),(pn 634209 503239682221181137),(pn 399948 691205332843152197),(pn 988178 972461480569807940),(pn 350495 389466990340044904),(pn 324109 946415835624087698),(pn 8306 261587101674185792),(pn 85634 429360964198039729),(pn 392654 89355445404209808),(pn 390260 476316314814650952),(pn 161897 311468788885579904),(pn 609485 658825231515554497),(pn 40824 962160100221667908),(pn 170919 500899365889276041),(pn 456304 611542203900682405),(pn 7753 39224149055316001),(pn 161672 201254731678580913),(pn 95121 973689376913232530),(pn 389948 183158562151800884),(pn 607212 83444273057136817),(pn 550834 191816746901492162),(pn 327181 695260148602718792),(pn 161766 750713591483097668),(pn 95208 873825572986884261)],#[(pn 345417 744583054563283236),(pn 151879 574067748788007624),(pn 189656 777903197760594213),(pn 87679 699587795365532856),(pn 161192 417136964010786921),(pn 97482 265496742999380626),(pn 917399 962037734569577994),(pn 170595 581535070550528209),(pn 321218 380983982840170634),(pn 123411 672726991625552035),(pn 194231 686645225896628770),(pn 345048 370393374917665860),(pn 624090 409118479168573441),(pn 645276 947083508079412496),0x840120a44a8c5508]]
set_option maxRecDepth 16000 in
def g235H8 := limbs80 #[#[(pn 35445 490795227213988864),(pn 19922 483670023513575440),(pn 4797 163391491542155776),(pn 383113 762339433760179009),(pn 657958 537480634133122572),(pn 78510 244623670678913024),(pn 87438 143616428347229240),(pn 604472 351604725522779793),(pn 40288 842052162138411024),(pn 7084 994271477212708870),(pn 302535 952305989782867968),(pn 37929 966991568865199632),0x8703830625c0406040,(pn 113927 114065112977263744),(pn 906694 661386559406768385),(pn 56688 88898158561607729),(pn 66223 822704963947240724),(pn 343008 95042119181799682),(pn 23872 687713769379659776),(pn 682460 539856241299571009),(pn 10638 83393327638665224),(pn 304638 860290152395507200),(pn 5755 393869627951939808),(pn 33056 565582603860773888),(pn 683279 308306945403834432),(pn 23649 694234286717862448),(pn 769372 345250668486861184),(pn 95277 528527218531117136),(pn 604684 348441642656776201),(pn 99851 108848655623268802),(pn 302252 359981114532825420),0x30320e89027],#[(pn 866565 778822145833699112),(pn 186819 584344520097013252),(pn 350682 747484713015836694),(pn 864715 103442772273263137),(pn 239318 834240270886777443),(pn 210145 308487699835912192),(pn 1058271 260784716501315905),(pn 477038 91295300556657425),(pn 176648 362980911814508803),(pn 1027141 569829704620068267),(pn 18391 803118410981410324),(pn 105415 360698073328148361),(pn 311236 636545771142660652),(pn 114525 759230881535390280),(pn 479025 473444454609315024),(pn 156898 430367820503357664),(pn 4877 364987094265692486),(pn 633484 351032747839647744),(pn 911515 936911121260220220),(pn 508779 715185982013226007),0x3b51a0000505b30,0x438a1690000,(pn 438442 213143928624958080),(pn 746133 906694922069082112),0x28798000068,(pn 151115 727451828646838272),(pn 171552 484229325924398356),(pn 17423 670353903239172342),(pn 27190 630243137165983744),(pn 49638 999387235155036758),(pn 210625 172097703014760448),0x22cce11202],#[0x16163800000000,(pn 771645 751358424582091264),0xc14b00000000000000,0xe0010000020b2800,(pn 604462 909807314587353088),0x30885eecc9208e3a03,(pn 201076 609660984418631696),(pn 396384 724275180855115950),(pn 227551 175553449292267320),0xd0426610438283a04c,(pn 912624 992961598761260453),(pn 1020031 182857864266449070),(pn 696784 316598548585575938),(pn 831208 198460794399419951),(pn 407620 121103861032811537),(pn 151115 800662399956616376),(pn 362921 483991254738251944),(pn 604463 779552019324404924),(pn 316477 897736271242952888),0x5f8003c80aa7a03b61,(pn 703641 579394488077464736),(pn 9290 351814262464185602),0x1058a09b704bf021d2,0x140a72a3ec075,(pn 1057810 561146291217945056),0x16003892e8000018d3,(pn 377993 681055914156689152),(pn 315708 942932973907599480),0x404ff9858e0,(pn 438603 849620224968803268),0x16068382fa0000692,(pn 793357 569122411100244312)],#[0x383be44bbc85a2216,(pn 503212 299189840321202752),0x683496055c8ad,(pn 12526 962633527943836544),(pn 88249 765254281063106609),(pn 458669 68020751239515170),(pn 217321 648150840585748481),(pn 612284 329294567437240068),0x30a00004,(pn 262238 914103975732051968),(pn 982273 821749321556043452),0x822180000816a0832,(pn 453845 244448912204462592),0x1840264b4108ec0000,(pn 153497 670110566706851328),(pn 657123 590331737101041664),(pn 620177 259171748395301011),(pn 113336 906277885180938129),(pn 377051 448866624086870039),(pn 106289 887801364658598538),(pn 402581 744780346734432280),(pn 870375 612437198918385704),0x614880000c0e5,0x3a4e20000084da00,(pn 350214 516992298927031366),(pn 872457 207710166953230598),(pn 118167 969038738402317118),(pn 634217 550261339121786387),(pn 19896 148147675367754682),(pn 145212 769348248639307776),(pn 604465 76851602799652162),(pn 783912 844688674416321585)],#[0x7044a000010528a0,(pn 436830 242062502186976570),(pn 243921 451979373747201299),0x401ee800000005,0x21052203e685b8000,(pn 1166093 960237591199481856),(pn 1044823 586169753392121950),(pn 80447 883571056605879576),(pn 1103561 471211874247885158),(pn 198686 502523823292199808),(pn 251478 711857926665999335),(pn 281804 53338706712933636),(pn 35475 196808815409366847),0x212bb4113921ae000,(pn 604498 696576733883673536),0x168e7000016184802e,(pn 420378 239009748544389120),(pn 391956 418078180552736768),(pn 910660 414704555770511461),0x2c5a240c4e2886,0x12025205088d00800,(pn 784521 866941282633383936),0x3404c000000000a02,(pn 28653 558153993967894528),0x818a000050a2,0x9082cc011900,0x184c4a01b725e64222,(pn 458223 473710844862511616),(pn 938006 920142671360473252),0x1815080001605a313,(pn 12176 203665521596846272),(pn 706355 922438930522480640)],#[(pn 23300 724354214459867160),0x0,(pn 907328 471538505646866432),0x837c418f,0x28b5200000000000,0x78424000040496,(pn 102248 89585043037644800),(pn 547842 241929911320727826),(pn 460034 541067240896225299),(pn 38208 687080321538081434),(pn 37558 313479629738868736),(pn 909170 413687132420927200),0x621b14016800008411,(pn 822632 551998145729649664),(pn 312932 338832458125485480),(pn 607783 323784836945828171),(pn 491126 123477955255601862),(pn 64877 474340628334741009),(pn 183597 561463247434556216),(pn 154527 129860172264839840),(pn 1138138 745076981033861160),(pn 200700 581730388979376529),(pn 609989 605672839358185582),(pn 670013 414873241479021852),(pn 26009 909143930804876673),(pn 557337 784038081920237568),(pn 112700 582202613494892056),(pn 313064 53787327849299976),(pn 276641 390615781609701425),0x16021c1593c0e390,0x484a384dbc13c40027,(pn 765472 441700729411978240)],#[(pn 693167 357306275692159445),0x10940b0628612d290,(pn 604462 955151251492834320),0xa1700863b60b,(pn 576454 411235152889396736),(pn 744621 503801097704235047),(pn 685872 430144474845282376),(pn 604316 738390973481296159),(pn 456558 699999639571149921),(pn 369021 477345875562267121),(pn 25274 404581404929723144),(pn 377789 321210641905752196),(pn 358616 927536402131887634),(pn 812296 182941865590938658),0x212100000440c980e,(pn 836962 670005410538463744),0x4048c02be80000e07e,(pn 5498 872134440049204224),(pn 268205 318567104457310471),0x214d00001401ba80,(pn 897276 331660358663012352),(pn 842149 243554911655827107),(pn 472282 622737857907340536),0x53a0ae0dfd805,(pn 341524 758543415006729344),(pn 196131 999102514101485568),(pn 1058789 500408438301131136),(pn 1110477 571428451808412114),(pn 85784 362890771117397381),(pn 1133368 91353083894568667),(pn 532889 542806790693083693),(pn 144088 528239685279955858)],#[0x1aea14824c00000000,(pn 302261 430865535045280896),(pn 690873 104910417909514240),(pn 604536 696814473731637633),0xc9e607ac01be,0x12933088580000000,(pn 340010 414065883232382968),(pn 211196 969369436040715264),(pn 604462 909807314591035137),0x429ff60430856,(pn 529196 602207563556061184),(pn 794835 115416012736954368),(pn 685767 533255755588400672),(pn 8352 362463400678433695),(pn 778673 960936400106932224),(pn 28935 385209039190903912),0x6b202000000000000,0x1801d06ec000080,(pn 145508 919621331336626176),(pn 604463 91635227543470140),0x480c141534a317a0e0,(pn 520333 82963050305423872),0xa0a6b3b8f437c00001,(pn 10832 942077390853505024),(pn 87527 828266558407446860),(pn 53256 143366792930256913),(pn 387405 987893132204226162),0x615b503b741867104,(pn 270069 556611144690434048),(pn 14464 523365447199350800),0xe638384203319857a1,0x53e00001a37be01a2],#[(pn 692564 559575975353159680),(pn 302231 454903657294989572),(pn 82788 987685603358693896),(pn 104034 530274143341914398),(pn 278067 72494544957964288),(pn 265413 341312974347349552),(pn 885170 406350194083889152),(pn 909498 997768890821378208),(pn 1204327 554332162322074823),0x14883b80d80000483,(pn 868915 523317872868720640),(pn 668335 25574811671047281),(pn 604463 379881520810426382),(pn 6531 831472466816182274),(pn 604462 909812266236706576),0x58088000000001803d,(pn 944694 657509718925246464),(pn 236118 358517926596706304),(pn 614746 989754621190209540),(pn 191860 982230951149969960),0x7213400005091f471,(pn 302231 454904619657912576),(pn 435638 308753635982606387),(pn 988247 420262184641007544),(pn 558128 959818095868829867),(pn 618832 923440734395967552),(pn 5906 514748679211388185),(pn 11197 210957366268264448),(pn 19248 844223556878336006),0x849f8835580990b0,(pn 302231 719534115872709184),(pn 321757 638805260062449722)],#[(pn 352122 714624697162756593),(pn 539534 450453447475890177),(pn 621063 266088274776091075),(pn 4737 928970715702170371),0x6cbc800012410000,(pn 642241 841670690885861376),(pn 259887 354702823853918338),(pn 491289 469045810858034018),(pn 320421 224316063470078909),(pn 604464 255547506111345417),0x71365c03ce21d3e043,(pn 805145 38611897737448960),(pn 294634 157081839667773440),0x655680001e083000,(pn 11830 425016764781465168),(pn 95775 495230702005673984),(pn 453347 728111276528783088),(pn 227559 296102066402963483),(pn 604464 138902137886212184),(pn 327190 440067352413923338),(pn 460532 189203538830046381),0x6f7811c0000401c1,0x0,(pn 33076 538070795644835720),(pn 63751 947802989735968768),(pn 604463 235725140392286370),(pn 381998 665445515735839307),(pn 604463 519464521988056056),(pn 172366 376624744527470609),0xee2a2403fc1,(pn 991107 573272513184008298),(pn 759267 986179806554227204)],#[(pn 23709 470511444224640259),0xac1a000038aee000,(pn 1088689 365282950868062592),(pn 1057739 556785440425046109),(pn 604462 909815576124719224),(pn 386813 55102144313623703),(pn 457119 541525527641884903),(pn 8291 172019162488742351),(pn 4738 558005846809081266),(pn 23967 85492645728907111),(pn 306087 53572096972161024),(pn 755578 817564071867730478),(pn 227964 903092407502121046),(pn 832115 622114915822780001),(pn 887067 445617860795752539),(pn 759451 939075175232125120),(pn 140549 308365617511497748),(pn 4798 705866848235161474),(pn 338323 257719094480476340),(pn 212977 286755561941449220),(pn 104296 739034014024215164),(pn 370152 573614780160573440),0x601ae000018,0x0,(pn 1061289 43780475906562560),(pn 1107712 352327139975495680),0x43088c000000000491,(pn 4768 564612013537235207),0x8818244f6e10e8000,(pn 321443 455403294540973194),(pn 834678 277272577973399641),0x1496d70e08e0fd79],#[0x50310a146800008872,(pn 308568 492443211185271808),(pn 538360 779376073122152635),(pn 18460 761193462489941636),(pn 340010 386766650411320921),(pn 69931 839262839784178185),(pn 615174 884387274688036882),(pn 141598 813888295191483314),(pn 340694 792135693425925784),(pn 483771 862891255446269484),(pn 24697 382028183258507569),(pn 881904 541601949833101735),(pn 29235 816209283159483649),(pn 1095589 24026248312007647),(pn 554213 991235399627992239),(pn 255827 878935344621869194),(pn 213134 106070356071119122),(pn 604463 778391894430641553),0x20fe00001c43d,(pn 211813 587294680540268544),(pn 242624 591419640449073153),(pn 172636 226527156654392368),(pn 205472 697818490263085961),(pn 82061 780799414099661443),(pn 699211 225552196307405434),(pn 139900 108326783941914677),0x2c2a0a2da4ae005398,(pn 229625 604493470020091947),(pn 157830 342294659018911521),(pn 1105033 756991496980464189),(pn 25947 666723067928773155),(pn 33168 122935714916470175)],#[0x18c1d8820cc504415,(pn 142075 382367935233941728),0x88e60000,(pn 1021473 803698911345942144),(pn 235301 390894219911004341),(pn 759519 479407452768044384),(pn 299304 619570853084299310),(pn 208300 634080328593360516),(pn 21615 648012973902398633),(pn 34532 305084264886820864),(pn 755578 712509588252404580),(pn 832133 227698537477941346),(pn 265590 336081268498839104),(pn 916730 345456862850326904),0x1b8ae81359849166,(pn 7090 296727462417006592),(pn 11478 558135247854280704),(pn 1090886 689554031922703534),0xd713b04181c0372482,(pn 539535 460518152158851700),(pn 95812 975595313709123586),0x686cc8bb062bff8,(pn 578946 249166646981795917),(pn 793560 483322341483645256),(pn 137554 151130638846788684),(pn 179776 116264944909751349),(pn 24260 955140688685303370),(pn 16768 541848865702659233),(pn 604463 342957622897185202),(pn 34238 124009161159102751),0xc61c00000000070,0x2890da88218cbf6160],#[(pn 907404 592011317371717632),0x2a038000000001,(pn 625499 200445076663056384),(pn 394525 956106386533161042),(pn 775353 827818186630763533),(pn 936480 704496204485737128),(pn 188047 825668529603115012),(pn 604464 642025842848924674),(pn 56966 424063566628462616),(pn 607377 495380047815534753),(pn 923239 76532500333854721),(pn 692712 133528923314061586),0x793b6e4d11,(pn 72606 384674122008854528),(pn 151523 261675156543635472),(pn 95408 945428976410009666),(pn 1143049 903903190945425138),(pn 326287 270183672409120924),(pn 1106311 461806857385602306),(pn 289248 455400628772929536),(pn 14430 327002970233767213),(pn 23616 30078817401704538),(pn 668168 837293263865937920),(pn 1136385 727927023273251338),(pn 305114 636728547723872308),(pn 542049 676569302859584480),(pn 146314 366226938165895337),(pn 628850 824468916461371649),0xe154702036ad100000,(pn 8041 852270667318488834),(pn 1041922 689714339179795750),(pn 65006 931674298308367896)],#[(pn 106635 693228977056626834),(pn 373178 424281530665140224),(pn 604464 828645465491905288),(pn 1129090 456677781723095137),0x19ba86558142c0,(pn 510015 580149921683079168),(pn 731625 577940118120689793),(pn 401747 991292492822609924),0x5056745670000102b,(pn 966155 290436361184128448),0x38112216b404a,(pn 274140 959222706603114624),(pn 1118631 238369966406500352),(pn 627376 653633832364550692),(pn 643578 260181155458548902),(pn 6198 106044219906151937),0x15ac245d81a400003,0x1bb6e000000000000,(pn 96969 779202349761837568),(pn 788746 596924219860942848),(pn 38271 952626279040292600),0x1250292846c00b,(pn 487300 853627899783507456),(pn 6032 625744101356601344),(pn 115039 320207425542291456),0xcedce,(pn 68345 632123153853448192),0x8437e]]
def g235D9 := limbs80 #[#[(pn 991989 877765685351939088),(pn 764992 313024165978293279),(pn 119544 861190595102639102),(pn 341504 791760594807002843),(pn 610531 891163108185736199),(pn 382567 385794263009005616),(pn 344733 407468527783547168),(pn 916233 926878476782022785),(pn 170007 805684414880826432),(pn 76452 602960766758322453)]]
set_option maxRecDepth 16000 in
def g235H9 := limbs80 #[#[(pn 458106 516636309710209035),(pn 415569 448450029760033345),(pn 304889 516602958549124126),(pn 418531 403158351249417504),(pn 4722 654786638206468608),(pn 983017 842909443036095491),(pn 175117 689708956742079008),0x2,(pn 7729 552815343561213792),(pn 174137 268286219552183633),0x1054f04110840000a,(pn 82217 731405210049384576),(pn 552853 994432453570199557),(pn 172606 467462910445617166),(pn 173384 843162482399073775),(pn 22136 93336704356059080),(pn 15463 492010026781900814),0x60481186613b7,(pn 410845 884009659133591552),(pn 81442 899228461786731674),(pn 33206 820388268526171150),(pn 397564 231662946631824498),(pn 553107 176558650074730675),(pn 13061 907662661986811914),0xf5781187f4053,(pn 22882 389733205907341312),(pn 556058 653357935165732035),0x3013f8441801c00005,0x4071000082417483b,0x8184000040520,(pn 481128 461115956768015344),0xb2462450903502176],#[0xb0590000d67000000,0x808600000,(pn 567663 384762539212537856),(pn 23482 852981243129234503),(pn 28629 346802435986035563),(pn 641614 823508599855662558),(pn 85002 596980756453262299),0x711a00005021c404d,0x0,0x201d725a0000220d0,(pn 14757 395583036741910528),(pn 188236 730153284643530300),(pn 6274 315078559010996935),(pn 332005 700650779710324742),(pn 332900 876327087461367809),0x19c033e51a46787,0x13a0000801600000,(pn 175502 578281593372025216),(pn 638700 66808119515291917),(pn 708650 259947214583365638),(pn 405828 369621663123186780),(pn 563880 284514397334798338),0x50000d07b0000504cf,(pn 631161 621996292294447760),(pn 12841 762735578434504785),(pn 311253 208108427512971292),(pn 21822 956768714117612318),(pn 31176 405831489694147987),(pn 551059 744189078968288905),0x80003451405b11676,(pn 31285 677949011399540736),0xc429000051858],#[(pn 12328 734584316546252800),(pn 15983 369653130065084427),(pn 10920 472569804520952733),(pn 326433 584835464308614725),0x30060000a671b135f,0x90400000000000000,0x365f0000a0580,(pn 552516 878495748490002432),(pn 397399 933343207977522316),0x6067203cb046226c5,(pn 157092 989320317538140160),(pn 19722 164984797731561774),(pn 34036 883128859958904265),0xd44f00007,(pn 91979 479511816488552272),(pn 13300 111484343841784040),(pn 6899 220232909000738823),(pn 19905 469851236109910025),0x42a0000574e2081b,(pn 183361 995902202442491200),(pn 156816 356838556457436654),0x530000702700009,0x5359e050000016790,0x7439000000000,(pn 182401 406394042643644416),0x917c606d00000000c,0xa45c95655411105f0,(pn 551631 436188807090360816),(pn 172071 232947920526311688),(pn 156133 243830719940132867),(pn 81774 435927075688711602),0x807f0000e055017ee],#[(pn 313854 184789831530792816),(pn 8006 436367196069234374),0xb]]
def g235D10 (j : Nat) := if j=0 then 0x3f else 0
def g235H10 := limbs80 #[#[(pn 800481 549175421206659168),0x7a41aa798233dc971,(pn 923447 918765544329324544),(pn 151115 728160056914143280),0x5440000006b491,0x2b8883800000000501,0x18a092a4e3973852a8,(pn 302419 669339284361778304),(pn 769941 303815300486110611),(pn 628271 970912216100241413),(pn 510846 431956596164822250),0x3a8b00000000641000,0x0,(pn 43792 748349560035737600),(pn 167644 420676640202293248),0x731799092a]]
def g235L : Nat → Packing
  | 4 => (2,6,5,0,0,3,0,g235D4)
  | 5 => (194,5,5,0,0,11,0,g235D5)
  | 6 => (1106,4,5,0,0,14,0,g235D6)
  | 7 => (807,3,5,0,0,15,0,g235D7)
  | 8 => (136,2,5,0,0,13,0,g235D8)
  | 9 => (10,1,5,0,0,9,0,g235D9)
  | 10 => (1,0,5,0,0,0,0,g235D10)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 3 0 5 1 0 g235H5
  | 6 => lookupWord 84 419 8 16 8 4 g235H6
  | 7 => lookupWord 480 2203 9 19 11 4 g235H7
  | 8 => lookupWord 361 1973 7 18 10 4 g235H8
  | 9 => lookupWord 76 457 7 16 8 4 g235H9
  | 10 => lookupWord 15 97 5 12 4 4 g235H10
  | _ => fun _ => none
def g235 : Forest := ⟨235,10,fun i => g235Y[i]?.getD (0,0),g235C,g235A,g235L,g235I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P4_0 : block g235 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B4 : block g235 4 0 2=true := g235P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_0 : block g235 5 0 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_96 : block g235 5 96 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_192 : block g235 5 192 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B5 : block g235 5 0 194=true := (@block_merge g235 5 0 96 98 g235P5_0 (@block_merge g235 5 96 96 2 g235P5_96 g235P5_192))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_0 : block g235 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_2 : block g235 6 2 52=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_54 : block g235 6 54 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_150 : block g235 6 150 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_246 : block g235 6 246 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_342 : block g235 6 342 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_438 : block g235 6 438 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_534 : block g235 6 534 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_630 : block g235 6 630 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_726 : block g235 6 726 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_822 : block g235 6 822 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_918 : block g235 6 918 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_1014 : block g235 6 1014 92=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B6 : block g235 6 0 1106=true := (@block_merge g235 6 0 438 668 (@block_merge g235 6 0 150 288 (@block_merge g235 6 0 2 148 g235P6_0 (@block_merge g235 6 2 52 96 g235P6_2 g235P6_54)) (@block_merge g235 6 150 96 192 g235P6_150 (@block_merge g235 6 246 96 96 g235P6_246 g235P6_342))) (@block_merge g235 6 438 288 380 (@block_merge g235 6 438 96 192 g235P6_438 (@block_merge g235 6 534 96 96 g235P6_534 g235P6_630)) (@block_merge g235 6 726 192 188 (@block_merge g235 6 726 96 96 g235P6_726 g235P6_822) (@block_merge g235 6 918 96 92 g235P6_918 g235P6_1014))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_0 : block g235 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_7 : block g235 7 7 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_103 : block g235 7 103 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_199 : block g235 7 199 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_295 : block g235 7 295 45=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_340 : block g235 7 340 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_436 : block g235 7 436 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_532 : block g235 7 532 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_628 : block g235 7 628 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_724 : block g235 7 724 83=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B7 : block g235 7 0 807=true := (@block_merge g235 7 0 340 467 (@block_merge g235 7 0 103 237 (@block_merge g235 7 0 7 96 g235P7_0 g235P7_7) (@block_merge g235 7 103 96 141 g235P7_103 (@block_merge g235 7 199 96 45 g235P7_199 g235P7_295))) (@block_merge g235 7 340 192 275 (@block_merge g235 7 340 96 96 g235P7_340 g235P7_436) (@block_merge g235 7 532 96 179 g235P7_532 (@block_merge g235 7 628 96 83 g235P7_628 g235P7_724))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_0 : block g235 8 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_13 : block g235 8 13 51=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_64 : block g235 8 64 72=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B8 : block g235 8 0 136=true := (@block_merge g235 8 0 13 123 g235P8_0 (@block_merge g235 8 13 51 72 g235P8_13 g235P8_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P9_0 : block g235 9 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B9 : block g235 9 0 10=true := g235P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P10_0 : block g235 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B10 : block g235 10 0 1=true := g235P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235T : checkedTables g235 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g235 0 0 0 = true)
  · exact (rfl : block g235 1 0 0 = true)
  · exact (rfl : block g235 2 0 0 = true)
  · exact (rfl : block g235 3 0 0 = true)
  · exact g235B4
  · exact g235B5
  · exact g235B6
  · exact g235B7
  · exact g235B8
  · exact g235B9
  · exact g235B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235G : graphValid g235 (boundsBefore K219) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low235 : Lower true (varsX 235) (graphGoal 235) 11 := lower_forest (g:=g235) (i:=0) (hints:=16777299) (before_sound K219 V219) g235G g235T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K235 := extendKnown K219 11 [(235,[]),(243,[67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V235 : Known true K235 := extend_ok (m:=235) V219 low235 (by decide +kernel)
def g251Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x433095a1cd00000000,0xff00000000ff00ffff])),(BitVec.ofNat 152 (word80 [0x410014a04d21212121,(pn 156449 223714834363785505)]))),((BitVec.ofNat 152 (word80 [0x40db1a310400000000,(pn 1204203 453413230211235840)])),(BitVec.ofNat 152 (word80 [0x409b18310007070707,(pn 33186 198969813349893895)]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x8c3a21c210000000ff,0xff000000ff00ff])),(BitVec.ofNat 152 (word80 [0x4322142100a0a0a0a,(pn 47408 855671161928419850)]))),((BitVec.ofNat 152 (word80 [0x598fc00baa0000ff00,0xff00000000ffff00])),(BitVec.ofNat 152 (word80 [0x889c009a214141414,(pn 94817 711342323856839700)]))),((BitVec.ofNat 152 (word80 [0xa2e48a4e1300ff0000,0xffff000000])),(BitVec.ofNat 152 (word80 [0xa264824e1258585858,(pn 417197 929906224970094680)]))),((BitVec.ofNat 152 (word80 [0x920562644eff000000,0xffffff0000000000])),(BitVec.ofNat 152 (word80 [0x920402044c60606060,(pn 455125 14443154512830560)]))),((BitVec.ofNat 152 (word80 [0x2400141c70ffffffff,(pn 1208907 372870555465154560)])),(BitVec.ofNat 152 (word80 [0x80808080,(pn 606833 352590872683774080)]))),(0x0,0x0)]
def g251C : List ColumnInfo := [(8,0,243,0,11),(16,0,235,0,11),(1,0,250,0,10),(2,0,249,0,10),(32,0,219,0,10),(64,0,187,0,10),(128,0,123,0,10),(3,0,248,0,8),(33,0,218,0,8),(65,0,186,0,8),(66,0,185,0,8),(96,0,155,0,8),(0,2,25,224,7),(0,32,88,131,7),(35,0,216,0,7),(98,0,153,0,7),(129,0,122,0,7),(130,0,121,0,7),(160,0,91,0,7),(192,0,59,0,7),(1,32,88,130,6),(2,32,88,129,6),(32,2,25,192,6),(64,2,25,160,6),(128,2,25,96,6),(128,32,88,3,6),(0,64,33,154,5),(67,0,184,0,5),(97,0,154,0,5),(129,32,88,2,5),(160,2,25,64,5),(161,0,90,0,5),(192,2,25,32,5),(194,0,57,0,5),(131,0,88,0,4),(131,32,88,0,4),(224,2,25,0,4)]
def g251A : List (List Nat) := [[],[67],[96,81],[96,81,67]]
def g251D8 := limbs80 #[#[(pn 803616 879301873789911312),(pn 159515 289105665802136266),(pn 460252 394332384855370402),(pn 473458 164834629935711998),(pn 890367 602948660870373655),(pn 200885 425739353891618989),(pn 431968 999496637324665539),(pn 613268 206672904998003393),(pn 638251 628377057461206609),(pn 239857 837025875604813653),(pn 956969 660861969780232700),(pn 573140 731965865489842350),(pn 421841 250451244775014835),(pn 1168537 541182949712348548),(pn 41185 532800312746140994),(pn 23305 549435804234673071),(pn 26366 475016000887778955),0xd9ec0b00b2aa9e3d9,(pn 167060 310241158480642081),(pn 230613 746249938252140575),(pn 411599 88126442091724039),(pn 909120 604870368261344101),(pn 585577 776356351399730951),(pn 18159 791628041467430128),(pn 524321 313914319050573760),(pn 334429 967180078686527660),(pn 549824 771581059832233483),(pn 78156 597333073240180227),(pn 448767 832751118282064398),(pn 665276 668123810340712884),(pn 13043 830455096739647252),(pn 1135655 513277489262655599)],#[(pn 293298 740889868165847874),(pn 638436 349251788030202232),(pn 341709 885336111150514353),(pn 1133675 871591401893396804),(pn 227873 345751249591278529),(pn 87084 826699218064347585),0x805207f07c0843091a,(pn 153860 36706416829987871),(pn 628539 676056417751467968),(pn 907940 87561432290297733),(pn 79699 180446923194372151),(pn 131081 412964814310851056),0x4cd]]
set_option maxRecDepth 16000 in
def g251D9 := limbs80 #[#[(pn 1112528 143440722300098832),(pn 1111347 552947019336505664),(pn 1075930 942645847377400161),(pn 849879 948206461615952225),(pn 849884 579032673782454612),(pn 1169197 676089913283789072),(pn 904783 199458729908322576),(pn 1055879 345259498971693328),(pn 1186886 969875122397479184),(pn 1054698 754764628871709968),(pn 1038171 610359410258694416),(pn 1019281 10646500567782672),(pn 755438 401096000145298704),(pn 755437 249300653677074704),(pn 1151488 806335513253740864),(pn 887074 329704328818151744),(pn 755437 249353292797284672),(pn 1131417 609389946608910672),(pn 755432 637684849376068944),(pn 1038133 20227824209216864),(pn 1188118 275493167749776736),(pn 1038191 210112949484343648),(pn 754847 527787208126058848),(pn 754846 375991345453847904),(pn 1038133 19103023814000993),(pn 1151507 253115476835680609),(pn 1151488 837882306861323617),(pn 887664 657061875147981140),(pn 1151521 107299897654482260),(pn 1187529 170871837134281044),(pn 1207013 519455368630360404),(pn 1189303 497905428875280704)],#[(pn 1207008 907839632513013056),(pn 1057073 796778455590076752),(pn 1057059 956108357128280400),(pn 1057059 959486125018812768),(pn 1208189 523121703245698400),(pn 615310 297885297052341600),(pn 463198 851690166205104240),(pn 986334 35049482329658443),(pn 67538 307266639607100957),(pn 220042 328329760169087178),(pn 1163610 760562706803616003),(pn 341379 305771970298486752),(pn 96967 694011558030862643),(pn 103203 616885090872113824),(pn 121161 451586642354129087),(pn 1083585 642316922755670326),(pn 112751 615436480086664814),(pn 531118 963209464686675164),(pn 283350 122860610956657601),(pn 104252 44383888530239864),(pn 614200 485825929144743020),(pn 343020 726790279770552347),(pn 571433 188220241914627015),(pn 142270 812749681221188608),(pn 1064039 920410620508110924),(pn 341051 334992365884550677),(pn 93301 344688283915402248),(pn 468740 430713225446857496),(pn 10559 644132937954691078),(pn 604722 32592666019552286),(pn 467227 781100954872318507),0x9118651b83c08383c7],#[(pn 619937 423105416526041313),(pn 80016 804534021546584123),(pn 222089 615272962316038264),(pn 57957 431593917284401354),(pn 283497 684157517340590151),(pn 170525 143495275710927224),(pn 164134 756256672240121936),(pn 888358 329843111452066272),(pn 66584 391331679735701896),(pn 531119 871809078311190555),(pn 851910 923631196733359523),(pn 66694 473560177026188289),(pn 96250 680444436423311890),(pn 759345 161868772329112032),(pn 909204 546417765681725672),(pn 1139299 474755744154131331),(pn 129934 264698486484108068),(pn 933873 444835276781022230),(pn 444179 302600352729260051),(pn 52199 809239910262730956),(pn 64396 464426577279332390),(pn 96673 656565129255393036),(pn 95106 935940262355040273),(pn 628258 90518942128039067),(pn 141675 332083768363060131),(pn 35432 17858880351610972),(pn 64365 452871800048087575),(pn 29699 402157696131008914),(pn 916445 705980428081956621),(pn 52140 734769260920572024),(pn 21285 327286710972123009),(pn 758244 698293174765732320)],#[(pn 906927 508750762310164712),(pn 384729 618079272708091779),(pn 155507 133475801563930382),(pn 670872 323907556240126305),(pn 1133695 530137968632072064),(pn 247002 984081400971463136),(pn 147012 53066715171508625),(pn 167741 559395340495290426),(pn 57868 43182301119758348),(pn 20108 302982283669702178)]]
def g251H9 := limbs80 #[#[(pn 37880 773019172242276933),(pn 43763 765850532623679505),(pn 181227 991110682629116133),0x80a,(pn 8306 811545542260887040),0x0,(pn 695813 891373484736839680),0x61a003c568b]]
def g251D10 := limbs80 #[#[(pn 703711 265452164684006740),(pn 765650 368209533425191039),(pn 305767 377485417400253930),(pn 584803 653687976151475585),(pn 1113051 316783618534861984),(pn 384300 418772848664991791),(pn 832906 759464140904603385),(pn 528530 527859368873688810),(pn 1177370 499802967270453336),(pn 1108296 522392707815058494),(pn 322263 156047622431919102),(pn 150922 419726140075146597),(pn 1184920 876951225623296172),(pn 554149 409614259960944159),(pn 599851 243214096952199165),(pn 5479 899233429566851488),(pn 149379 75331380052323093),(pn 808285 773853163920720401),(pn 620054 93364012104363170),(pn 917984 294153975167683382),(pn 255266 78507413685141986),(pn 1057940 193134076206554642),(pn 267567 156249933543285600),(pn 133336 682007734754263426),(pn 1061942 671764272396338048),(pn 41767 464304060935152482),(pn 604983 180851311815997602),(pn 75020 665362936645324163),(pn 41354 733673343980406435),(pn 132975 120687020831164642),(pn 912060 124463117296173088),(pn 533346 728030874068206375)],#[(pn 605055 234665848010313216),(pn 8324 607483821720996739),(pn 644567 140353854893324344),(pn 1057949 454790480975636624),(pn 1020782 289155475330122592),(pn 132974 545910754701242608),(pn 610972 307023151963013154),0x78c32118c8583801e3,(pn 658834 767974044565386766),(pn 987639 372143526169480230),(pn 66133 372790004946319361),(pn 281045 377284748110866550),(pn 673025 377514355794649482),(pn 455577 86257361693369097),(pn 620993 372864721053417608),0x262219]]
def g251H10 := limbs80 #[#[(pn 694558 524923686823145989),(pn 587425 53827088742618806),(pn 528911 411642379957985169),(pn 18889 467357307944846948),(pn 201886 717560967319953816),(pn 11960 178203138571436666),(pn 308874 552867137123672485),(pn 606999 946808407691213841),(pn 1143759 264718564590991632),(pn 1092109 543555535691860486),(pn 560512 612137552039986273),(pn 88557 542414646489120804),(pn 943018 561977432568742888),0x43a0000004083,(pn 512672 124691955413368832),(pn 741817 366823765599585795),(pn 449250 578059293358031330),(pn 250285 824036974849949992),0xc]]
def g251D11 := limbs80 #[#[(pn 382499 20938676362526036),(pn 519478 712712487641646077),(pn 113406 521664229952749980),(pn 935177 726207485090269228),(pn 123594 915667376842998210),(pn 492012 66579265340048525),(pn 33316 584108676870048296),0x220c786830]]
def g251H11 := limbs80 #[#[(pn 163975 901291502916609088),(pn 132354 360514563006058743),0xe04000318f2471,(pn 16553 360775572003792268),(pn 99333 545840986279670115),(pn 987142 993517646632190176),(pn 653163 37834090497810432),(pn 71484 67805193452462293),(pn 307857 863251128608957952),0xd0e49fb94d14e86]]
def g251D12 (j : Nat) := if j=0 then 0xc2881840803ff else 0
def g251H12 := limbs80 #[#[(pn 907029 864868816785260896),0x2180000bbe4,0x28800fac1c000040,0xb200002c400]]
def g251L : Nat → Packing
  | 8 => (28,4,6,0,0,11,0,g251D8)
  | 9 => (75,3,6,0,0,13,0,g251D9)
  | 10 => (39,2,6,0,0,12,0,g251D10)
  | 11 => (8,1,6,0,0,9,0,g251D11)
  | 12 => (1,0,6,0,0,0,0,g251D12)
  | _ => emptyPacking
def g251I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupWord 7 53 3 11 5 2 g251H9
  | 10 => lookupWord 22 101 6 13 7 2 g251H10
  | 11 => lookupWord 12 59 6 12 6 2 g251H11
  | 12 => lookupWord 3 31 2 9 3 2 g251H12
  | _ => fun _ => none
def g251 : Forest := ⟨251,12,fun i => g251Y[i]?.getD (0,0),g251C,g251A,g251L,g251I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_0 : block g251 8 0 19=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P8_19 : block g251 8 19 9=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B8 : block g251 8 0 28=true := (@block_merge g251 8 0 19 9 g251P8_0 g251P8_19)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_0 : block g251 9 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_10 : block g251 9 10 51=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_61 : block g251 9 61 12=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_73 : block g251 9 73 2=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B9 : block g251 9 0 75=true := (@block_merge g251 9 0 61 14 (@block_merge g251 9 0 10 51 g251P9_0 g251P9_10) (@block_merge g251 9 61 12 2 g251P9_61 g251P9_73))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P10_0 : block g251 10 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P10_2 : block g251 10 2 28=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P10_30 : block g251 10 30 9=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B10 : block g251 10 0 39=true := (@block_merge g251 10 0 2 37 g251P10_0 (@block_merge g251 10 2 28 9 g251P10_2 g251P10_30))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P11_0 : block g251 11 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P11_2 : block g251 11 2 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B11 : block g251 11 0 8=true := (@block_merge g251 11 0 2 6 g251P11_0 g251P11_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P12_0 : block g251 12 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B12 : block g251 12 0 1=true := g251P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251T : checkedTables g251 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g251 0 0 0 = true)
  · exact (rfl : block g251 1 0 0 = true)
  · exact (rfl : block g251 2 0 0 = true)
  · exact (rfl : block g251 3 0 0 = true)
  · exact (rfl : block g251 4 0 0 = true)
  · exact (rfl : block g251 5 0 0 = true)
  · exact (rfl : block g251 6 0 0 = true)
  · exact (rfl : block g251 7 0 0 = true)
  · exact g251B8
  · exact g251B9
  · exact g251B10
  · exact g251B11
  · exact g251B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251G : graphValid g251 (boundsBefore K235) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low251 : Lower true (varsX 251) (graphGoal 251) 13 := lower_forest (g:=g251) (i:=0) (hints:=16777299) (before_sound K235 V235) g251G g251T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ForestCore

open ForestCore
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def coding : Fin 8 → Nat := ![1, 0, 2, 6, 5, 3, 4, 7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def roots : List Sig := List.ofFn (fun i : Fin 8 => inputs.getD (coding i) zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def codedGraph : Sig := ((((((((pn 13407807929 942597099574024998) * 1000000000000000000 + 205846127439963814) * 1000000000000000000 + 240040992515022169) * 1000000000000000000 + 271773278173637426) * 1000000000000000000 + 675993629725719591) * 1000000000000000000 + 425332392332444683) * 1000000000000000000 + 648669030164298719) * 1000000000000000000 + 927460594324273664)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem wholeBound : Lower true roots codedGraph 14 := by
  have h := lift_ok (u:=true) (ms:=fixRows 4 0) (raw:=roots) (T:=codedGraph)
    (xs := [(inputs.getD 2 zero, 8, 12)]) (by decide +kernel) (proper_of _ (by decide +kernel))
    (proper_of _ (by decide +kernel)) low251
  have hcard : (([(inputs.getD 2 zero, 8, 12)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card = 1 := by decide +kernel
  rw [hcard] at h
  exact h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def sampleInput (r : Row) (i : Fin 8) : Bool := bit r (inputs.getD (coding i) zero)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sampledInput (r : Row) : List.ofFn (sampleInput r) = roots.map (bit r) := by
  rw [roots, List.map_ofFn]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sampleCorrect : ∀ r : Row, bit r codedGraph = graph (sampleInput r) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def signedNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem binaryLower (C : Circuit) (fit : FanInTwo C)
    (comp : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = graph x) :
    14 ≤ C.gates.countP (fun g => !signedNot g) := by
  have goalEq : (execute C.gates roots).getD C.output zero = codedGraph := by
    apply bit_ext
    intro r
    rw [← b_read, execute_bits _ _ _ (fun g hg => (fit g hg).1), ← sampledInput]
    exact (comp (sampleInput r)).trans (sampleCorrect r).symm
  have out := get_rep (u := true) (execute C.gates roots) C.output
  rw [goalEq] at out
  unfold ForestCore.Repr at out
  have pg : bit 0 codedGraph = false := by decide +kernel
  rw [nrm_id pg] at out
  have properGoal : proper codedGraph := by unfold proper; decide +kernel
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := true) C.gates roots fit (by simp) properGoal
    (out.resolve_right (fun h => h properGoal))
  change k ≤ C.gates.countP (fun g => !signedNot g) at hk
  rw [nrm_map (by decide +kernel : roots.all plainWord = true)] at sub
  have step := list_run run S.toList (Finset.nodup_toList _) (by simp)
  have ready : supply true (roots.map observe) (S.toList.map observe) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, bank, reach, hit, paid⟩ := contraction (observe_proper properGoal) step _ Reach.start ready
  have lower := wholeBound q bank reach hit
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def witness8 : Circuit := ⟨[⟨.or,[5, 6]⟩, ⟨.or,[1, 7]⟩, ⟨.or,[4, 8]⟩, ⟨.or,[1, 2]⟩, ⟨.or,[11, 3]⟩, ⟨.or,[7, 8]⟩, ⟨.or,[3, 4]⟩, ⟨.or,[14, 7]⟩, ⟨.and,[5, 6]⟩, ⟨.and,[9, 10]⟩, ⟨.and,[12, 13]⟩, ⟨.and,[0, 15]⟩, ⟨.or,[16, 17]⟩, ⟨.or,[20, 18]⟩, ⟨.or,[21, 19]⟩], 22⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, witness8.eval (List.ofFn x) = graph x := by decide +kernel
end PEqualNP.Outside.L_meta_56101_aux
open PEqualNP.Outside.L_meta_56101_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_56101 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 1, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

:= by
  intro gs o legal _ computes
  by_cases neg : ∃ g ∈ gs, g.op = .not
  · obtain ⟨g,hg,eq⟩ := neg
    have fan : FanInTwo ⟨gs,o⟩ := fun t ht => ⟨(legal t ht).1,(legal t ht).2⟩
    have low := binaryLower ⟨gs,o⟩ fan computes
    change 14 ≤ gs.countP (fun g => !signedNot g) at low
    have lt : gs.countP (fun g => !signedNot g) < gs.length := by
      rw [List.countP_eq_length_filter]
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨g,hg,by simp [eq,signedNot]⟩
    exact ⟨witness8.gates,witness8.output,by simp [witness8],by change 15 ≤ gs.length; omega,witnessCorrect⟩
  · refine ⟨gs,o,?_,le_rfl,computes⟩
    intro g hg
    obtain ⟨op,cap⟩ := legal g hg
    exact ⟨op.imp_right (fun h => h.resolve_right (fun eq => neg ⟨g,hg,eq⟩)),cap⟩
