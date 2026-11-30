import PEqualNP.Defs

-- The live-state and cofactor checker is adapted from PEqualNP/Outside/L_meta_8459.lean (Apache-2.0),
-- which follows L_meta_1674, L_meta_670 and L_meta_1667 (Apache-2.0).
-- The handling of circuits with a NOT gate follows PEqualNP/Outside/L_meta_10458.lean and L_meta_8463.lean (Apache-2.0).
-- Bits 0-8 of a mask are the free inputs and bits 11 and up the inputs fixed to one; all other inputs are zero.

namespace PEqualNP.Outside.L_meta_90409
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
def graph : Sig := 0xfeeaeac8fce0e880feeaeac8fce0e880feeaeac8fce0e880feeaeac8fce0e880feeaeac8fce0e880feeaeac8fce0e880feeaeac8fce0e880feeaeac8fce0e880
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 2 && ((x 0 && (x 1 || (x 3 || x 4))) || ((x 1 && (x 3 || (x 4 || x 5))) || (x 3 && x 4)))) || ((x 5 && (x 0 && (x 1 || (x 3 || x 4)))) || (x 1 && (x 3 && (x 0 || x 4))))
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
  (x 2 &&& ((x 0 &&& (x 1 ||| (x 3 ||| x 4))) ||| ((x 1 &&& (x 3 ||| (x 4 ||| x 5))) ||| (x 3 &&& x 4)))) ||| ((x 5 &&& (x 0 &&& (x 1 ||| (x 3 ||| x 4)))) ||| (x 1 &&& (x 3 &&& (x 0 ||| x 4))))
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
  (x 2 &&& ((x 0 &&& (x 1 ||| (x 3 ||| x 4))) ||| ((x 1 &&& (x 3 ||| (x 4 ||| x 5))) ||| (x 3 &&& x 4)))) ||| ((x 5 &&& (x 0 &&& (x 1 ||| (x 3 ||| x 4)))) ||| (x 1 &&& (x 3 &&& (x 0 ||| x 4))))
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
def sixEdge (x : Fin 6 → Bool) := (x 2 && ((x 0 && (x 1 || (x 3 || x 4))) || ((x 1 && (x 3 || (x 4 || x 5))) || (x 3 && x 4)))) || ((x 5 && (x 0 && (x 1 || (x 3 || x 4)))) || (x 1 && (x 3 && (x 0 || x 4))))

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
def neighborRow (i : Fin 6) : Nat := [6, 5, 3, 3, 5, 3].getD i.val 0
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
def K2062 := extendKnown [] 4 [(2062,[]),(2090,[50,82]),(4109,[16]),(4124,[50,33,65]),(4133,[83,16]),(8203,[32,16]),(8211,[67,32,16]),(8217,[50,66,16]),(8218,[50,66]),(16391,[48,32,16]),(16406,[67]),(32782,[]),(73753,[50,66,16]),(81942,[67]),(98318,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2062 : Known true K2062 := extend_ok (m:=2062) baseKnown low2062 (by decide +kernel)
def g15Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffffee7,0xffffffffffffffffffffffffffffffffffc6c5),(0xfffffffffffffffffffffffffffffffffffdf9,0xffffffffffffffffffffffffffffffffffc969),(0xf5e,0x3d16),(0xfffffffffffffffffffffffffffffffffff3bf,0x22ba),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g15C : List ColumnInfo := [(0,4,8203,0,4),(0,2,4109,0,4),(0,8,16391,0,4),(0,1,2062,0,4)]
def g15A : List (List Nat) := [[],[50],[33],[49],[16],[32],[48],[16,50],[32,49]]
def g15D3 (j : Nat) : Nat := 0x8028023ca621021e02108010
def g15D4 (j : Nat) : Nat := 0x4088058702f90810bc42043e08010
def g15H4 (j : Nat) : Nat := 0x1e1000000080
def g15D5 (j : Nat) : Nat := 0x83227c10
def g15H5 (j : Nat) : Nat := 0x1306000000028500310000000000000000000007051c00000d00820000000000
def g15D6 (j : Nat) : Nat := 0x3904f
def g15H6 (j : Nat) : Nat := 0x610000000000000000000000003240000000628000000003c00000000008c000000000
def g15L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g15D3)
  | 4 => (3,2,2,0,0,5,0,g15D4)
  | 5 => (1,1,2,0,0,0,0,g15D5)
  | 6 => (1,0,2,0,0,0,0,g15D6)
  | _ => emptyPacking
def g15I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g15H4
  | 5 => lookupWord 1 31 0 10 2 4 g15H5
  | 6 => lookupWord 1 31 0 9 1 4 g15H6
  | _ => fun _ => none
def g15 : Forest := ⟨15,6,fun i => g15Y[i]?.getD (0,0),g15C,g15A,g15L,g15I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P3_0 : block g15 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B3 : block g15 3 0 2=true := g15P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P4_0 : block g15 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B4 : block g15 4 0 3=true := g15P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P5_0 : block g15 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B5 : block g15 5 0 1=true := g15P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P6_0 : block g15 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B6 : block g15 6 0 1=true := g15P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15T : checkedTables g15 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g15 0 0 0 = true)
  · exact (rfl : block g15 1 0 0 = true)
  · exact (rfl : block g15 2 0 0 = true)
  · exact g15B3
  · exact g15B4
  · exact g15B5
  · exact g15B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15G : graphValid g15 (boundsBefore K2062) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low15 : Lower true (varsX 15) (graphGoal 15) 7 := lower_forest (g:=g15) (i:=0) (hints:=403442182) (before_sound K2062 V2062) g15G g15T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K15 := extendKnown K2062 7 [(15,[]),(30,[50,33,16,64])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V15 : Known true K15 := extend_ok (m:=15) V2062 low15 (by decide +kernel)
def g4153Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffff8cd,0xfffffffffffffffffffffffffffffffffe1841),(0x0,0x0),(0x0,0x0),(0xfffffffffffffffffffffffffffffffffd0ff7,0x142b4),(0x20f3a,0x28d4a),(0x3f02a,0x1e6aa),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4153C : List ColumnInfo := []
def g4153A : List (List Nat) := [[]]
def g4153D3 (j : Nat) : Nat := 0xf
def g4153L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g4153D3)
  | _ => emptyPacking
def g4153I (_ _ : Nat) : Option (Nat × Nat) := none
def g4153 : Forest := ⟨4153,3,fun i => g4153Y[i]?.getD (0,0),g4153C,g4153A,g4153L,g4153I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4153P3_0 : block g4153 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4153B3 : block g4153 3 0 1=true := g4153P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4153T : checkedTables g4153 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4153 0 0 0 = true)
  · exact (rfl : block g4153 1 0 0 = true)
  · exact (rfl : block g4153 2 0 0 = true)
  · exact g4153B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4153G : graphValid g4153 (boundsBefore K15) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4153 : Lower true (varsX 4153) (graphGoal 4153) 4 := lower_forest (g:=g4153) (i:=0) (hints:=35734262120456) (before_sound K15 V15) g4153G g4153T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4153 := extendKnown K15 4 [(4153,[]),(16435,[49]),(16437,[50]),(32807,[33,50,65]),(32813,[66,50]),(65551,[33,81,66,49]),(65559,[82,66,49])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4153 : Known true K4153 := extend_ok (m:=4153) V15 low4153 (by decide +kernel)
def g8219Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffffffffff7437,0xffffffffffffffffffffffffffffffffff0013),(0xbb86,0x304),(0x0,0x0),(0xc2f8,0x30a8),(0xffffffffffffffffffffffffffffffffffed49,0xcc40),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g8219C : List ColumnInfo := [(8,0,8211,0,4),(2,0,8217,0,4),(16,0,8203,0,4),(1,0,8218,0,4)]
def g8219A : List (List Nat) := [[],[67],[49],[65],[16],[48],[64],[16,67],[48,65]]
def g8219D3 (j : Nat) : Nat := 0x8028023ea6a1221e12148110
def g8219D4 (j : Nat) : Nat := 0x4088058702fd0910bd42443e48110
def g8219H4 (j : Nat) : Nat := 0x24200300000000
def g8219D5 (j : Nat) : Nat := 0x83227d10
def g8219H5 (j : Nat) : Nat := 0xb7000504000000000000000000000200206b1000b408500280
def g8219D6 (j : Nat) : Nat := 0x3904f
def g8219H6 (j : Nat) : Nat := 0xccf2000014ad00024cd0
def g8219L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g8219D3)
  | 4 => (3,2,2,0,0,5,0,g8219D4)
  | 5 => (1,1,2,0,0,0,0,g8219D5)
  | 6 => (1,0,2,0,0,0,0,g8219D6)
  | _ => emptyPacking
def g8219I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g8219H4
  | 5 => lookupWord 1 23 0 10 2 4 g8219H5
  | 6 => lookupWord 1 13 0 9 1 4 g8219H6
  | _ => fun _ => none
def g8219 : Forest := ⟨8219,6,fun i => g8219Y[i]?.getD (0,0),g8219C,g8219A,g8219L,g8219I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8219P3_0 : block g8219 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8219B3 : block g8219 3 0 2=true := g8219P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8219P4_0 : block g8219 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8219B4 : block g8219 4 0 3=true := g8219P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8219P5_0 : block g8219 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8219B5 : block g8219 5 0 1=true := g8219P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8219P6_0 : block g8219 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8219B6 : block g8219 6 0 1=true := g8219P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8219T : checkedTables g8219 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g8219 0 0 0 = true)
  · exact (rfl : block g8219 1 0 0 = true)
  · exact (rfl : block g8219 2 0 0 = true)
  · exact g8219B3
  · exact g8219B4
  · exact g8219B5
  · exact g8219B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8219G : graphValid g8219 (boundsBefore K4153) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low8219 : Lower true (varsX 8219) (graphGoal 8219) 7 := lower_forest (g:=g8219) (i:=0) (hints:=68853694978) (before_sound K4153 V4153) g8219G g8219T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K8219 := extendKnown K4153 7 [(8219,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V8219 : Known true K8219 := extend_ok (m:=8219) V4153 low8219 (by decide +kernel)
def g65563Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffff775,0xffffffffffffffffffffffffffffffffe00045),(0x18fada,0x8631a),(0x0,0x0),(0x31aae,0x17b2a2),(0xfffffffffffffffffffffffffffffffffc1dab,0x1edda8),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g65563C : List ColumnInfo := []
def g65563A : List (List Nat) := [[],[67],[49],[65],[49,65],[65,49]]
def g65563D3 (j : Nat) : Nat := 0x2790e219d43887948421af42442b10910ae42042b50810
def g65563D4 (j : Nat) : Nat := 0x1f887e90fc21fe21f843e887c10
def g65563H4 (j : Nat) : Nat := 0x3000000000814000034b00283000000000000000000000000af0800904000000000000918000000000000000007100000109e2000c
def g65563D5 (j : Nat) : Nat := 0xf
def g65563H5 (j : Nat) : Nat := 0x2c4b780000000000000000000000000000000000000f080000000c6810000000000000000959830000067000a314d66e41e64004035d00000000000000000000000000000000000000006382e0021800000e4c00d440000000616d2001e6c180000000204
def g65563L : Nat → Packing
  | 3 => (7,2,1,0,0,0,0,g65563D3)
  | 4 => (7,1,1,0,0,0,0,g65563D4)
  | 5 => (1,0,1,0,0,0,0,g65563D5)
  | _ => emptyPacking
def g65563I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 2 51 2 10 3 3 g65563H4
  | 5 => lookupWord 4 79 3 10 3 3 g65563H5
  | _ => fun _ => none
def g65563 : Forest := ⟨65563,5,fun i => g65563Y[i]?.getD (0,0),g65563C,g65563A,g65563L,g65563I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563P3_0 : block g65563 3 0 7=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65563B3 : block g65563 3 0 7=true := g65563P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563P4_0 : block g65563 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65563B4 : block g65563 4 0 7=true := g65563P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563P5_0 : block g65563 5 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65563B5 : block g65563 5 0 1=true := g65563P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563T : checkedTables g65563 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g65563 0 0 0 = true)
  · exact (rfl : block g65563 1 0 0 = true)
  · exact (rfl : block g65563 2 0 0 = true)
  · exact g65563B3
  · exact g65563B4
  · exact g65563B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563G : graphValid g65563 (boundsBefore K8219) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low65563 : Lower true (varsX 65563) (graphGoal 65563) 6 := lower_forest (g:=g65563) (i:=0) (hints:=68853694978) (before_sound K8219 V8219) g65563G g65563T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K65563 := extendKnown K8219 6 [(65563,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V65563 : Known true K65563 := extend_ok (m:=65563) V8219 low65563 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffff31863f77f2cb0acf,0xffffffffffffffffffffff25d32e6b7ac30287),(0xdffbcff3cfb55f9c,0x49040e311151998),(0xffffffffffffffffffffffe1fff3bdf56fbf63,0xffffffffffffffffffffffca089110842e9e61),(0xfe03fccf4edaf5bc,0x736f2a9c6a48e51c),(0xfffffffffffffffffffffffffc008ffbb4e073,0xbdf7ff6ffbb06062),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(16,2,4109,0,4),(8,4,8211,0,4),(1,8,16406,0,4),(2,4,8217,0,4),(1,16,32782,0,4),(16,1,2062,0,4),(1,0,30,0,7),(0,4,8219,0,7),(16,0,15,0,7),(16,8,16391,0,4),(1,2,4124,0,4),(1,4,8218,0,4),(16,4,8203,0,4)]
def g31A : List (List Nat) := [[],[49],[64],[64,49]]
def g31D3 (j : Nat) : Nat := 0x41525d86149310c540
def g31D4 (j : Nat) : Nat := 0x808100008200000000000000000002d000000b4000000001e180877875846114940a54835846114940c5573584611494095685dd9310c540956821d5310c54095487995310c54095487595310c540b4482595310c540956851c9310c54095487149310c540a5586149310c540d4472149310c540b50854c5600c540b44835c45208540965871483108540e2964149600854095687d51310c720ad0864c4315032085f8758c6314910c1d7458c631491087787552610c910a6482552610c910e6052585600c91093a821d543501109388750c5250110b288250c5250110c6a761483250110
def g31H4 (j : Nat) : Nat := 0x1600000000000
def g31D5 (j : Nat) : Nat := (if j<1 then 0x3e605040c000c2050400102030108000420500043710141020404140010305000b9810104002040010300080c1000208081021785e1c8721785e1b06c1b06c1b0501b02c1b06c3406c1b0c21b0721782c1b06c1b016340721b06c2006c8785e1785e1b2007885e0585e6b9c46b9904306c1b06c1786c1b0801c8803086c3406c1b0d01b06c341721b06c1b0721785e1b15c5386c1b06c4886c1786c1b1384890c1b06c398a41b06c1406c1b0721b0c21c86c340161b0c21b06c308a41b0502386c0b0501b06c1c8801b0721c86c1405e0b0500e82c05800daee1b2a6218ed570d95310c7ab396ca98863d51cb654c431daee03126218ed570189310c76bb2262a806397d8e5354021aeaeb98aa010e776198452502afb9ac229281571cd6114940abce6308a4a055d73184525033ab08c2292815d9c753d4540cdcc4296a2a05767114b515032f31ea628a819b98852145408fce532c62a047f7614a315023ebb0a518a819b988528c5408fce432a62a047e75189315023f3b0a498a811f1d8524c540cd8c429262a047e7299431502b6392ca18a811f9d4650c5409dce432862a047f76148315023ebb0a418a81d5d4f510c540aeaeda8862a057672d44315033b316a218a81d5d4c510c540ea8a628862a05d7764c431502ea3aa6218a81d5995310c540eaaca98862a05d4724c431503aa2926218a81ae591600c540fa262b0062a047e7598f215032f31ea790a815d9d431c8540eaea618e42a055f73594215023f3a8ca10a81379cc65085408fceb31842a047e7518c215023ebb6a610a819b98c5208540cd8c629042a07667114821503b2b88a410a81d914b5108540aeaeda8842a067663d44215033a31ea210a81d91485108540aeceb98842a067665cc421503b22966210a815d9d43108540cecca18842a0757530c421503b22906210a81ae5916008540ed0a4b0042a047d76d5231c823f3b6a898e411f5db540c720cdea9310639066d5498831c83abaa26218e41d5551310c7209f4ed18a81904f8764c540c82f539062a0641f44c43150320cdee6312a88866e731895444336b98c4aa2219b1cc62551108fce432a868865e63d4c52442b7396c62922197d8e6314910a7ee8b18a48853d7418c524432eb18c6292215b9c86314910adce5218a48847f7650c524423e3b286292215b1c943149108fceb31c848856c72552324429fba2ca192211f9d4650c9108feecaa0648856c7255032442aebb6a619221d3d4c520c910e98a6290648874e7314832443a6b98a419221d914a610c9109eceb308648867754984324433aaa4c219221d9149610c910ed0a4b0064886f2615803244378b0ac0192219798f5308510e76e8292808873943149404427d3b064a02215e9d43250110ed0a419280885f2710c940442aa3aa6218a814e1d54350110 else 0x204010c1408103e602050c00040830102080c0804)
def g31H5 (j : Nat) : Nat := 0xa0200027302000000000000000014600041481c44000000400000000000014800000000000317000000000000000000000000045000000b09a1400000000001c9800000003c58005300010a80000000000000000000000002580000030300026400000734000006c90000000000000000344c1211a00000000f1fe580041120ca388020
def g31D6 (j : Nat) : Nat := (if j<1 then 0xdc103081481204106040020c0020218104105021020210108100081000410304002000c2f0ef0eec4ea2eeced8ec4ea2e87e6ce43768e1a000df8dcf746dadbc8d84d69d40d17ce0cb7c87bc8c6cc43c0cbdcbc8b9fb76b5bb402f7b2c9b0b03ae1ab8a96697a6da52697a37a1ca019ed9d99b09b098796593c9138f88cf8b489277587e77584e83380a7e87b879d7897757687467327106fc6e16c66ab6ab69769709367564c6235fa5d85b65a904306b09358e57355f5445295004de38c4c34a826149447945743c41a3ff2f72f72f70a73dd3c23ae38c36a3480c232d3122f72c729727c2610a724621d1b70142021d91b719517a00015f1360f806b0dd0a70c20a709307f06b028057043028014000dfd80524c77d6014931bfd91500c77d5454031bf58253086ff6054c21bfd91500877d5454021bfd8d500877e5354021df54d50087f73154021bf984525037f6114940df984525037d6114940df18452502fe63d4540dfd4f51502fe62d4540df14b51502fe6314540dfd4c515037c5314540bf988515037c5214540bf99631503dc538c540bf98a315037c528c540bf98631502fc654c540bf189315037c524c540bf994315037e650c540df59431502fc650c540bf988315037c520c540fdd4431503f4510c540fe58031502fe65c8540bf98f215037f53c8540fd14721503f431c8540bf994215037e6508540df59421502fc6508540bf98c21502fc6308540dfd4c21503ec5208540fdd4421503f45108540fdcc421503f43108540fe580215037f548c720df55231c837f544c720df55131c837f540c720df55031c83fa3150320fe4c540c83f83150320df90e52c42fe6390b10df55232c437d650cb10df55032c43f5610cb10bf98b53442fe6214d10bf98a43442fe6314910dfd4c524437c5314910dfd90524437d6414910dfd8c524437e6314910df58c524437c6314910df90c524437d4314910bf98e42442fe658c910dfd52324437d548c910f714e32442fe650c910df994324437d650c910bf194324437f540c910df55032443df530c910f714c32443ec520c910fd98432443f5610c910fe58032442fe6308510dfd4c21443fa3250110fe0c9404427c6254e319fd95310c7d7654c431f5189310c7d531540319f189500c67d65cc421bd597310867e62d45409f996315035c538c5409f195315027e650c540ddd4431503d5310c5409f994215036c5208540ddd4421502ee620c720f54c431c827c6254f109f189544427e62d4d109f189534427c6550d109f994324435f530c910db14832442f6610c9109f99631443b94350110de14940443ba4250110b558e310c677654c431b5d95310c757654c431b5189310c757530c7219e5805308755530c42197d8d544425c63551109b189544423f6454d109b18953442f06150110 else 0x282085360a0c40ad8208e020a1005610101ac1810b5830a08181ac2e6000c25714017061040a00197082850004208141806e105000db8798281001050814003042e6020828300107cc14180082e606002846e305041030a0c089082802e0c085080870a0c10100106000820a04100082802e0c08214001cc1840008319982005c1820228506002099828004105061340110283020020a001820c18100180079830012b8600085a010598185021050010283042e60a042081405706105cc140030828006043cc5c18202284d00c30214104101040804706082011a3850818b00102811400402084000c20b0a0460a2420628284142040c1000c284101810808a6e0c404dc208240860c1010c082ae18400100060410814082000c54c0410006283020020914181082440010481101020c0e60c002ae18112100061030a0020614100021050b5c08010283001e6000430804216080862c0010424806083061048010100021830358288280030c0830828104004d01008210004040441204206082800c001041e808044e6ae368cc5c2800830502003cc0c086241820db81040020a040040f300080c10a0008212266040c009980830c100081836e08280146090)
def g31H6 (j : Nat) : Nat := 0x388001a1574303000010f80000001d4f98b000000000000000c72a008000b10c00090a400031bd02c00c087e000000070400000000000f148000000010ab0d40500001c796010000000284800038700000000000000000000000002c6d0000000000285100038190003b053181c83000147db0a00000000882000243a0000000000000088bf682c0c7416000000050500000000000000000031a400018dc000f0ca22d0000000109b41a00000000003a8398b800091ec05c61b8000305c0000000841000000030bd000000140f0000000b1d203f0002e536178000000380700000000000000000085430b707c0000808000000001100002025034617740b108e87540b88364126c33a1c5d39bc1bc4db13a461e077476c9ec000840986c0000000950580a00000000000839c0df8620000c1e0000000d100000811786500000000001c186054000104e1097571481d0ae867413c000000285f4191c11d57400de0e00000000000009c02000000000000000000105a000343b00000005118000b4f00007156c42303800060f146b416c84b10a8000b542e7e00000000000000f1678580000000000050df09000060169051018000000000000000000000000000000041cc00000000000000000415c0000000000406ec5654f4847000000020840000000000414c000418e47800000000000000000000000000000001001d1ea53f0000000000000070f400081a8000000181f0002e7f000000000000003088c660000000000381c0003702000080301fcc4c000004a84e800061dd81200000000000c2504008a0240840810800470cd14b380042000008007080005
def g31D7 (j : Nat) : Nat := 0x6080109c2c182205c6c0862f1b02188094180204094006283c2c18930012e28830616e28020d305b80288314b8b40620011026e00421448ab8740810204c584202194b8039428210800744cb9420058a18434e08858a00611020058b30608e01218220a31448a0842063822701062d13142022841900ee10026e10a00818248800bb8400822e106280292b82118008389402b8018438b408bcc0801064840061cc10018858a0841803020041f020a08418c28800418230628418a20608012e38e1061942841f020bb0608c484186384086102104182289380107b0a20008630e484188380087b0008621428619218418a109c6c1823860933842f040c20bb06091b06002271b0e08628e500188b021141ce28e20018215132e40216f30028215130628018214e20c29610210828658c38210058a4900060ce28e08420620629418020250809250610a08628650608418a20238a189b8020638216e00836e08131228a00219038400810930008a084b8a00a084206b8130e491b8a00a30019420008418005fd0005ee5dc5cd5be5ac59d58857355e5435345104f84d74c24a748f47a4624504354264174053f63e43cc3b439638a37b36635a3453302be32430c3002f42df2d32c72be2af2a328e27f27326425824c2342222071f81e61d71bf1a419218016b16214d13b1231141080f90ed0e10d50c60b70ab09608407806905704502d01b00c0007fcc631fe29263fd310c7faa018ff94c21fea9843ff31087fa6210ff54021fe29281ff51503f8a2a07f8c540fe98a81fc31503fe42a07f08540ff18e41fd31c83f863907f90f10ff21621fe32c43f865887fd4d10fe29a21fe43443fa86887f14910ff21221fe32443f864887f8c510fe18a21fc21442faa718df94a31bf28c63f7318c6faa118df14931ef18a637f504c6fca418df94431fb18863f5310c6faa018dfd4f21bf29e437d53c87ee6390fd0c721bea86437f53086fca610df54c21be29843f731087e86210fbc8421bea80437c52502fea2a05f14540bfaa6417d54c82fca3905f54720fca06417f54c42faa9885f94f10bea9e217c53c42fca5885f14b10fd906217f54442faa8885fd4d10bf29a217d53442f8a6885f94910be29221f940443f62088754c431
def g31H7 (j : Nat) : Nat := 0x1428708bd03c272e198000c4a000000000000000000432800000000c2a340001a25800000058260000000000000000000000000000000000040a000000050d361100000003a6963350a4000043800050a9a218118000000164e0000000383092d00004230ae800000000000001a44000000038b140d00010c38000000000182398720004001c0d88c0d39800000004b2e1d090800012d5b9a800000075300002848000681e000500b23680000000051a3b00000000309a2f000000052780005e86a2f8932000192400028160000000000000063e907a621000000020fce41f11400000000b000000000000000000000059340003895613800062008ba2188001c3bbac541658a60000000b894898e20b8c6000000199e5869cb3a2be000000061f000000b70d400000015877eae0000000000302e00000000000001e4d8000b4a0000000000000008110108000e3d8000a010000c42a24370d8000e1a8001849f822bab0000000000000000000000b1e0003913c3a3c0000058ab7a7868800000004248000000000121b8000243badd03c091e00072e0c17db2020680008270000000000000009040000000a48002b9070000000000000000000000000e2d0000000553800000000080000000000000000000003aa5c4090640000000000000000050020000001604905a79a00000000000000046462c809e00008e65490000000523c0000056a3d4054292487fa40000049a8000cad000121d8000a2ba8258378000c18383a0000000e4b0000000000000048f80002cb0130f8f3c3f931a0000001ec7309bc0cc0dd198092a00f291ceb1b0d8000581c83ae8c8205000042e000000000000ba800000063000000000000000163878e4e458000000288924c0000a0652240000001397c8c4000493a0006ea5749800000030b600068ac000000080e312e000000101e000100360ce0007b12000190c0006840e0200000000000b4cf86dc0f800000000000003071299ec5554e8000000000063880000000001c46e261211984c0001322000604a000428101758a24018000000000000000000000000000080e00070900000000448e0d60006a5e0002052cb36b0400000004480610042e394032848130043300001005608841180200884201580
def g31D8 (j : Nat) : Nat := 0x24e6c0c43292835c021ce3c5822a2c33805c58e31097418442ce530a7c28c315173004f3caab8c7258391a00fe31fd31fc31ff21fc21fd40ff20ff10fd10
def g31H8 (j : Nat) : Nat := (if j<1 then 0x160600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016250000000000000000000226f1500000000000000a86688c00028900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000389b670000000000000000000000000000000000000000000000000000000070b8000a04000000000000000000000000000000000000000000000000000000070000000020000000000000000000000000000028d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008240000000000000000000000000000000000000000000000000000000d45893c000000a410000000000000000000000000000000000000000001c78000d5d00000000000000000001c3300000000000000000001d280000001cef13a0000000000b7200000000000000006290000000000000000000000000000000000000000000000000000000000000000018b000000000000000000000004aac0000007668001e0829e000000000000042b282000000000000000000000000000000000000000321c0000000000000000000351800000000000000000007a18000001cb200019340000000000000000dc300000000005550000000000000000000000000000002b000000000000029486c200000000000000000000000000000000000000000000000012d100000000000000000000000000000000000000000000000000000000000000000b187a9400044300000000000000000000000000000000000000000020700000000003e1c000000114000201400000000000000000000000f8400000000000000000000000000000000000000161d00000000000000000001e46000000000148244841b800000000012b800000000000000000000000000000000000000000000000061df91800000000000000000000000003b7c00000000000000000000000000000000102e471087000000000183400000000000000000000001cce00000000000000000002c80000f02a864000000000000000000000000000012390000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1e0000000c8443d00000000000000000000000000000000000000000000000000000000000000000000000000182200000000000000000000000c0d0000002c5525000000000000000000000000000000112c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3a0000000001b45020003103000025 else 0x78c40000000005a88000000000000000000000000000000000005a30000000d148000000000000000000000000000100000000000000000a27000441800000000000000003470000000000000000106c000000000000000000000000000000000000001a260000000002004000c578000000000000000000000000000000000000000000000000000000236fcb90000000000000000000107ee0f00000000008d2000000000000000000000000000000000000000000000000000060d000000160c00000000000000000000000000000085800000012c000000000000000000000000000000000000f0816080000000000000000000000000000000052280024a80000000000000000000204400000000000000000000000000000000000000000000000000000000000000000000000000000066c000000000105a000c4c000288e0000007a48000000000000000000000000000008c100000000000000000000000000000603800000000000000000000000000000000000000000000000040600000000000000000000000000000000000000000006210000000000000000000000000000000000007bb00000000000000000001d8e0000000000000000000000000000000000000009c1000000000104a00000000000000000000000000d98800000000000000000000000000000000000000000000000054200000000000000000000c2b00000000000000000000000000000000349800000000000000000000000000000000000000000000000000000000000000000000000000037400000000000000000000003590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6600000014550000000000000000504c0000000000000d320000000000000000d2880000000000000000000000000000000000000040ca25c214000214c000000000000282a407000000000000000002a8000000000000000000000000000000000000000000000e1700000000000000002d92000000000000000000000000000000000000000000000000000000000000000000005178000000000000000000000000000000016090000000000000000000000000000038d400004400000000000000000000000000000000000000000000038400000000000000000000000000000000000024480000000000000000000000000000000000016520000248000000000000000156e000000000000000000000000000000007938001a36000000000000000000000000000000000000000000000000000041f00000000000007a540000000000000000000000707c000000000080c00000000000000)
def g31D9 (j : Nat) : Nat := 0x43b07f
def g31H9 (j : Nat) : Nat := 0x2539150800002d000000f88e081c0020ff0456060610100000a20000000000000000000000000000f84040000000180000004c400d1400d20
def g31L : Nat → Packing
  | 3 => (1,6,4,0,0,0,0,g31D3)
  | 4 => (27,5,4,0,0,6,0,g31D4)
  | 5 => (132,4,4,0,0,10,0,g31D5)
  | 6 => (158,3,4,0,0,12,0,g31D6)
  | 7 => (89,2,4,0,0,12,0,g31D7)
  | 8 => (9,1,4,0,0,8,0,g31D8)
  | 9 => (1,0,4,0,0,0,0,g31D9)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 8 0 7 1 2 g31H4
  | 5 => lookupWord 6 97 3 11 5 2 g31H5
  | 6 => lookupWord 32 331 6 14 8 2 g31H6
  | 7 => lookupWord 45 457 5 14 8 2 g31H7
  | 8 => lookupWord 30 1239 2 13 7 2 g31H8
  | 9 => lookupWord 3 45 4 10 4 2 g31H9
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
theorem g31P4_0 : block g31 4 0 27=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B4 : block g31 4 0 27=true := g31P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_2 : block g31 5 2 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_50 : block g31 5 50 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_98 : block g31 5 98 34=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : block g31 5 0 132=true := (@block_merge g31 5 0 50 82 (@block_merge g31 5 0 2 48 g31P5_0 g31P5_2) (@block_merge g31 5 50 48 34 g31P5_50 g31P5_98))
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
theorem g31G : graphValid g31 (boundsBefore K65563) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 10 := lower_forest (g:=g31) (i:=0) (hints:=344000825862) (before_sound K65563 V65563) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K65563 10 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V65563 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffdfa3e33ffc5,0xffffffffffffffffffffffffff94d00311d5c1),(0x663dd7dedeba,0x2226548a9e1a),(0x3ddefcd673a,0x5dd9ab65622a),(0xfffffffffffffffffffffffffffbefaca731dd,0xffffffffffffffffffffffffffeb2bdce62195),(0x0,0x0),(0xfffffffffffffffffffffffffffc0ef579e877,0x77bff5796874),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(4,1,2090,0,4),(8,2,4133,0,4),(32,8,16391,0,4),(32,4,8203,0,4),(32,0,15,0,7),(0,32,65551,0,4),(32,1,2062,0,4)]
def g47A : List (List Nat) := [[],[16,50]]
def g47D4 (j : Nat) : Nat := 0x32bb1cc628a414ddd16314520a6ae8318a29055675cc6314838baa66318a418ed50604c520ce0a2302629051e73185540828eb98c2aa041c5553318c420878ecaa26210639541813108339288c0988410fdd9540c420
def g47D5 (j : Nat) : Nat := 0x1420030810830020411430030420850821410050420c304204004f0f0f0f0f0f0f25a5800f030f22aa2e9caa10909c8f0f258f228313939c801813908f0906030027e61141329f596218c27d65cc720f58c731c83d7318c620ddd8c51483766314520dd58c514837463145209f997314833f54cc520dd147314833f548c520dd14631483d7318c5209f195314833f544c520be181314833f6355020cf18d540833f6155020cf185540827d65cc420cf553310833d548c420dd94631083d7318c4209fd9531082bf644c420cf5513108376514c420be181310827d650c420cf550310827f654c8109f19532042f8604c810bd986300432d5488420
def g47H5 (j : Nat) : Nat := 0xe28000000000000000000000000000000000a2000010000000000064000000071800000000000000000000018a00000000000000010c359980000808000091000000000c3fa40000000000000000b40000000000000210000000000000000
def g47D6 (j : Nat) : Nat := 0x4620080104318820103c006308042082104400c6010441078010410184e04401061007c080318021002018228020802b28008040a83de6d367bcda42402041dee307132060ae4a1e8ca500000080300000040100000001fe218c3fe63907fcc620ff18c41ff31483fc62907f4c520ff98841fe31083fa62107f0c420ffa9021fd52043fa64087f8c010bf28c657c504cafca3185f14530bf28e417c51482fca2107b88420bf284213d540ca7aa9984fd5120afa9a415c53482eea2905d145209eaa0413f54442dea4885b14910
def g47H6 (j : Nat) : Nat := 0x1c9000000a3c00000000000000005c190e00221000224002eb00000000000000001418a50000000000021100000000000538001cc8000000000000000000212800000001c5b94245c5e8400040a0018a800000000006960000034080071e47c00000000000000000000000000000000101800b084980070cb8b6740000000000000000001e24001c700000106f82000001cd720000c6c00493b4200000000f140000000000000000000047e02c80000000000000000166000000001d54000000000000048e000a10010c1
def g47D7 (j : Nat) : Nat := 0x30043310210480332c01148418430090840c521c010f0044c100ccb0405b0c21ad8c2b096807258422c1a00fe32fd32fc32ff30fe30fd30fc30ff20fe20fd20fc20fe10fd10fc10
def g47H7 (j : Nat) : Nat := 0xf2c0038e800000003488000000000000000000000000cb400370000604000000004b200011000e8004c00000001450000000000000000000076dee80000000000000000883ce00000000203000c03878000000000000000000000186800001d78000000016840028c816000000000000000005200000000000000000000000000000000000000000000000000000009ac00000587001a0000000e1e0000000000000000000f82a0d4b8000000000000000000000000000001eba92a34001660000000024800a00000000000000000000d4000000005840000000c0000000000000012a0000058e0000000000000000000000a120000008500000000000b32000000000000000441b000e7c000000000010308
def g47D8 (j : Nat) : Nat := 0x203f
def g47H8 (j : Nat) : Nat := 0x468004de50004772dc0034927c000000000000000a8000000019000000000000d400730018ba8000075d835d12a180000000000000003ac00560000398890811
def g47L : Nat → Packing
  | 4 => (14,4,3,0,0,0,0,g47D4)
  | 5 => (39,3,3,0,0,8,0,g47D5)
  | 6 => (35,2,3,0,0,9,0,g47D6)
  | 7 => (14,1,3,0,0,8,0,g47D7)
  | 8 => (1,0,3,0,0,0,0,g47D8)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 3 97 0 9 4 1 g47H5
  | 6 => lookupWord 11 145 3 11 6 1 g47H6
  | 7 => lookupWord 9 199 2 11 6 1 g47H7
  | 8 => lookupWord 8 55 2 9 4 1 g47H8
  | _ => fun _ => none
def g47 : Forest := ⟨47,8,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4_0 : block g47 4 0 14=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B4 : block g47 4 0 14=true := g47P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_0 : block g47 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_1 : block g47 5 1 38=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 39=true := (@block_merge g47 5 0 1 38 g47P5_0 g47P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 11=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_11 : block g47 6 11 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_20 : block g47 6 20 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 35=true := (@block_merge g47 6 0 11 24 g47P6_0 (@block_merge g47 6 11 9 15 g47P6_11 g47P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P7_0 : block g47 7 0 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B7 : block g47 7 0 14=true := g47P7_0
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
  · exact g47B4
  · exact g47B5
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
def g55Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffff3fe7e3e6fdeec7,0xfffffffffffffffffffffffe01a160acc76847),(0x1c87ffdfb7a7f78,0x18a88ec287c2e38),(0x1f0783fffaf5dbc,0x357513d7ab5598),(0x0,0x0),(0xffffffffffffffffffffffffff803e1fcd8397,0xffffffffffffffffffffffffeede7f7b548385),(0xffffffffffffffffffffffffffffc013f2b26b,0x1f77f9b87929262),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(32,4,8211,0,4),(16,2,4133,0,4),(0,32,65559,0,4),(0,16,32807,0,4)]
def g55A : List (List Nat) := [[],[33,84]]
def g55D4 (j : Nat) : Nat := 0xd554c210435553c4010
def g55D5 (j : Nat) : Nat := 0x402310880200c84040044198a953e545153060a802a2828500bfa82877c5050efca120df54241bf280437d50086fca5185f14930bf296217c52c43baa6085f94810be29021f421043ee20085754c10
def g55H5 (j : Nat) : Nat := 0xc0002d000
def g55D6 (j : Nat) : Nat := 0x60a1084190120588810fcb613cf000fd43fe41fc21fe30fd30ff10fc10
def g55H6 (j : Nat) : Nat := 0x479000000000001b2000000000000000000000000000000ac00000000001ec22e3406000000000000000000000000000000000000000000000000000000000000000000013800000000001af0000001a7000000000000000000000000000000020c00000015200a000000000000000a2001859400000020
def g55D7 (j : Nat) : Nat := 0x205f
def g55H7 (j : Nat) : Nat := 0xadb9000000000000000000000000000000000000000000000000280000001a0000000000a10000464400e3d5000022000000e0ab00
def g55L : Nat → Packing
  | 4 => (2,3,2,0,0,0,0,g55D4)
  | 5 => (16,2,2,0,0,7,0,g55D5)
  | 6 => (7,1,2,0,0,6,0,g55D6)
  | 7 => (1,0,2,0,0,0,0,g55D7)
  | _ => emptyPacking
def g55I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 9 0 6 1 1 g55H5
  | 6 => lookupWord 3 109 2 9 4 1 g55H6
  | 7 => lookupWord 2 55 0 8 3 1 g55H7
  | _ => fun _ => none
def g55 : Forest := ⟨55,7,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P4_0 : block g55 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B4 : block g55 4 0 2=true := g55P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P5_0 : block g55 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P5_1 : block g55 5 1 15=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B5 : block g55 5 0 16=true := (@block_merge g55 5 0 1 15 g55P5_0 g55P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_0 : block g55 6 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B6 : block g55 6 0 7=true := g55P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P7_0 : block g55 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B7 : block g55 7 0 1=true := g55P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact g55B4
  · exact g55B5
  · exact g55B6
  · exact g55B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 8 := lower_forest (g:=g55) (i:=0) (hints:=105896714439174) (before_sound K47 V47) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K47 8 [(55,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V47 low55 (by decide +kernel)
def g61Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffffffe07ffdaf,0xffffffffffffffffffffffffffffaae0385d27),(0x0,0x0),(0xffffffffffffffffffffffffffffe63ffe067d,0x7e8df6026c),(0xffffffffffffffffffffffffffff87ff9ecaf3,0xffffffffffffffffffffffffffff85768dc0d3),(0x783fe3f75c,0x517b4be718),(0x7fc003fbd2,0x7f9c73bad0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g61C : List ColumnInfo := [(0,16,32813,0,4),(0,36,73753,0,4),(32,4,8217,0,4),(0,8,16437,0,4)]
def g61A : List (List Nat) := [[],[67]]
def g61D4 (j : Nat) : Nat := 0x5794c20
def g61D5 (j : Nat) : Nat := 0x88401090fc32ff20fc20
def g61H5 (j : Nat) : Nat := 0x34000
def g61D6 (j : Nat) : Nat := 0x5889f
def g61H6 (j : Nat) : Nat := 0x190180000000007a00000000000000009004d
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
theorem low61 : Lower true (varsX 61) (graphGoal 61) 7 := lower_forest (g:=g61) (i:=0) (hints:=317003619631116) (before_sound K55 V55) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K55 7 [(61,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V55 low61 (by decide +kernel)
def g4157Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffe1e11e437,0xfffffffffffffffffffffffffffffe0214a015),(0x0,0x0),(0xffffffffffffffffffffffffffffffe01e1a8b,0xa0a),(0x3e3c9e4,0x48a340e0),(0x103fc3548,0x1935cb500),(0x1fc0027f0,0x1fd8905e0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4157C : List ColumnInfo := [(33,0,4124,0,4),(24,0,4133,0,4)]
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
theorem low4157 : Lower true (varsX 4157) (graphGoal 4157) 7 := lower_forest (g:=g4157) (i:=0) (hints:=35459384475652) (before_sound K61 V61) g4157G g4157T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4157 := extendKnown K61 7 [(4157,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4157 : Known true K4157 := extend_ok (m:=4157) V61 low4157 (by decide +kernel)
def g16439Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffc7f08dca5,0x1085884),(0xfffffffffffffffffffffffffffffda00f2b1b,0xfffffffffffffffffffffffffffffd2401020b),(0x2c0f1e6d8,0xc850a450),(0x0,0x0),(0x300fe11e2,0x211ae11a0),(0x3ff001364,0x3fec5a360),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g16439C : List ColumnInfo := [(1,32,81942,0,4),(48,0,16391,0,4),(4,0,16435,0,4),(2,0,16437,0,4)]
def g16439A : List (List Nat) := [[]]
def g16439D4 (j : Nat) : Nat := 0x57d4d21
def g16439D5 (j : Nat) : Nat := 0x2043fd21
def g16439H5 (j : Nat) : Nat := 0x28000000000
def g16439D6 (j : Nat) : Nat := 0x7209f
def g16439H6 (j : Nat) : Nat := 0xa00000000
def g16439L : Nat → Packing
  | 4 => (1,2,2,0,0,0,0,g16439D4)
  | 5 => (1,1,2,0,0,0,0,g16439D5)
  | 6 => (1,0,2,0,0,0,0,g16439D6)
  | _ => emptyPacking
def g16439I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 8 0 6 1 1 g16439H5
  | 6 => lookupWord 1 8 0 6 1 1 g16439H6
  | _ => fun _ => none
def g16439 : Forest := ⟨16439,6,fun i => g16439Y[i]?.getD (0,0),g16439C,g16439A,g16439L,g16439I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P4_0 : block g16439 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B4 : block g16439 4 0 1=true := g16439P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P5_0 : block g16439 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B5 : block g16439 5 0 1=true := g16439P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P6_0 : block g16439 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B6 : block g16439 6 0 1=true := g16439P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439T : checkedTables g16439 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g16439 0 0 0 = true)
  · exact (rfl : block g16439 1 0 0 = true)
  · exact (rfl : block g16439 2 0 0 = true)
  · exact (rfl : block g16439 3 0 0 = true)
  · exact g16439B4
  · exact g16439B5
  · exact g16439B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439G : graphValid g16439 (boundsBefore K4157) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low16439 : Lower true (varsX 16439) (graphGoal 16439) 7 := lower_forest (g:=g16439) (i:=0) (hints:=35321811304962) (before_sound K4157 V4157) g16439G g16439T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K16439 := extendKnown K4157 7 [(16439,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V16439 : Known true K16439 := extend_ok (m:=16439) V4157 low16439 (by decide +kernel)
def g32815Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffffc7f025dd0b,0x3021d902),(0x3800fae36c,0x188061612c),(0xffffffffffffffffffffffffffffcc1f3f2ab1,0xffffffffffffffffffffffffffffc5051c0211),(0x301fc2d4d4,0x223a8294c0),(0x0,0x0),(0x3fe002179a,0x3fccd62698),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g32815C : List ColumnInfo := [(8,0,32807,0,4),(1,32,98318,0,4),(33,0,32782,0,4),(2,0,32813,0,4)]
def g32815A : List (List Nat) := [[],[49]]
def g32815D4 (j : Nat) : Nat := 0x57d4d21
def g32815D5 (j : Nat) : Nat := 0x88401090fd31ff21fd21
def g32815H5 (j : Nat) : Nat := 0x20000
def g32815D6 (j : Nat) : Nat := 0x5889f
def g32815H6 (j : Nat) : Nat := 0x30000012800000000005a00079000000000000000000000
def g32815L : Nat → Packing
  | 4 => (1,2,2,0,0,0,0,g32815D4)
  | 5 => (3,1,2,0,0,4,0,g32815D5)
  | 6 => (1,0,2,0,0,0,0,g32815D6)
  | _ => emptyPacking
def g32815I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 8 0 6 1 1 g32815H5
  | 6 => lookupWord 1 27 0 7 2 1 g32815H6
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
theorem g32815P5_0 : block g32815 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B5 : block g32815 5 0 3=true := g32815P5_0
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
theorem g32815G : graphValid g32815 (boundsBefore K16439) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low32815 : Lower true (varsX 32815) (graphGoal 32815) 7 := lower_forest (g:=g32815) (i:=0) (hints:=35184640788484) (before_sound K16439 V16439) g32815G g32815T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K32815 := extendKnown K16439 7 [(32815,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V32815 : Known true K32815 := extend_ok (m:=32815) V16439 low32815 (by decide +kernel)
def g65567Y : Array (Bits × Bits) := #[(0x1e6e733cda4ce,0x2300008d0086),(0xfffffffffffffffffffffffffe19dcccfa8b55,0xfffffffffffffffffffffffffe58c810708151),(0xfffffffffffffffffffffffffe1d18ec3278af,0x1a330e482788e),(0x16c272c13d7b8,0x446f8a12c638),(0x18e043f247f72,0x19c963f203f60),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g65567C : List ColumnInfo := [(1,16,98318,0,4),(2,4,73753,0,4),(1,8,81942,0,4),(4,0,65563,0,6),(8,0,65559,0,4),(16,0,65551,0,4)]
def g65567A : List (List Nat) := [[],[67]]
def g65567D3 (j : Nat) : Nat := 0xa1681dcb6550c43a1581dcb6550c43a0d82dc76550c43c17719c76550c43a0f8550f6254443
def g65567D4 (j : Nat) : Nat := 0x760eb040020c1013b40b400000004c00200000000000000000000064c0013006024eb8ecaa188787dcb6550c43c3ae5b2a8621e1f71d954310f0f38ecaa1887875c76550c43c38e3b2a8621d1f7550d5210e4fbb2872888747dd54394443b2ee2a1ca221c9f7650d5110e8fbaa86a888765dc54354443d1a87b12a221d69701895110e4fbb28621c4347dd54310e2193eeca188690e1e6550c4348697b92c22a261c59c454cc530e2ae22a6629861c5498e214c237baac221e41395c46510d208d8eab0886906c8535804348275b8ac021a413a5c064cc520b92e021e629056a7510d20442b4ba88690221785c44348110
def g65567H4 (j : Nat) : Nat := 0xd400610082000000000080008300000000
def g65567D5 (j : Nat) : Nat := 0xac112b0030010b30410821410031010c114314200315b0801050410440820c10030830020c10030400820020c10800c1080105102081042003ec40030010020830800fb0028703c810b44b14a2e8b40f03c2d078331f21e1e6750ba2d0de0f0b42d0b42d0b45283c4b1bc2d0b42d1b02d1b04b0ba0f03c529982d1805883c5583c5583c5594a2d03c2d0b41e0b42d0b42d0b44e03c2d0b42d03c2d1384e12c2d0b40f0b40f11a2d1083c0de378cc2d03c0f0ba2d0b4258841803c1e078180480f02a04800e750d5210f9d4394443e750d5110eef6254443dbd895110f6c62544439fd815110e7f61540439f58254cca7d60953319f58054cc6dd65d0f31b758043cc79c43d0731d7994434c6de63d0531e710f414c67c6550531b718d414c79c43505319f582540c67d6094e219f596438873e5490e21e7d0e438867f6550e219f594438879d4310e21bd584438867d6014d219f996434879f4390d219f195434875c5350d219f994434879d4310d21bd584434867d61153309f596218c27f6548630b718d218c27d6115130cf588544c33e6115130cf584544c27e65d0930b798f424c27e65d0530b798f414c27e6510530b798c414c2f96010530d7997314c35c54cc5309f996214c33f5488530cf152214c2de63885309f195214c33f5448530cf151214c3776254430dd589510c27d6588430cf952210c33d5488430dd546210c27f6548430cf951210c33d5448430dd545210c2ed6110f20bb99331c82ec64cc720f310f31c82ee640c7209f99443482f96010d20bb99053482ee6510d20bb19443483cc5310d20bb58443483e96010d20bb99331482ec64cc520f310f314827d6510f10bd58443c427e6510d109f59443442f56110d10be58043442f960cc510fa94d20443e85348110fa10d204429f6550c43a7d854310f1c54cc530ba580434821f6550c43
def g65567H5 (j : Nat) : Nat := 0x600628003a1817726002107c620ac66c58000000034d800f0305800000000e6000000d080010e788001e1c000003220380000f001a5400000001c49c18000000024ef9f000c2400186a340000070c000000908000000000000000104001000a156780050d0b3c122
def g65567D6 (j : Nat) : Nat := 0x2b08a011042ac2011062080188040ca22064104a0166209402cd6200451840194620102304440c220064184329040106120842804194400c051063088318021906208851126008c520820148208a11100290220c9b080428c4408a418440149301422905b080a3146101052040210201104214610086184a210800884200a110a008842904098462cc0408a524c4008c51882400c02083184401062094029420d885080418762008114c020413108098822140408859844010020865004821562004428c20110628c2020860896010410064d80308820176213620060084200430802e0dbb3646b3d3da27354aac978b30bd17be777ae4db44b966a5558095545e9656baad50696064a2f3f66ccba9552aa45c764e31712143d83cffd7e0647b6ef1d13886c8191a533062c4697e2b95b0ae54aa714b890911a043de754dd9a130e5a09c94e272468800101b82e04f08906a1d0320000c80001a84a06a0d40000006a0940000002000000000fea9087fe5110ffaa221ff54043ff2a663fd54cc7fe8398ff54331ffa0a63fd414c7fc8710ff50e21fe21c43fe43487fa8690ff10d21ffa1661ff41cc3f883987f88730fe90e61fe218c3fa43187fd0930ffa0a61fc414c3fc42987f48530ff10861fd210c3f886907f10f10ff29a21fc53443f886887fcc510bf29c877d5190efea2a1df54443bea80877e54ccafaa1995f15132bf2a6637c54cc7be8798f710f31bea86637e548c6f8a898f710d31bf2a0637e530c6faa018df94e21bea84437c53486fea090df15330ef98e617d518c2f8a8985fd4530ef98a617d510c3d887907bcc720f618e417c53483d8a6907b10d20f798a417e53c43de41885f54610bf29a217c53443de40887b48110cfa1c879d4310e7ca918cf55231b7a92636d528c27ea8984f151309f2a0613d540c2daa4185d94430baa88616d52882daa5087a48210f4902215e53042baa6085b54810
def g65567H6 (j : Nat) : Nat := 0x832000000000000000000000000000000000938000000000000000000000000015000f5995700000032c00000000055500025d000000000000000000000000000e5100000052b000000ab7000000000000531b28a0100041200000000005200086400000000000000093b000606000000d4620c43410f00000082100062a000e2700053c111000000394d22000e4e000000000e10635000000186465000914fd9000000000000000000000000e0300000000000000000000000021e000933f3d00014d000000000000000000a2e000e40000000000000c25000000000000542f4500013a00000000000000000000000000000000000018f000000000000000000000000000e02000000420000000000d30000c0b000000558000000000000000000000000000000d87c3600000094a00000000000000000035a000000000000000f610d580800004c2090000007540000000005470008240000000000d6000000b1a000317000000000000000000000000139000000000641c26719350b2f000000db3000fce00081b000f37963f2914f45ec62156000000e0e03f24800000040500081d00000000000000091f00051c644f04c13000000000ab590750091895395f85b90a000a49000000000000643000c160000007c4a6000000000000032d00000000000000000040d0000000000000007b200000000094b000d2300093e00000000000000000000000000089b000ad315c00053a3a400012014700010701
def g65567D7 (j : Nat) : Nat := 0x2964028d9008a296403021908a09642280906616242821088406221900883604218d900a46022100876420211806642025b2ad388f3ca08f26c30958964019900661f1407c00140002c00fe43fd43fc43ff32fd32ff31fe31fd31fc31fe21fd21ff30fe30fd30fc30fe20fd20ff10fe10fd10fc10ef20ed20
def g65567H7 (j : Nat) : Nat := 0x41ad2304f80000000000000000000069b7e6c318000000000a46a680076491d800114000000307dc080000058180000000000000000000010500000000020f80066500000006400000014df9d00000014e8007edbaf21100000072bbad80ba2d390e80d1ea1360c80000006cf1900024f00000069492e80020654b8000000000006ac80000200000000000000000071c02a14b000710304b6584139f00031258996b5a180000000000022230e303fe00000000000938007ab0002a98000002e1800000000322c1f96381688ed8a8000007830003698000000000006e100010b00068d80018f00000000000035a1d8000597800000000488d18de84a879726300000001cb290002561a88000000000001a0adaf82800000411f1bd0a0004e8800626000499e016a162f8000005080000000003b0bae60c6e7d5560d2164958000000000000005200000858000000000000000007005a7986f2c01e0000000000006070005097840006a582aca3d25512d4d0000000000007671e961800000013100002480000062700000056600000039a0007150005300000000001d0644110820008010842130c61580a008842
def g65567D8 (j : Nat) : Nat := 0x183f
def g65567H8 (j : Nat) : Nat := 0x2b20032a00000003880000000000000000020f0000000000000000000000000000008c00000355000000024b0000000000000002bc00000000000000000000000000000000000000000042800f08000000000000000000000000000cd80000000000007169400000000000000000000000000000000000000000cc000000000000000000000040c0000190b3000f040000000000000000000000c380000000000000000000000000d6003ee0030d000a8e4c0000000002c7002a9e44000003100000000000000000000001c900000000000000000000000000000000000000d20000000000200000026b210000000000000000000024600000000000028
def g65567L : Nat → Packing
  | 3 => (5,5,3,0,0,0,0,g65567D3)
  | 4 => (34,4,3,0,0,6,0,g65567D4)
  | 5 => (102,3,3,0,0,10,0,g65567D5)
  | 6 => (100,2,3,0,0,11,0,g65567D6)
  | 7 => (23,1,3,0,0,9,0,g65567D7)
  | 8 => (1,0,3,0,0,0,0,g65567D8)
  | _ => emptyPacking
def g65567I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 17 0 8 3 1 g65567H4
  | 5 => lookupWord 7 79 4 11 6 1 g65567H5
  | 6 => lookupWord 23 358 4 12 7 1 g65567H6
  | 7 => lookupWord 27 277 5 12 7 1 g65567H7
  | 8 => lookupWord 6 211 1 10 5 1 g65567H8
  | _ => fun _ => none
def g65567 : Forest := ⟨65567,8,fun i => g65567Y[i]?.getD (0,0),g65567C,g65567A,g65567L,g65567I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P3_0 : block g65567 3 0 5=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B3 : block g65567 3 0 5=true := g65567P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P4_0 : block g65567 4 0 34=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B4 : block g65567 4 0 34=true := g65567P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P5_0 : block g65567 5 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P5_1 : block g65567 5 1 4=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P5_5 : block g65567 5 5 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P5_53 : block g65567 5 53 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P5_101 : block g65567 5 101 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B5 : block g65567 5 0 102=true := (@block_merge g65567 5 0 5 97 (@block_merge g65567 5 0 1 4 g65567P5_0 g65567P5_1) (@block_merge g65567 5 5 48 49 g65567P5_5 (@block_merge g65567 5 53 48 1 g65567P5_53 g65567P5_101)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P6_0 : block g65567 6 0 20=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P6_20 : block g65567 6 20 44=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P6_64 : block g65567 6 64 36=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B6 : block g65567 6 0 100=true := (@block_merge g65567 6 0 20 80 g65567P6_0 (@block_merge g65567 6 20 44 36 g65567P6_20 g65567P6_64))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P7_0 : block g65567 7 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P7_2 : block g65567 7 2 21=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B7 : block g65567 7 0 23=true := (@block_merge g65567 7 0 2 21 g65567P7_0 g65567P7_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567P8_0 : block g65567 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65567B8 : block g65567 8 0 1=true := g65567P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567T : checkedTables g65567 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g65567 0 0 0 = true)
  · exact (rfl : block g65567 1 0 0 = true)
  · exact (rfl : block g65567 2 0 0 = true)
  · exact g65567B3
  · exact g65567B4
  · exact g65567B5
  · exact g65567B6
  · exact g65567B7
  · exact g65567B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65567G : graphValid g65567 (boundsBefore K32815) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low65567 : Lower true (varsX 65567) (graphGoal 65567) 9 := lower_forest (g:=g65567) (i:=0) (hints:=68854219266) (before_sound K32815 V32815) g65567G g65567T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K65567 := extendKnown K32815 9 [(65567,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V65567 : Known true K65567 := extend_ok (m:=65567) V32815 low65567 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[(0xffffffffc1fbfd8033fc9935c07cf45f9f847d,0xffffffffc04a198011bc98101015745d0f005d),(0x3fc5878fcc78e65b6fb7ffb09a7ed2,0x1087874450e3430810ad20923692),(0x36060670ff8ff6fadd83635f62ff06,0x1aa23030bb0d10b8c587025640fd02),(0x3807f87f0ff37b88b2f059e37551f4,0x3f4de85a0ee32b0eb26259837140e4),(0xfffffffffff8007ff0077ce47ea84cace2a9fd,0xffffffffe5fd4f6de0b2cce57da844a8a28975),(0xffffffffffffff8000047f376bcf8e22ed4b2b,0x3fb7f67eff4c77376bcf8a22ec4b28),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(20,1,2090,0,4),(24,2,4133,0,4),(1,48,98318,0,4),(1,40,81942,0,4),(2,36,73753,0,4),(32,4,8219,0,7),(4,32,65563,0,6),(33,2,4124,0,4),(8,0,55,0,8),(16,0,47,0,9),(0,16,32815,0,7),(33,0,30,0,7),(40,4,8211,0,4),(33,4,8218,0,4),(2,0,61,0,7),(0,8,16439,0,7),(2,16,32813,0,4),(48,8,16391,0,4),(0,2,4157,0,7),(32,0,31,0,10),(0,32,65567,0,9),(2,8,16437,0,4),(4,2,4153,0,4),(48,4,8203,0,4),(4,8,16435,0,4),(8,16,32807,0,4),(48,1,2062,0,4),(48,0,15,0,7),(48,2,4109,0,4),(34,4,8217,0,4),(33,8,16406,0,4),(33,16,32782,0,4)]
def g63A : List (List Nat) := [[]]
def g63D5 (j : Nat) : Nat := 0x60800600083eea580200764c941e2ae89746006218131e2a28974600621813183dea581204764c94083bea582208764c540c3a2617650d71c8220837ea58320c7650520
def g63D6 (j : Nat) : Nat := 0x328101c0308110411008204403081c00c2030101c1040100410080d0417010205c100c100810400208000c1101c312092c11c120923824a31126c548e40a04242209048241209048e81215048446c15048c85c0913c24120911c2412090a8243a090482412190a844120a84824120904824120031f701400ec992838f980200764c941c5eca10cb8064a0d2fa5b825d0604c697d2c412e8302635b6912097418131c5fcc2e8310c098f2be4974188604c795924ba0c430263cb9746006218131c7cba300310c098cbe64086508604c61ff2cc00e4a08634dd9020b764c431c6fbb3012126218dae6508058d600861fb2f40ec6312818f781a04764c940c7ac09023b264a06ade44864c9415035692243264a0a818bd84a08764c540c77c15043b262a062f610821d9315031db04410ec98a818f876600724c540c7a3b50231262a063761f631883150393f263b28690a814bc965cd4108540c764b70e90842a056ee4d415c0215029f12c98ae010a818ec96e1d2108530c6fcb70e98863904faa62435c7208839d2ed21ae3904413e89850d71c8220e74bb286b8e41104fae6173907208827d130b9a8390441aeb985db31c8220d75cc2ed18e41106ba261764c7208835d730bb063904418df83a0c7650520c6ec19063b2829053ee41841d9314831dd0c39662a0241ce4721873150120c76430e498a8090637a1b730c5404831bd0fb1862a02411ed981c83150120a5fca3073b4428868f616831c96404317f30b24e5988214be97209644c410c5fcc2c8392620863ee6376909100431f731bb464880218b9746006218131
def g63H6 (j : Nat) : Nat := 0x400000000008286000000000051b3000000950000f00000
def g63D7 (j : Nat) : Nat := (if j<2 then (if j<1 then 0xf80dd92108737dce6358021c7f751cd60086af61073580218fc874c9619023fe1d63886408fc8758d21903375cc63189408fe869c6325023f219718c9408fe861c53250337d8e710c9408fc865c432502bda0763d8540af68118b615023fe1d32d8540af4814cb61502bd6076318540cdd7318c61502bd6046318540af581188615023f61c32185409be87cc941502af2193250540bb4814c9415026fa1c3250540abe860c941502eda043250540bb9800c9415023f61c62cc5409bf8750631502b7a1b318c5408fe869d9315032f610764c5408fe8718931503371da314c5408fd87188315026fe1d410c5409df874c431502b7219310c540db9415c0315023f61f63885409bf8750e215023fa1f6348540cbc7650d215023f21973085408fd87d8c215026fe1d4308540cbe7650c215026fe1d41085409ef8748421502bb2192108540cfb635c0215036e50d7008540db9415c0215023f21d61503308fd869c6428c23f6187150a309f9801c5428c23f61872506309f9801c9418c23fe1d63886308fd869c6218c27e60271886308fc8758d218c33ee197008630d7b855c0218c33e5917008630bda8190b308c23fa1a71909308fc865c6424c2bda0462d8530af581188614c23fa1a76505308fe87189414c32f1da41505308ff87592214c23f21d64485309ef87484214c2bb21921085308fe86dc5404c23fa1f6150130abc86505404c2afa0b7159030abe821c5640c23f61a71908308fd861c5420c2bda0642584308fd861c9410c23f61a7188430cbd649c6210c23fa1f63507208fc8758d41c823f61f64cc7208fe87d9131c823f61f640c7209df874c431c823f21d61503208fc8758530c83bae0d76c8220ee8835db20883bae0576c8220ee8815db20883ba5da43c8220ee97650f20883ba5da41c8220ee97650720883ba5db31c8220ee9768c720883ba5d931c8220ee9760c7208823f2197190d208fe86dc543482bd6064318520af78150c614823f21973905208fc865ce314823f219744c5208fe86dcd40482af21943501208fe86dc5404833b1c86150120cf77118540482af21941501208fc865c7304823fa1b714c120cec72185304833ddc4614c1208fd861c5430823f21d6350420c7d855d8310823f21d6348310cf5641c5328433ee19700ca108fc874c961843375cc63189108fc865ce424431f1db654c9108fc87591324423fa1b7350110abc8650d404423f21973c8110abe82dcd64042afa087359010e3d851c9640423f6187250c108ff87593320432fe1d64cc810cbf87592320423f21d644c810cbc87591320433d593714c8108ff87590320432fe1d640c810cbd649cb310432f590724c410cfb84dd9100433ee0f7644010cf882dd9100433edda4244010cfb768c910043275937348430ce9765c7208832d593714c810 else 0x29d8315033f9db620c540edf63d88315027f61c620c540cfe7618831503b7d8c620c5409fc865ce215033f9db63885409fd8718e215033f9d86388540ddd7318e21502fd6046388540eef6318a21503bb18c6288540bbf83506215036f5cd4188540afc864c6215033fe0c7648540cfd831d9215033f1db6348540cfc7618521502efe0d4108540dbd73504215027f61f3108540cfe76cc4215027fe1d3108540afc864c4215033f9d93108540dfb315c0215037e4c57008540cfd845d8218c33f9d97218530eed72188614c33fe087650530cfd821d9414c33f1db7250530afc86506214c33fe107648530cfd841d9214c33f1d86148530cff845d8210c33f6117608430afd861c543c827fa1e4358720ddf7390d61c827f21d43587209ff8758e41c82fde056390720cff76dcd41c82bf6187350720cff761cd41c833f1d873507209fc8758d41c82fd2056350720afc8758d41c83b71cd6350720afd80d9331c827f61e41cc720afd80d9231c833f5cd648c7209ff8758631c827fe1d418c720aff8650631c833fddb744c720cfc76dd131c82bf603644c720afc8759131c827fa1e414c720cff7690531c82bf603640c7209ff8750431c82bfe19410c720cfd7650431c833f58f7150320ebd6350540c827fa1f31503209fe878c540c827f21d31503209fe870c540c8377dcc3150320fea439c720883fa50e71c8220fea435c720883fa50d71c8220fea7390720883fa5ce41c8220fea7350720883fa5cd41c8220fe974cc720883fa5d231c8220fe9744c720883fa5d031c8220afe861c5434833fe0c7650520cfe831d9414833f60c7650520cfc831d9414833f1db7350520afe861cd414833f1d87350520afe87d8d41483b71cf6350520cff645ce314833fe10764c520cfd841d9314833fe00764c520cfd801d9314833f1db744c520afe87d91314833fd8f7150120ebf63505404827fa1f3150120afe86cc5404837b1cb3150120ef461cc5404827fa1e3150120dec728c5404827f21d3150120afc864c5404837b1c931501209fe870c540482bfa183150120ddf730c540483b7d8c3150120dec720c5404833fe11760c420cfd845d8310827fa1e424c710cff841d9324433f610764c910cfd849da214433f60e7688510afe868c720443afa0c7259010ebd831c964043af6047259010cff845d8320433f611760c8109fe878c941042bf61a3250410ebc8259331042bf61a42cc410cfd7690b31043af209644c4109fe8790931042bf61a424c410cff7690931043afe0d64c8410ebf8359121042af6107158032cdd7318c625063f219700c941cdd7318c60506be6006318141af980188605072f5d06218131af980188604c73720b764c431cdf80dd9310c737dda424c431e9d6498d43087a75916350c21cef84dd9210873be0f7648421ce) else (if j<3 then 0x8f9c3decf633d8cf4b3ccc91e3c6cf1b3bc4ec73a74e853900e2837d4d38375091e34e0dbc366cd713540d380d80d2033d8a2333544d132acc8a31a4c5130e4c182fdc9a20bb8bd6219cbb52e08b612d24b312994327111c3b12c1caef2b5cabf2a54a7d299445f2910a23282c9f3219c9d226e89a2260496024d891e23d08ca228087f219c83420047141f387a41dc473e1c506e11a9467218d861517d05d316c8591159c53d144c24613a44d112e4498120045f111c44710983fc0f243b10e4037800e43600c9c0390cfc3270c182ee0b1028809782460894204076800000001c2066016e053412303c00c6024c07201440390060000ebd841c5600cb3fd8d70d8941edd7318c625073fd8d7018941cfc635c0625067f219708c941cff801d9325073fa00764c941cfd801d9325073f200764c9419fe86dc132506ef6023290541afd83d8b60506bf21932d8141bf4814cb605073f18e72181419fd878c860506bfa1a3218141bf9808c8605067fe1d3218141afc864c860506fd2053218141bfb804c8605075fe157090b31d7f855c2428c76f5917090a31cfd63dc1428c67f6007250631bdd8090b318c67fe0174d8931cff645c3624c67fe017418931ebd74d90624c73fd9170189319fd801da424c67f2197090931d7f855c2424c67f60076509319fe86dc1424c6f7602428c531afd84d8b604c67fa1e42d8131afe8690b604c6fe60242d81319fc8750b604c6fee0142d8131dbf825d0604c76f2097418131cfd74188604c7be60062181319fd87908604c6bfa1a4218131bf980908604c67fe1d4218131afc86508604c6fee014218131d7f855c2420c67f6007250431bdd80909310c73f58f7050621aff8059331886bfe01644c621aff8350560886bf6133158221aff844c560887afdd16458c21bbd841c163086bfe0164cc421aff8059131087be2016358021aff83505600879fdd73158021afd84cc5600879fdd53158021aff844c560086bf60763d8940afe81d8c62502bfa046318940cfc639c4625027f21971cc940cff811d9325033fa04764c940cfd811d9325033f204764c9409fe86dc5325033f5cf62d8540afd8318b61502bf21932d8540edd7318c615033f9d97218540eed72188615027f61f3218540afe86cc861503775cf3218540bf581cc8615027fe1d3218540afc864c861502fde053218540cfe76d8b315027f61c62cc540cfe7618b31502f760c62cc5409fd87187315027f219738c540cfe76d8a31503b7d8f628c540cfe7618a31503b718c628c540cff821d9315033fa08764c540cfd821d9315033f208764c540cff76dc9315033f1db724c540afe861c9315033f1d8724c540bf9801c9315033f9db624c540cfc76d89315027fa1c624c540cfc7618931502fda04624c540cfc76185315033fe0a760c540cfc8 else (if j<4 then 0x3884a0680c0e201822030b08030805f30b00550100611870884020b0440801080a032584035280425292802183020000189f30a80030800420b84020b8100210124c150006070200020201c00030c2c150106000104000a84070c00830600800181000150c2a040007c803010961a1408100006020004150b04010b8082c20082a10594a10054a101002070a88070a84070004150000830081c201e2c02100404103004160c020708000c081a0c080615088003000100411102c15082e110105840b8308c101020010b0104068040e18041a101c08000c034503810000c068a0c018340004140e04000084038340800010a0d0600c00041418030001c4010001886038a85068083000020c03010003007142e02068310c04180e100606150801c30383020180c0e100c06190206110101006200c2cc501080702064062030061003881000040c0004070186830000c2000540e185400100c04040c0c04038084f48300404018a000384040800c30300420080020029402180c00100004010c000d080e040186440001006018519860680c080010040108940102060d020643038100003101a0108074b2500440e80800191004070a86029301006205808020084050b0100203100602008102c281c02020c0e010186010184000383430200c20d82d7bb58ed39b41acf73144c51b2eec882d26c703144c513deec58574ac373144c51b012be33146bc2af098303146ba15809de2ae00c51ada2b3e7789830ac76af31202adbaac6a90a9e2a6066b6a607c82a36a80e9eb544a9caa59e9a9a622967a4f69015808c51a35dde200e5dcaa2fe8a7a2199bca194c39a0ee8119fc27c69e94fe79dee74886ba532580a71e9bae6af94c803945fe67c996cfe798e824698666015b5e5a496f25a49632574950491e94ca51a3d2cb49939e4b4922a47290fe40c8f8a3b800023858d922988d314fa8c6630a8bca2da8ac22982d2626e88ee211661a1f9873e1ae6962196861e16600e598684f2124849210383ae0ca0e4208e819203a801d9957f51faa2d24fe77e48fe77dc4fe7574824609195d209183067d41f387c81f087a7def07729ecf7729eb77a7de8779bde4e7891d767890c517831d767729dca66f1de266b5d767729d9775d9d4c38a0f1b74add0a73a5cbf7231c74714dc3b7069be76ef5b9c6dedb513144c513145b306c619956655adc6ac80396a69a706619a5853e9a4068359f567519bc66b5995661995c64ed91a63e58cf62b987b61218305fd17ca5e3976d5ce97105bbd6d709196b65a5567459956445869602091824657855d2565957553e954b54cd51253e94d052bd485516d43121fd4104f993bc4e493684cd530b4ba8b614add2844944fe748791e20c9c2ee472919745fd15e44d111343c90d1111d09e41f4a7d414d0203ffcfe73f1 else 0x100c0218300c104404010c0811018001802141808000202089280830000204010445017cc206818201228001804228a0000c5008442018442e020c22010186030104430881820000c04111022000106000383006200fe6100822000188110180830b85820100c2008340e03102e04030082228080c10a82e160c0002018600150083000a806184400170108000181e8a26060c110180ad2204404105c2a16a30c030e1c000106020081c2a20ac00040388020e0403020ac00071004110806110300c2020302e04008405039280803100e170200c942aa000070205c06304514070800c50180420181a14100c3019008618020528002280e170200c703e2820a8642022a0203dd03215540a07042203082e110180420284420020080c508818060d100c04080e06018349428440c040080c508918080210224a230344089280606020a002300c31303420081c0c0d018a15040407080c100996f4020404130102540082e101297740301020284420030108160804160100d4a20442c100c2c0c083208082c100c228a0b0404018042019280218400e100406070c0e15088102c0218001545040408858180210181103a282028000e1583040503c180810100c15080802000602008443021a02018342020082038342038442018302210300410101a100822101c06020c22030b80840f01020880c0002101a160800112305c0428101a060c22020685840084006181c19a90c0803d4860d4500f52262c2006026a4501d1820b0100418581a1034060c0c1a0c0b80c042860181701080701810306830301830080701880d01068303b1420001c18030b80860600c00021006c5080002060444018082013a4203809d20c018a0601840c0300c3015a4201020c018403042bd40c87040200404180c04170c2e150606010184022200c00020c2c114500f52281006020880050b80c2c5f500c100081060662c020210320108800200318000c0886170800c00021406e9a58084a5ba404181c04100c04010c080200860401804302038b019983c5804cc03100e0408188a000600040001018080e151806170106015307406205c94105c04030c2e020a16070200c4948642a180be6010008000b008022044000200880c0100430c00400071022020380c4018582207100601020584870580801038a040180420200002190c000d020042028001a04008545060540e00020a060200ad01a14026801043e600181a000a14100b00c0028402c10000e150c0203928404010540018040e000ccc0108060c0880cca101400010806a60200c022064cc0c0380458500400181000100914010c08030022840880c20180002100420100032101c2010180811)))
def g63H7 (j : Nat) : Nat := 0x4b2b180019c8006420018a8000016af4962c000003140000000038a00000000000000000000000000000000000004c0014c800f380000022400000000000000002cd33dc3e0ba0d800921c600040e0000019d01d000001cbe2000000000313000000000000000021b800e4600000000000001c0800000003030000000038538567182400000000003438000000029880000000017800000003113368760000000000000ed5000000000000000000001398400000000725001a780000041e0000073c000000da80000000000000000ecc004b4000e2c5481100000000000000001410000000000000012c00000000000ac00072d00003400000010000000000000000000002201c000
def g63D8 (j : Nat) : Nat := (if j<6 then (if j<3 then (if j<1 then 0x3ec90e61187d821cc2309fee0b22613f9da424c27e3b284984fe76905309f8eca0a613f9db214c37a30e42984fe7688530dd8c510a613f1d9214c27f3b042986f76108530bf2e010a61afdc9640c35e392c8186bf7159030d78e2b20613f5da420c27fbb284185df73508309faed208613fdd9410c2efb9a82185fb70504309faed90861af593210c27ebb442186bd6488430deac3108613fdd9210c35eb2242185df7348430ddcc490861bd985210c27ebb042186bd64084309fae1b26413f5da43c827fbb287904fd76907209feeca0e413f5db31c827ebb463904ff764c7209faec18e41b758f30c827ebb487104ff7650e209faed20c413fdd941882f639283104fd76cc6209faed18c413fdd931882f639263104fd760c620bf2e018c41fa5d320883f539e41107e973c8220fd48790441fa50f20883f538e41107e971c8220fd48390441fa50720883f598e41107ea31c8220fd26390441fa0c7208827f3b486904fc7650d209fced20a413f1d9414827f3b662906f461cc5209fced18a413f1d9314827f3b062906df630c520bdce418a41bdd8431482fcb8062905ec72501209fced98241b7d8f30482f739660905ec724c1209faed21841b758e430827fbb286104fd7690420deac3208413fdd9410837b30a82104fd76cc420dbac7988413f5da310837ab0c62104ff764c420decc2988413f5d8310827eb86c9884fd7690f109feeca1e217edc143c427ebb485884ff7650b109faed996213f5da32c427fbb265884fd760cb10beae2196213fdd941c42fbb8a81886dd63cc310beae3986217ddc530c42fab8e41886ee6248310beee2906213f5da438436eb1c87084ff7650e109faed214213fdd942842fa38a85084fd76cca109faed194213fdd932842fa38a65084fd760ca10bf2e0194213f5da418433fb06ca8867f65d91109fee0b22219fd97634427fb82c68867f6518d109fced21a213f1d9434433fb2ec4884fd70989109fced212213f1d9424427f3b664886ec62cc9109fced192213f1d9324427f3b064886df630c910bece2192217e5c0324427f3b482884fe768c5109fcec18a213f9da214427f3b042885f471501109fced98221b7d8f30442fb38e60885f4714c110bece3902213f1d9204437631240885f47148110d7ee6b2021af1cd640435fb92c8086bc72590109faed218213fdd943042fdb8286084fd76908109feeca10217ddc5420427ebb664086bd64cc810dbac7990213f5da320435eb2464084ff764c810d7ac899021bb98932042fbb8a64084fd760c810d7ac8190213fdd9410427ebb662086bd64cc4109feec98821af591310427ebb642086bd64c84109feec90821af5912104276392c898cfb70591319beec988633bdd92108774bb641104df73591109d8e4b22212fdd16344276392c6884fb7644010 else (if j<2 then 0xdfec610a217fdcd404437fb1a80887bd4350110bfae790221bfd8f20442ffb9a40886ff6348110dfec7882217f9ca43042fe39286086fe4398810dfa8731021bf58e420437eb1a84086fd64cc810dfac919021bf591320437eb2064086fe4398410dfa8730821bf58d41042fe39282086fe6250410dfac9988217f9cb310437f31662086fd644c410bf8e498821bf989310437eb2642086fd63c8410dfac890821bf58d21043fd21220087fa32440109fae1314873f5c26190e7fb82c321cfd70189439fae1b0a873f5c06150f3ebaec0a1cff7058e429fae130c853fdc16190b3fbaac1214fd70d8d429fae1b0a853f5c06150a7fb82c9994fd70987329fee0b0e653f5c3648ca7fb82c9194fd70986329fee0b0c659fdd5608ca7eb86c8994fd70d85329fae030a653fdc1640ca7eb84c2194ff70584329fee0b1c833f5c2629067ebb66520cfd768ca419feec994837ddc5329067ebb06520df5710ca41cfeeab04833f5c3635067eb80c4a0cfe76cc941dd8c5992833f9da325067e3b264a0df4714c9419fcec192837d9c432506deb8482a0cff70593319fae1316633f5da42cc67fbb28598cfd76907319fae1b24633fdc1648c67eb84c518cfd7690a319feeca14633fdd9418c73fbaac118cfd70d91319fee0b22633f5c0624c67f3b48498cfc76509319fced20a636f5d0604c67fb82c818cfd70988319faed210633fdd9420c7773128418cff76504319fae1b26439f59564c867fb82c990cfd70d8f21cfacb31e439f59563c867fb82c790cfd7690f219feeca1e433f5da41c873eb2cc190e7d65583219fee0b24433fdc1638867ebb48710cff7650e21bd8e4a1c433fdd9418867eb86c890cfd70d8d219fced21a43b7d8e434867e3b28690cfe76905219fced18a433f9d8314867eb86c810cff70590219fae1b18433fdc1630867ebb48610edd6390c219feeca18433fdd9410867ebb66210cff764c421cfeeab00433f5db329027ebb465204ff764ca409faec194817e5c0329027ebb663204fd768c6409feec98c813f5d831902fcb8063204fd76c86409faed10c813fdd9219027ebb043205f97008640b7ee2a1a813f9db325027f3b464a04fc764c9409fcec19281b7d8c32502fcb8064a05bf73505409fced98a813f9da315027e3b262a04fe760c540dbec618a817e5c0315027f3b642a06f461c85409fced10a81bb18a215027e3b242a04fe7608540deec210a817e5c0215027ebb485984ff7650b309faed20e613fdd941cc2fdb8283984fd76c87309faed10e613fdd921cc27ebb043985dd7308730bbee6a06613f5da428c27fbb285184fd7690630deac320c613fdd9418c37b30a83184fd76c86309faed10c613fdd9218c27ebb043185f97008630fb48598461f650b308c3ed20e61187d941cc230fb64398461f6887308c else 0xc2feba442986ff6488530dfac910a61fb18a214c3f790c42985fc7648530bfee890a61bfd91214c37eb2242987ed2108530bfee2a02617f1c5404c37fb0a80986fc6150130f7a82a02617f9c6420c2fe38a84186fe4298430dfc84b0861bf509610c37f31482185fc7250430dfcc4a0861bf592210c2ff38c42186fd7608430dfac8108617f5d263c82ff38cc7905fd7198f20bfee8b1e417fdc563c82fe38ac7905fe7190f20bfae321e417fdc543c82fe38a87905fd7498720bfae730e41bf90e61c837ea1cc3905ff7458720bfee6b0e417f5ce41c837fb1c83906fd6390720dfeeca0e41bf1d941c82ffb9a83906ff6350720dfac6a0e41ef90541c82feba663906ff64cc720dfac998e417fdd231c82feba463906ff648c720dfac918e41f7cc631c837fbb263906fc764c720bfee898e417f5d131c837fb2263906fd644c720fbc6298e417f5d031c837fb2063906fd640c720fba6218e417fdcd40c837eb1a81907bd4350320bfee2a06417f1c540c837f30a81906fd6150320f7a82a06417f9c730c82feb8e61906fe61cc320bfee2986417f1c530c837f30a61906fd614c320dfc8730c41bf50e618837eb1c83106fd6350620dfac998c41bf592318837eb2263106fd640c620bfae321a417fdc5434837f218c2906fd4318520bfae720a41bfd8e414837e3b282905ff7350520dfec6a0a417f5d3314837fb2662905fd748c520dfec918a417f5ce314837e3b262905ff744c520bfae898a41bfd9131482feba062906ff640c520bfee6a0241bfd8d40483dea1a80905ff7150120dfec2a0241bf18540483dea0a80905fd71cc120df8c3982417fdc5304837fb0a60906fc614c120bfce3218417f1c5430837f21cc4106fd4398820dfc8730841bf50e610837eb1c82106fe6290420dfac6a0841bf989410837eb2662106fe62cc420dfac918841bf98a310837eb2262106fe624c420dfac818841bf98831082feba4c7885ff7458f10dfc8731621bf50e62c437f218c5886fd4318b10bfae721621bf58e42c437eb1a85885fd74ccb10dfac9996217fdd132c437eb2265885ff7350710bfae998e217fdd131c42ffba243885ff7348710bfee6a0621bf58d40c43dea1a81885fd73c8310dfac7906217fdcd20c437eb1a41885fe7290e10dfc8731421bf50e628437eb1c85086fd6350a10dfac919421bf591328437e992c3086fe6290610dfcc518c217f9c8318437f31063086fd6488610dfac710c21bf590218437eb1843087fa42c4210ff46588421bfd80634437fb1ec4885fd7318910dfec631221bf18c624437f218c4886fd4318910bfae721221bfd8e424437fb1a84885fc764c910efeca992217fdd1324437fb2264886fd644c910df8c520a21bf18a314437e31062885fd7488510dfec910a217f5ce214437fb1c42885fd730851)) else (if j<4 then 0x31bfee0a1063bf90a610c6fe3928218efe6250431bfee0a0863f7909310c77ea0ac018efe4358321dfa86b06437f5c243886ffb828710efe4398621dfa8730c437fdcd418877eb1a8310dff7050621bfae998c43bf59331886feb866310dff744c621dfac898c437fdc1318877f21ac110efd4358221dfa82b0443bfcc5608877e98ac110dfd7090d21bfae018a43bf90f604877ea1ec090efe41d8121dfc63b0243bf0c760486feba4c610efd6498c21bfee8b1843bf59163086febb48610fdd6390c21bfeeca18437f5d943087deb228610fde6350c21fbac6a18437fdcd410877eb1a8210dfd74cc421dfac9988437fdd1310877eb226210efe6398021bfee6b0043bf98d600877eb1ac010eff7358021df8e6b0043bf90d600877ea1ac010efd4158021dfe62b0043bf4c560086ff38e65205fe718ca40bf8e2994817f9c4329037e992c3206fe62cc640dfcc518c81bf989319037f31063206fd6388640dfac690c817f9c763502feb8ec6a05fe7118d40bfae231a81bfd8f62502feb98c4a06ff6318940df8c6312817f9c462502feb88c4a05fe76cc940bfce3992817f5c732502ff38c64a05fd718c940bf8ec992817fdc532502fe38a64a05fe710c940bfae2192817f5cf615037fb1ec2a06ff62d8540df8c5b0a81bf8cb615037e996c2a05fd7318540dfec630a81bf18c615037e310c2a06ff6118540dfc6430a81bf0c861503df99282a07be3250540f7a64a0a81ef0c941502ff3b662a06fc62cc540bfced18a817f1da31503deba462a05fd738c540fbec718a81f718e315037e31462a07bd418c540fbe6318a81bfdd931502ff3b262a05fc764c540df8ec98a81bf18931503ef18a62a05fe760c540fbec618a81bf18831502ff38862a07bd410c540fba6218a817f5cf215037fb1e42a07bd43c8540bfced10a817f5ce215037fb1c42a07bd4388540fd8c510a81ef50621503f790c42a05fc7648540bfee690a81bfd8d21503dea1a42a05fd7308540dfec610a81ef50c21503dea0842a07ed2108540bfce321661bf90a61cc37f212c3986fd4258730dfcc520e61bf98941cc2feba443986fd6488730bf8e2a0661bf98540cc37eb0a81987bd4150330bfce3214617f1c5428c37f214c3186fe4258630dfa84b0c61bf58e418c2ff39483186fe6290630dfac6a0c617f1c9418c37f31283186fd64c8630dfac910c61bf58e218c2ff38c43186fd6448630dfac690c61bf5d8218c37eb2043187f97008630bfce2312617f5c4624c2ff38c84985fd7190930bfae9b0a61bfd93614c37fb16c2986fc62d8530dfc85b0a61bf50b614c2feba0c2986ff6418530df8c430a61bfd84614c37f210c2985fe7690530bf8ed20a61efd92414c37e31482986ff7650530bfceca0a617f1d9414c37e3b282986fc6250530f7c82a0a617f9da214 else (if j<5 then 0x82066c0636061005ea05bc057e0548050204d404b60498047204540436040803da03b4038e03580332030c02f602f602c0027a025c022601f001ba018c016e0138012200e40072004400b600000098004400720044001e0000ffae631283ff4cb60507ff190c0a0ffd3218141ffce121663ff5c242cc7ff3848518ffd7090a31ffae831263ff5c0624c7ff3848498ffd7090931ffc85b0263ff50b604c7ff210c098ffd4218131ffce121063ff5c2420c7ffba2c610ffc7058c21ffa65b0a81ff9cc61503feb98c2a07fd7218540ffe6430a81ff4c861503ffb1662a07fc62cc540ff8c398a81ffd8a31503fe31462a07fc764c540ffee498a81ff1c931503ffb1262a07fc624c540ff8c298a81ffd8831503fe31062a07ff6388540ff8c710a81ffcc621503fe98c42a07ff6348540ff8c290a81ffcc421503fe98842a07fd7418530ffae430a61ff1d9414c3ffb9282987fc6150530ffa8310a61ff185214c3ffb8a87907fc7150f20ffc8730e41ff50e61c83ff21ac3907fd4358720ffaed20e41ff9ce41c83feb9c83907fe6390720ffac720e41ff58641c83ffb9a83907fc7350720ffcc6a0e41ff58d41c83feb2663907fe41cc720ffae918e41ff59231c83feb0c63907fd418c720ffee898e41ff59131c83ff20a63907fd640c720ffac218e41ff50431c83ff98a81907fe3150320ffa62a0641ff0c540c83ffb8a86907fc7150d20ffee6a0a41ff1cd41483ffba262907ff3150120ffc62a0241ff4c540483fe18a80907fe42cc710ffc8498e21ff8c720443fe18e40887fe3250410ffc8598821ff90931042feb86c4a1dfd7018943bfce5b0a877f5c36150eff390c2a1dfd7018543bfce4302877f9c66390afeb8cc7215ff7158e42bf8e2b1c857f5ce6190affb9ac3215fd7498632bfee8b0c65bfdc5600cb7e38ac0195fe7298e41bfae131c837f1c963906ffb82c720dff7058a41bfae1994837f5c232906ffb826520dfe720ca41bfae0194837f9ca609077e992c120dfe7218d41bfae031a837f5cf625077fb1ec4a0dfd70d8941bfae631283bfd8c625077e318c4a0dfd7018941bfae1992837f9da32506fe3b464a0dfd708c941bf8ec992837fdc132506ff39064a0dfd700c941f7c6520a83bfd8f605077e31ec0a0eff62d8141dfe65b0283bf4cb60506feb98c0a0efc6318141bfce430283bf18860506feb848598dff7050b31dfcc520e63bf90560cc6ffb82c518fbd6490a31dfac7214637f5c2428c77eb1a8518dff7050a31bf8e4a0c637fdc1418c7ef2166318dfe7298231bfae9b1263bfd93624c6feb86c498dfd7418931dfec8312637f5c0624c6ff3b48498dfc7690931bfae1212637f1d9424c6ffb828498efc6290531fbc8518a63bfd93604c77fb16c098efe41d8131bfae8302637f9c8604c77e310c098dfd70908 else 0xc2488c484e480007203f9447da47b4477e4750472246f446d646b0468a4664463e461845f245bc45864560452a44f444a64478444a441c43d643a043724334430642c8429a425c422641e841a24174413e40f040ba4074403e40183fca3f943f763f403f123eec3ebe3e903e6a3e243dee3db83d8a3d4c3d163ce03c9a3c643c263bf03bb23b7c3b3e3b003aba3a9c3a9c3a563a1039e239ac3830397e13b615ce393239503932390c38e638e638c838aa3830388438563830380a37e437c637a0377a09d0375437363718371836fa36dc099c36be369036723654362e360035e235c40b2835a635783552352c34fe34d034a23484346634403422331e33fc33c633a833823344331e32f832d232ac327e3258322a320c31e631b8318a315c311e310030c23094305630282fea2fc42f962f582f2a2ef42ece2eb02e7a2e3c2e0e2dc82da22d742d362d102ce22cb42c8e2c602c3209d0099c2bfc08040b5c2bce0b5c2ba8295c09862b720b5c2b542b262b0029ce0c742ada08ee2aac27822a860b5c2a602a2a2a0429ce0c7408040b5c0986275c170c29a8170c0ffc297a27fc295c24cc2926290028e228bc287e2848281a27fc09e60c7427ce27a0085807840c742782275c2736170c0784271824fa26fa26c4269626780784264a0c74261c25e6012213b625c00b28170c0c7421fe243c170c06dc170c243c243c012208ee25920ea4256c24882556252824fa24cc24ae24ae2488170c2462243c240e23f023ca09862394236e2340230a22bc22862258072009860986223222140b5c099c21fe21e021e008ee21ba07202184215e213820f2085820b420862058203220141fce1fa01f5a1f1c1ece1ea8012201221e621e1c1dde1db01d921d6c09861d4e1d28099c1d0a13cc0a84099c09861cec1cc61ca01c7a09e609e61c441c1e016e1be81bc21b7c1b461b281b0a09d01ae41abe1a9016461a6a0c741a441a0e090c19d001220122198a1944190e18e018ba187c186618401822180417e617c817aa178c175e17401722170c16de16a81682166416461620160215ec15ce1598156a1544151e0aa20aa214e814b20aa21474143e0b720858141813f209b209b2085813cc0986098613b613b613a0136a133412fe12c81292125c122611f011ba1184114e110810e210bc0ffc1076104010120ffc0fb60f780f4a0f2c0f0e0ef00ed20ea40e8608580e580e320e0c09d009e609e60dd60da80d720d4406a806a80d0e0ce00c9a0c740c4e0c280c0a0b5c0bec016e08580bc60b5c0b280b900b280b720b5c0b5c0b5c0b3e0b280b0a09e609e60aec0ace0ab80aa20a840a5e0a380a1a09fc09e608ee09d009b2099c09860958093a090c012208ee08d008aa088c086e0858082a080407ee07ee07d007aa078406dc073e0720070206dc06be06a806))) else (if j<9 then (if j<7 then 0x40301071838a52812a01c606020104030718a41d28100c50107040c2c06d1281c10600040aa0a4040d28383470e120701041414001830002010610480c680408500030106101c041039b489b129af49ab69a909a629a3c9a0e99e099b2998c99569930990298d498d498ae98789852982c97f697c097929774974e971096e2969c966e963895f295cc95969558953294ec94ce9498945a942493f693c0938a93640b28932692f092c292ac92869268924a922c0b28920691e091b2918c91669130911a90f490ce90a0907a905c902e90088fda8f9c8f2a8f7e8f508f2a170c8f048ede8eb08e928e648e3e8e108dca8d848d468d008cd28c9c8c6e8c388c0a8bcc8b8e8b588b128aec8ace8aa08a628a3c8a0e89e889ca89ac897e2eb089582eb009d08932890c88e688c0889a887488568838881287ec0f0e2eb00f0e2eb0170c170c87ae8780876261d809d08734870e0ace86c886928654860e85d885aa857c8556852084fa84bc848e8450842a61d8840483c683988372834c831682d882a28264821e81c881920f0e8174170c814e7e7280f880ca808c806680388012099c7fdc7fb67f807f427f147ece7ea87e727e247df67db00f0e7d8a7d5c7d2e6c367cf07cb27c7c7c2e7bf87bc27b847b667b287b027adc7ab661d87a887a5a7a3434d07a0e79d079aa7454796c794e7454791078ea78b478767840780a77c4779e77787752772c170c170c76fe76d876b2767c7646762075fa75d475a67580755a752c74fe74b87454747a7454741673f873ca738c733e730072c2727c722e71e87192713c711e710070d270b4708e706070226ff46fae6f906f6a6f1c6ede6ea86e626e3c6dfe6db06d6a6d246cfe6cc86c926bca6c546c366bf86bca6b8c6b5e46d66b286ae26abc6a766a506a2a69dc69966958690268d468ae6880684a680467be6790674a66ec66be66786652661c65e665b86552652c623c64f664c0647a644c63ee63c0637a633c62de62a8626a623c310061fe61d861aa616c612e60f860d260a4607660403422600a5fd45fae5f785f425f1c5ef65ec05e9a59345e845e5e5e385e125df45dbe5d983f765d6a5d3c5d1e5cf05cca5ca45c865c585c220ace5bf45bbe5b885b525b2c5b0e5ad853145a845aa25a845a565a305a0246d659dc59b65998595a5934591658e858c2587c584e582057fa57d457ae57680ace574a571456ee56a0567255c2563c560e55e055c2559c5576555855323466550c46d654d638c85490546a5434540e53f053ca53a409e6537e53585332531452e652c0523652925264523651f851ba5184514e511050da50a4507650304fea4fbc4f7e4f384f0a4ed44ea64e704e324e0c4dc64d984d5a4d244cde4cb84c7a4c3c4bf649844bc84b9a4b544b1e4ae04a924a644a2649e849aa4984493e490848 else (if j<8 then 0x4b00112c04003030008052c0030710000d10300c1c412c00607104b0010040c281c4191800040d280125201c1326a0000c9470403f3010016d0443c0c00501f32800101c280c31906f40415c92807201000440c045c90a00044a070103201b2c10a043cc047b40200110f102801032413cca0004040d010316001025201c085834184000948c90403000701251c0c04bbcc005f312000c18bbcc0040c00030c1810040c40f00010c18000c30fd400031320445c0840c1100021018101c4404086011107021008001c3054346020f010d101c0f20083454012c80407c815004b181c0800300020c0c00300408474008b011000080434305070c8b001320445c00407040c11250018113ea40004680870f040c1602150025201c0c583018540094804020007012518303c57cc00503f31200112c30101857cc0070d0109d02a2c0440c01070c322c0434802170c2c003030a0c020c2c080430b060401071428040c30a02010c041020b0cb4010714100834041c306020d010c10483430301070c0c20041c3040401030c1c3020201040c98092030052c6484a0c014b141418085c40704110d1030100c1ea434602001507280d1ba408001ea00c347e9020104280d1814180408405060104101418040c404000800342070402000c0d181c1008000c346070d04860c02181c3412180c0860c030200040d18300c08001c3460d0c038604021834300e181c0860d02e986070c18340ba618100c60d02e9860703181434180ba6183010800020c1110180914044a9070c030402004523a40800101c3060007e90e0c141004207060204e90c0345232c14081ba4a01070003e90f041430100030004010c2010003348b000c14180c003050f03000e2cd0300c0050c460211103118440840c03c5460702180c11181c08501020c462807180831183c1c50102c5460703180811181c0c506070246e904284b2014180804406041107101810041c40a00010c10001c3a8030407100c281000041c60f00030c001c25400040c1c0021102010c045c0830100020c00082010d0804300c302012503103438100c4034b010c992c043020108040820700020c040c20003081009d0000450011010c181068080450700040c045c003030125001010940430006010c003020200030125141bcc0004400010820000430700040110001c100440d160302000401252000043430e8b000c14180c0440f03010c0c04207038b0010340020c06030e8b0018041c100040c250e00101c1238280c50704018e0a688b1da00c34280810674680703660a048b202c0440084450b01030c28040830b040217102c001030a04020c040834a0105a80d4a030414343c0c1040004030c12a01c0128100c601020403103808100c404030898080c10052c607b403004a04a84b202c001c306020 else 0x169c502180034180c1f1408707030269000c044a234c04300810505690002190419222c041c5413140c6890710040c030018041c3440307800088010cd403070018101c000440c1510030201454e0024040c341c000860700030c100e2d3830006d4a80307001410041c0040104451500174c04a010085d303040210041c3440103000088071004011802181f1619a238086040186150214a0300c0518540870c0315010002183018105844086010d0c4f0603160220340009a4641c6010d4a0200160c1c340009a4400c6001002010446031c0315181d280c6010d4a020016031c340009a6a12c407011002000d0c46042008001c3070c04028ef36800201c3040100bcc600081186681a10140c080618546861701041100143045a4081054a00040c0c54041c4021001071004001c30104070c040c001c42800070310141c540c0040c0300071030100c0040300070c3008980440d86010210013c040844f01020d28040c30d01030c04087032604010c00351804105020d010c0c340434b4a0001112c480c540450104020c100c003a500010fcc94000c04503f300011097cc040042511860001140c0a18000454885010300144404003a501000c0c00940442503010c012a940440c060300a501191810043124604011000483494111804786170201106808400440c01031610680c54044854801030017cd3c04004488b01030014040c0038b000201101c34100c005150c070300141c10300c0058b1504010703001c000c043070a040c2800021c34289808045070c10680400021c1c0638000c5172801030418021c013c08104290d4a010414a41c301128000c70e294a04031408a4012d280460701000210000804318462804110718602914540400087a803040007143801181009a4641c80c04001510000918101c500462904014a031d1410000c4000246040314ec080410005034b01041038a528043450e284f010d141c1418100030604030601001430380c0040c03166b040018140800305060f000314281c00104060485011014180c00085040c030010140c0030405060a02001118303c001040c06030e850018000804304a50d0004011414080430c0305070600180008940440206010c080400304004a02041101251c0f240438449460002a5260117cc00043060305000c14000854045c50200110c300c001040002170110140c0430300020f201c140c1800600021101171404940030d112a07031414183000105000248040117181c104404405068e021714044030444450108100c051400505060a02011414183c040c5010c110c000914044050604011000080410405060e000216380008305060003100409383000446014e001110000b15180450c030007121718483808005458041c10900020107120c18140c18100050401)) else (if j<10 then 0x45280004f30318011c0bcc000440103251000144410304004940c7280c0003c9a5151f2c3000040c40602251000100004101c40501040710001435280c04940062800024fa50118a0000e9528046012e00031044280fcc540061f28480300101804101c4040401071010100c07ccb800602040100103000202460001103118000441701020c1128003030c04032e8b00180800040c4070003010214301098540851502000c1c04441008506170102100034040840001020c441810080450c04011100021914601c00085c80d061116021804084528001c6011102690d10181800345441507000e20443405281c60102114b1000192c540032504f3150014963c1c0040a17f315001400040854402110100103d94003740f07250316001c5fcc040046501000c0445a40800511021000101c54109430740c00801a5000715145c063c10005021511001004000854401150200105458300c7044100084f00070ea404541c4400604000102103894313c07cc0858009160403021514100c5c040800601110210001418013e944052515000c101c540044f072500100408003a54a00011010041c544010a898b150018043c0a201c0c40008030700021028185cb8040860a010c0010100408317160102100004083040a000102103118041c40d4a010c101c0030348070c4b00152c0840044040200180d141c080060345070402000d141c100c080058347000c030204860d1c340008a2a41060d0628a9160718341aa00ea4581c70da80003a90418300c000858346030200160d144409a3cc3404004080104690c0d03001020300c08003450704030200180d1c0434301812a4600c80102461a15143410040044546014f061602146004353c5808607150401a918031c093c5868428020e150d01001120045418580850d060c150169021c3000091864586100400690d460719200410600840d0611010469021c00040c086118407a8020c00690d031021281ba4580c50d4ae91603143440180f1405a40880006030d160218000c092861185870715f310a8000d694a24044018580c50d8f06040169021c003c0a16a118407f302a800690d101c40045810401070c150403181a205440040c00346280107100d030002200430100c1c006010c15030d04001ea054180c080440340090d04000310101c000c4070c0403000d1804100c1c0050da803040014041854340050107000c1c403000407100300103054100040c4f0700105d281c304174a0403105d141c11280c61700024b19041b52a41c304d4a803a9c50718472c100040306690d04000102158510274c06a40c105cb0c001104153c000410085d307150401a9c50320300c1c0010446101c69020c141c080011a5283070111690204140c080031a5281070702e9040317a514312804100c710110 else (if j<11 then 0x32501000223cc34d010007c1c9aa720a07000402a90c18001c0430010010413cc772002949804080ea4a03020011041430000c0806a410703260401109812381c04510030401100c09a494a80460203a5011044a83400580c6a5030200012a111c0802940c045a525112a26000703200c08584441700030216111bcc10ab22945800080c90001072511140c30a81000080494803021110129594000c045040001650314349811a41ca8447112a020d0016031c081c9400040c6078526040200f3a9c82434000832a41060010020301041800481d1404981070400010f14981008001c04704031c1010ac1c0004411f30001101c100800305040200c50114440030404110315011002180c083044047018e000710000c08a405283070007150c000c08a5152804701030700101c440a380030601071004030c001c04304434001c6118a0d000c161a2810343044001c588020c0001112c10000441100010c100a14000447400010704140a1800044020601001004440bcc40006151f1101040018a118400040c46100010091804004030146001014451854004034601001004451854005111203150114100ca008380044048040302f3004a011c4408400440e030200c54a011c3aac0032b03861500143038ac1811a00070e2b150328071e040024100da0ac57cc00701032b8ef368001cac1c46380bcda00082b680704020115f3002439a0044408ac001c8948604118a2b0e00680728100c603228ac4438001ca04010d0f24000c3c9000d1003172c040030a0103001036a325181c5a80d0407c946031c341b24580c50403070dc94ba8462054340030a4f070010a034100c440008b864928160d00078a011c003008104004628160d0c26078a01202812940040725158a1003001ca0580454940fcc600091601b4250af36800200494540e2bccb8008250700011004401c9464006000225041001183c081c300c400070700010ea04528401c0c007020407250114100804000c944070402f3010014600008040c40619a5652803f300012028319400418a8740125f316002033cc04004cb0065011060344440980412280c9a50a281e1d020015200830102bcc00047151018a801250a04f3002a940400401c5030c0400122d2c041000500020d658a011840100805940e28008100401000703658a222c1c0800045010d1510f40007192000943c29500aa11b243058b0011030110146004341008000c408001801031034581000040c618000102031018300c0804405a80016110a10020146c9041830100c044040046044a01031858349928441c601070d10001c034a21291810040c50e0025110218c9014603162c5813cc40045cb0df42602db281020644400040c08407180016070c108b04c9a8462c000860100c04600a504030207101c581c1040 else 0x629498089404665110300078a180a2800300118a030402011c005c580840c0326170214045c400841103261702140294989444500a5262503145c0058084001103261702180008580c40002651103140008a8440c5261700021000300c085c9860111100012a0a1ac00465110407108a1800400c540628615c910018a16299400300108a0110a000059440462870c464a650014581c95d0100864008001510074a1431181034012861104030218010010204528400c4114a26160403180114344529180c7464a650010580494101d280c008194a070d18083128340067404a8f31002001c003066944528615000c191014562b244058306118a1016040718640d2804415c9078a0410161c461a2840101c601026910111594002014f1502105994003a907000c105800304100102101d18040841601020d0014045836184100d866810a0400c08340064602080c54040840c190102106054083400501040d46100004103180c014f0215180c040840c4f460d1814a000040834605870107150c4400040c60501000d461118100440400014a0310040918340058601040c0408003518518040d4612151812181c5070d8a028600010c20a00218100840040c8850d86008aa9031e2c04400a183430008d304100102174c1c400004086c50c01110214001c0c071408600c54a031114035316280aa41c78b000c100201031c02280847140c6d48b0c00100102c520001c544041007150c1e1618041050c8603070d26041d16280800400024a0115140409280c41702010c980804303022600011408980004401021817100008605c400021917100800645c400021617100408405c404000c0ca80030304f301001223cc04004040c031c0211001c300444001050100040c004408100450c260001100096280c083044048000a0302a50118043044003458087a58a032502001101204428080c60046110025020114440494000850d25000111280803cc580460c00161110101c3008440c007004a0225011408300c0410440070c260100100bcc0454418a5650a0002011d9430000804501650002100994000444e0302016500186004349810441c7000d0c0a02011804440c341858087180d0a0))))
def g63H8 (j : Nat) : Nat := (if j<1 then 0x1d9b0000000d3b400046fc000039800005dc000e6319880000000000255f5029184947800013898e8000000070ddc2511c0000000294e0002d1c20000000000cc20003c26000000064840000000000000000000000000000000312c00040e40005678000e586c0483bc0004264000628d5515104000c3180000000000e46a8ec51cbca21360000000000000000000000000d1bc0000002c510454000f6640000002cfa0000cd10000000000188900010fd835c0000001d4900000000002d3e0000000000000000000000002c59000000000000000001c7e0000c9c70ee408000302b52a1193000000000035bb425e831c1a696f000000000018840000000b40e568000000050f285d00000000001c0bb20c00000035c25494156000019fe06591ff2a4560606c00021ab4713674098a3c8000e6cc00034c0c660000000a4210b800029ae71cd1a3f55c000c01c00040bb050000002c0000000e3fb5a5a6ea4582005412405c1b89340000000293b0000000b6b3d7600000000000000b01400000010db029c000a11bcc354de4636635129e09358b0373cbb0000000000000000031b20000000000000080a0000c1ed8e5000114c00000000000000000397d4358000b28400000000000000000e0d254f0000000839c000000000010cc000632dc8b403c000e4b0000000000014c61b10648cb03670000a1e80000000000c2f24fcc16c501c2d800000018c7e38507800000000000d220003d8a45600000000000511000025fbc820001d6c8374d3351868f6037c000922252f72e800051681443237416e69d9525702179d54c000000242284c8000000154300020f700024eb812256900000000000000603400024d00000000cde0000000542c4ae00000000000c1e124d4650000000000059800000000000000e082946000000000019550000000000000000000000000000c074000d33ed470000000b400000f44013c0002829460a8760001014f48c0000000000249b0ee0002c40000006b0000517f2b0000000389b000000000000000003c7d00000000002d350000000c12800000000000000000000000010fec8e146400000031af000016d00018c130f80000000000f133daae5ab5a121d502723cc00000000000000000208400064180000000000359800083c1195000200e543a41800000002276810000050500014a452cc00000000000000000b17897b00010abc58800000015960000000000283200000000001942000050f00010530002c9213a8000000243696414490000c4e000000036d60f471f14d5000000075700009564d02c58c93863d4000000000000018b1000395e00000000000032040e014601a2205404d3244a2096c201c632c400ee405280908c8008003248620b60011a60118c20140648421184042800809c0300446 else 0x96a515154000000032e6842e27f9ab0000000000294164e8d24f254000d3348b50000c380001857d56d98e0350000a6040006597ca581570ce0001c45f390000000000050d4000a06800096a400000000000000000000000000000000000000000000000010f9d6e7d7241880000000885734c000b0475adb1dc4afd5e800070bc00015cf0c400018d90003c6d000000000034a6703000000000000000000c148000f528000b4ba8060002887000000006a0000e500000000000010c183ab68295d02abdbe0000000d1d0000000217c000092755b91b0013c000000293d25c0000d00f079000018500008be0003964000085665fc0005218000768800000000000003d6700000000001d12000000042dcdbdb0b45a6a3280000000000a4fc000036a978000019a0000db721b80004228000f4b45800002d4b0003cb20000907123000084db109238f12865d7d94e3a40000003539665c423000000084440000000000000000022b400000009b40001116d302983f327cf1002585f053400053140000003c2a8204000446086400014f86690d0c3348104000000000000000000c54f5d11b641b298f0000000c42800002f4000f4500000000000000194894a8000c48088f83ec0000000000d380000000051300018902704000f251c9a000000000000000330cff00000000000000000000000000000000000e6471860000000000345c1625d50000000044af84da05646041fc000204c00000008c825ad1bc919c0000000000c1a300290f7cb4111f11dc07000082000004434000000017100000000000000000289e00000000000000761c00012fddc30000000310cd1b000315a00000006244000f07c00000014a0)
def g63D9 (j : Nat) : Nat := (if j<3 then (if j<1 then 0x8930ff90930ff50930ffd8530ff18530ff90530ff50530ffc8530ff88530ff48530ff08530ff50130ff90830ff50830ff90430ff50430ffc8430ff88430ff48430ff08430ff59320ff98f20ff58f20ff90f20ff50f20ff98720ff58720ff90720ff50720ffcc720ff8c720ff4c720ff0c720ff50320ffcc320ff4c320ff90e20ff50e20ff90620ff50620ffcc620ff8c620ff4c620ff0c620ff90d20ff50d20ff90520ff50520ffcc520ff8c520ff4c520ff0c520ff50120ffcc120ff4c120ff90c20ff50c20ff90420ff50420ffcc420ff8c420ff4c420ff0c420ff59310ff98f10ff58f10ff90f10ff50f10ff98b10ff58b10ff90b10ff50b10ffccb10ff8cb10ff4cb10ff0cb10ff50710ffcc710ff4c710ffc8710ff48710ff50310ffcc310ff4c310ffc8310ff48310ff90e10ff50e10ff90a10ff50a10ffcca10ff8ca10ff4ca10ff0ca10ff90610ff8c610ff0c610ff88610ff08610ffd9110ffd8d10ff18d10ff90d10ff50d10ffd8910ff18910ff90910ff50910ffcc910ff8c910ff4c910ff0c910ff90510ff8c510ff0c510ff88510ff08510ff50110ffcc110ff4c110ffc8110ff48110ffc4110ff90c10ff50c10ff90810ff50810ffcc810ff8c810ff4c810ff0c810ff50410ffcc410ff4c410ffc8410ff48410bf98a43bf98643bf58643bf58243bf18943bfd8543bf18543bfd8143bf58e42bf98642bf58642bf58242bfd8d42bfd8542bf18542bfd8142bf59332bf98732bf58732bf58332bfd9232bf59232bf98632bf58632bf58232bfd9132bfd8532bf18532bfd8132bf59032bf98832bf98432bf58432bf58032bf58e41bf98a41bf58241bfd8d41bf18941ef90541bfd8141bf59331bf98b31bf58331bfd9231bf59231bf58e31bf98a31f7cc631bf58231bfd9131bf59131bf18931f78c531bfd8131bf59031bf98831bf98431f74c431bf58031df59721bfd9321bf59321bfd8f21bf58f21bf58321bf59221bf58e21bf98621fbc8621bf58221bfd9121bfd8d21bfd8121bfd9021bf59021bfd8c21bf58c21bf98821fbc8421fb48421bf58021bf58e40bf98a40bf98640bf58640bfd8d40ef50d40bf18940bfd8540bf18540ef50540bf59330bf98b30bf98730bf58730bf59230bf58e30bf98a30bf98630bf58630bfd9130bf59130bf18930bfd8530bf18530bf59030bf98830bf98430bf58430bfd9320bf59320bfd8f20bf58f20bf98720bf58720bf59220bf58e20bf98620bf58620bfd9120bfd8d20bfd8520bf18520bf59020bf58c20bf98820bf98420bf58420bfd9310bf59310bfd8f10bf58f10bf98b10bf18b10bf59210bf58e10bf98a10bf58610fec4210dfd9510bfd9110bf59110bfd8d10bf58d10bf98910bf18910fec4110bf59010bf58c10bf98810bf98410fe44010f6cc230af59030fac8220af59010 else (if j<2 then 0x267234a443484190151ea63b5c7348dfb1b36347c6518c35178e2cf457c8aa714aa272c48b88a910921ec438586650b7e146423983e906f60bc414182070332047405e805cfff9fe73f827e5efb8df44be367bc6f625e9b3cf17958f19de113bc876dcec35d643a67740ce695cc1b9537246e341c343831701edf29bd0b7716e66dbd5b5bb6876caed89daff35d56b20d581a94b4dd693ed1bda18b3ec674ece159a3b30965b2caf9951b2736478c7dd8e7319762b2c435864309f60dec08d7f2afae5ec4bc3d7652e935cb8b85d6e92da25aacb47d670ac955884b0655e6ab81565cabc15602a6d5450a7394c4a94b5228a39144fa86850549f953d027544e1e9b29338262b4bda96852a3a5094996925122b241147c28ea91b6232e45c48a75128a1f043568599097a0ea413c81650111fe43f307d30f801ea63cc2788cef99da73ac47490e6c1c9a389c7008ddb1b8d36666bb8d511a5d34686784cca99573208636cc47985830185ee4bb6971a2d8e5a24b25960d2bc8567cab0951c29ae5264a26941627a24df89aa932c25a44a5092e921823a646548b2911921a8423c82f90131faa3e247a20eff1d7439f071b8df21b3e35686838cbb18d0308c5f60bae16ee2ce45768aaf14d428944ec899b12c824b447408a310d820b83fb87b20ee81cd837c06b30cce186c2eb05910a8a141c2648484088c0fcc1e50393068e0bd0154025c0420072c0cd815d023e038404a807300b000f40110000ffd8943ff18943ffd8543ff18543ffd8143ff18143ff98e42ff58e42ff98642ff58642ff98242ff58242ff59232ff98632ff58632ff98232ff58232ff98e41ff58e41ff98a41ff58a41ffcca41ff8ca41ff4ca41ff0ca41ff98241ff58241ffd8d41ff18d41ffd8941ff18941ffcc941ff8c941ff4c941ff0c941ffd8141ff18141ff90b31ff50b31ff90731ff59231ff98a31ff58a31ff90a31ff50a31ff50631ff98231ff58231ffd9131ffd8931ff18931ff90931ff50931ff90531ffd8131ff18131ff90831ff50831ff50431ff59321ff98f21ff58f21ff90f21ff50f21ff90721ff8c721ff0c721ff98321ff58321ff90e21ff50e21ff50621ffcc621ff4c621ff90d21ff50d21ff90521ff8c521ff0c521ff59021ff98c21ff58c21ff90c21ff50c21ff50421ffcc421ff4c421ff98021ff58021ffcca40ff8ca40ff4ca40ff0ca40ffcc640ff8c640ff4c640ff0c640ffc8640ff88640ff48640ff08640ffd8d40ff18d40ffd8940ff18940ffcc940ff8c940ff4c940ff0c940ffd8540ff18540ffcc540ff8c540ff4c540ff0c540ffc8540ff88540ff48540ff08540ff90b30ff50b30ff90730ff50730ffc8730ff88730ff48730ff08730ff50330ff90a30ff50a30ff90630ff50630ffc8630ff88630ff48630ff08630ffd9130ffd8930ff1 else 0xa0b240c0862840916281928a180841e588122c90f14002860e10b102c7a9043828a20592140f48e1e148102458f140070623487240428a204921e2868e00149102c7825204505204091628903023c2922048b1e289000e149102c78004385062040b1ea40021d1430a2848b140070f0c38b24281e91d1430f24409163c51400143810c5800a1c08614392023828a48a08123c5450cac7730060e2414300923c590384121e2e4861c4051e180049238592200051e180c9242c91c48286972798f2040b506c18a187082414794012e486284051e180f49724912205851e1824b923891c245820e2861c009050c694810628a1c2490a9600406204851418208960418e28485141844b020c912394920a1a40f142c91c24905141800b1e48e242b4c81e2c3101450609a640f1c2c9102428a0c3c0921648e24143481e09480e628b1c482861fcc0031448e1048514372e40f0018b1214506112c781e648a101450609a65c81fcc716389050c05488162891c48569102c30e1450609a440e16405141b488242c71c2090f00085062070824147a9001868a2870924281801e1881c2c90a0ba430d1e488243c505d21868e24409163c505021869228708243d48b141481c48569163c28e2078ad22c7051c4091e28a011648292384121ea404b0a2891c4854bd21478e2078ad32c0920a4081e2a5e91c1471c2090f531430b1448e242b4c50c2c790384121e2b48b0c4081e2b4c50c385902048f151430116489103c5000a1821a0438a10147861dcd4800e28a121450e0d2c0041e48514184691dcc38f244091e28a051c00386284091e2a5801c1881014786520450b204090a28312023c5922028f15a490b0c408121478a28180011648b241008e162e90c2c0b400487101478604a4001e628a023ca061014973001c5162028a0da494b03cc79428a061214973001c7942090f1450d800e043142028f15a6592001890e4800b0210610147861ca458a20905141b48e1e2c8101478ad238586204090a3c506080070b28212022c4d2205862840b0f4860a1a91c28589abbf55c6a88d4b1a8a34ffe9cfd33fa587495690fd1cda313446e85dd085a04b3f167b2cf059d67394e6d6cd31994f318e601cb95964f2a76517c9dd923721d63e0c7458d93181e2b7c501894311061f7c33b85630946106c1ad827f034602abf857dbef9fdf0fbdb179faf1cddf4bb977652eb5dd26ba4d7412e6ddc9db8f7712ee035bbab6f96d4ed8adae5b54f6a16d31da33b415674eccad942b18b61cac1357daaf715e22ba8d721ade35b06b455637abf3569aab45515a9af524aa2a5408a7b14ea29b5532ca5dd4ac292ed211a37d457687ad09ba09f400e7df4f5d9e693c1275fce739c8737de6e04d829a97341a660cc7c98532f5a5c8cb53960f2b9655e4a9394ab287a4ecc98d9)) else (if j<4 then 0x4b0201404183860839403e60081d2438f500c004225810ed077350008500020e521c6020020e501c6060020e021c616d0380082a8000438414748502a7290e2c0121da0e502c00c1c7081e545801e4280a1820b0e3801a2940b18d07050010824346080208610249451e2808220748240c3004a041123800c080c9014a089241408d107120419280020c81d24202240528321a034a1a5811820104184020c31c35a04960469230182240468f2018224940011d2c9124b980022884b2c900e60474a307cb2403981204924a32a4b1403981289454b5258a01cc092303124a0050a180f3240061d204921408301e600a2432a04040528020012a8125a50238e2494303103c0f30050e241ea4918002030294b102c2b4241b98002492a81000ee604725501841dcc08e492d46802584e60499232a071c000924a4c802189730030e90483d414a408b005546820900160471c4aa081e045802074824045870a1801a287011951a12081c5a5345c8a82c3801448b0e305049c05402284878a105ce02281822a428161c2835228004045a8123018e1410110a414996a020ca24a9161c1050c100032c4290a087491e101932548718d018202100289662813145030210382247491808269501c89314104d21c18f245b4021c20c39449520c1011a1091c2c900112430e2c28611242111c40b0a18388e724892247120a1a480100889238580245028f92043142c2860f207f3924891614304903f9c91c48b28389050c024f31e08098385920a0e4862e3c9102c7859218b8e2040b023c3859218b922b9941c2090f9200286045cc1c2c90007247852040b1e003c924148102c780923828e384121e001490a40e16480a9042028a2458ad2207051858715a44120a38e124850d002029038592000878a0c40e1648002363c30c1450b24282e91e1860e2440b0e282e91e186122b9941c245921e280050c0c61a38592520a40f141491024587143c0920a48b15a640f1c1471c2490a1f200030a48e164948005144061450e122c90a06007862458ad3144061c38b0e2b4c51018910384ab242a286e6200142c9050dcc7490670794205801e5028e920431448a080a3c3001d2798202608161430325ce48f2440b0a3c01292188280451d1c08616207800a1a4923408a16143290448473144891614512002031024585141897310003942c7050c3c2031440b0a1870f04a40f3145091614506e648e071e5091628a000a387810c5010e3821214a090a2830b1e007730604c161430f04a40f3144a928185851fcc9031450b0a2b4c8243c00624404224818a2c28a91a478656480032c5850c094811c2398a2848b0a2870010188122c90514181f30210796042120e385242428a0cac7731000ad2480050e0430e2000f14505920404314205801e0893b0c0420a2c4801e28 else (if j<5 then 0x1800c1c50492a008d1e48714180031838415252831a48768a25801800d182a4a80e3a8000468a0840707920cb011468f141e483200011ad02035c1e4a8965a892d03031600390a001218281901c1e48d2d405061c54902348512468606403cb004a53325473000c5109460f932c080e6a051430304149400ca02b415cc00d2420a512c0014a4084a287a807cc0102810450024834a4091605a0ae6a0010381284a424f3020038a2c904509649097cc00a292821c0060a95ce487505884a3c149501050096400833448f1d152820e294009728083385a5692400a09cc80196a0c501d28a6810901e600a504090c14ba5809294a512450404003814a4c850245924a1430a203b98034086e72000a22a040a0060c20654092c500e60491114654042c500e604a10d0373000461124954092c2810030a1002a4b0a0460e4808c081b9c800401a82454816007520038f0d2129804488001c24f1f212822440d08a478e2a04112204928a3678a903c3822c42916d0302023d2800e59204383c81fa4a8d25485042038f023482438111901d295012ca123c880103041e9400a15a731e005123c14f152398020784053c6250038e0294195e61c00f26469241129597cc00f287884a54529080e5800208c9e3c7088a94529072c080046880e95a04243c0f300549243c24896540252440f092c0014a3c8962c9250a1840e1e579803440f15214831600812045264b2010e2438410286021c48b0828082184098a3058a020889231a0b0a180872090292380cb183c924202810e30792487029094001964890c006883c0065034506a00061a2a90c340c68a6812824c29141868303194453408c5048b04001868e39407001868c294298c343013a681142872852340862d14d022c0160c386f4d316307505981e00301d2354463a0cb1e380071ba43282d1419600681e8143698d2c2282e428161430a5200d12045850c0141a1c406161418f5000d120438508286021c4810e105038a0880214603141010e2408c06283c50441205a42871830505a47840630f05a43c50633405a544b083530216a04002a5a918553155008d08014035314ba60428ca80054b5210a1d4c08aa834600081d4c53075300146d4084b48718588a60028da8a07e90610b1d4c7d400343e908a01c5307531602a34d2165a8085c81950209142e29a240d4681040b0a006135020c1e2018b8a689a6043d40d1a2a804488021c7d4362a3068a0c118a298da8181811c1c0040462824042d4066c5468a18382369d40c0b4c68aa0392a29811b523021c1c369080cd114c905a91810fd314307066d30236a460608386d21144b34529001c41e10700501c606a020e001c61ca480c0e100bb04014163948b21145280e0c24b000809c2c2b41c100071c30e001c41d2140704182730048e1828004147 else 0x1810a4a0450ad010015cc08e3928215cc08c4928215cc08c2da1b140808c2528a040451e00106505c65ea00020c5c65048b0400083172072800083012e386005c316143022e2890c0060848b04061800c1c701061800c183001818b0a0c3001830f0808528383080808501383330ad050402306042820114485042808418a8a92186020694001085830438a8f51242112da060494700e604908281011198b6828101184250628173023a5183c502e60479234606020890a4a4c903d12800e2871a28125022af1438b0604301c9e89408034712043178a080e4814a58996492b4041450601cc098245a50028092044094a3418a02481105c016043838a68a52a63920d1c0090704280845230a241c1041dcc08e2420f064408ccc2b41e1008c1818f080451e001821520ba94c440843000a060a78f90a42121c1841dcc08c107830223316d0783023094a08783e60471a181e9243d28e0090302953071e40f2e380160c0a40352940a62270e1e0c0029e302290294b0e0820ee604616012e9240c65294682d24818e5c00256155060299d849062b002aa020aa6404255928b5070709cc0922798602105e60038f0c0420e23986021050e2aa028a18073024d3a8100894c9540210500483d40dcc0842058600104e62c3860010624146829c045291848a243460406554818a50d1838087524a290343e92430552343af1c049452028d042008c184091a3c10a8a0481c08201107030804496146b4021065024706002ab023c00e50187d20d5955000706214ab2440702e806280505880a3c80650ac90a04394afe91400145429561c202023b980245ab01509690f1a2a81c52b0e0c004300798e245031cac008a05851c)))
def g63H9 (j : Nat) : Nat := (if j<6 then (if j<3 then (if j<1 then 0x490800000003829c00010e940000000000000000000000000000000000034ea0000000010b80000000004b0f043c88cc0000000000000000000000000000000000014258000000000000000000000000000000000000000000000000000000000000000000000003453c00000000000000000000000000000000000000000000000000000000000000000000000000034d580000000000000000000000000000000000000001c8d400000000000081140000000000010014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ccc00000000000000000000000000000000000000000000000000003c2ec0000000000034ab4000000000000000000010ffc00000000000000000000000000000000000000000000000000000000000000000000cca38298000000000000000000000000000087a0000000028a3c00000000000000000003c49000000002c664000000000000000000000000000008a4000000000000000000000002c82800000000000000000000000000018f08000000000003c598479000000001817702440000000000000000000000000000000000018af80000000208260dd80000000000000003076c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000857c80a400000000000000000000000000000000000000000000000000000000000281ce05e00000000000000000000000000000000000000000000000000000000000000000000000000000ccd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183c000000000000000000000000000000000000000014fe4000000000000000000000000000000024e6c000000010a4c00000000000000000000000000000000000000000001c0840000000000000000000000000000000201f8000240ac00000000000000000000000105864a18875800000000c8e800000001455188e40000066c0000000000000000000000000000000000008780000000000000000000000000000000000000000000000000000000028e84000000000000000000000003098c00000000000000000000000000034a2c00000003c2880000000000000000000000000000000000000000c748000000020900000000000000cf7000000000000000000000000000000000000000000000000000038db68a800000000012184402808082010000080000102110010800480830000002500012400000882030400010000802000000830402000800084010006000800014010202000000004000002000042c0000400441 else (if j<2 then 0x2821000024f48000000000000000000000000000000000000000000000000000000000000000000000000cbc0000000008145842ec5a0087c000149a64ab800000000000000024d38000000000000000000000000000000000000000000000000000000018f1c000000038c280000000000000000000000000000000000000000000000000000000000000000000149dc00020e2400000000000000000000000000000000000000000000000000000000000202c400000000000303280000000000000000000000000000000000000000000000000000000000000000000000010e8000000000000000000000ca84c2e64eed41600000000000000000000000030cd40000000000000000000000000000000000000000000000000000000000008eb4000000000000000000000000000000000daac1800000000000000000000000000003844400030e9c0000000000000000000000000000000000000000000000000000000000000000000000028468000000000000000000000000000000000000000000000000000000000002cad400000d78000046c800000000000000018d9b06e800000000000000000000000000000000000000000000000000038e18000000000000000000000000000000008f6800000000000000000000000000000000000000000000000000000000000000014df000000000000000000002c8e000000000000000000000000000000000000087278f24423800000000000000000000000000038ba0000000000000000000000000000000000002cc1000000000000000000000000005b400000001ccdc00000000000000000000000000000000000000038aa400000000000000000003873c000000000000000000000000000000034940000000000000000000008f380002c32c0000000000000000000000030e3dc734000000000000000086b40002cc0c0000000000000000000000000000000000000000484800014fbc000000000000000140340000000000000000000000000000000088c4000000000000000000000003064000000000000000000000000000000000000000000000000000000003436c0002c34c00000000000000000000000000000000000000000000000000000000000000020de400000003cc2dcd500000000383b60de1097c0000000000000000000000000003c990000000000000000000008c444e0c00000000000183e000000000000000000000000000000000000000008ccc00000000000000034798000000000000000000000000000000000000000000000000000000028b8a474c000000030d41c5a400000000000000030c38000307c707018e0400000db8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x3c4540000000000000000000000000000000000000000000000000f1842b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c52fc2ac00000000000000028d0c00000001c654000000000000000000008040000000000003078400000000000000028b3400000003872800020b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b80b2c0000423c00000000000000000000c9640000000000000000000000010198c68bc884000206e00000000000000000000000010ac80002087000000000000000000000cfc20b440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044b3c00bc97800000000000000000000000042a800000d18000000000000000000000003477c0000000000000001c0f00000000000000000000000000000cabc000000014c0400000000000000000000000000000000000000000000000000000000000000000001480a861e0b6400000000000000000000000000000000000000000000000000000000000000008be383740000000000000000000000000000000086b0000000000000000000000000000285c80000000000020e29098400000000000000000000000005f80000000000000000000000000000000000000000000000000000000000000003c394000000000000000000000000000000000000000000000000000000000000000000000000000000000002414c00000002471742cc000000000000000189680000000000000000000000000003c028000000014516886c000000000000000000000000000007dc000102a000000000000000000000000000000000000345f00002c5768e4c000000028cf4000000000000000000000002820c00000000000000000000000000000000000209b84f6603634538000000000001489f8ce800000000000000000003cb560c4e8869445b08becc90000000000000000000030a10000382b44a0400000000000387f400000000000000000000805c0000000041540000000182c80002895d04f40000000000000000000000000000000000028c09437c08f8000000000000000000000000000000000000000000000000c7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0c0000000000000c6ac0000000000028e5c0000000000000000000000000000000000000000000000000000000000000001829685680000830400000003c6380000000000)) else (if j<4 then 0x30f3c000000000000000000028fbb07708b18000000000000000000000000000000000000000105ac00000000000148500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b680002c8000001490c000000000000000000000000000000000003059280bc0000000000000000000009040000000000000000000000000000c05acc53c3fc000000000000000000000003cd3c0000000000000000000389c0000248380002000000000000000000000000000000000000000000000000000000000000000000000002c0ea8fc800000000000048a8000000000002cb080003c9cc00000d2400000000000000000000000000000000000000000000c6f00000000000010a6c406400008c6c00000000000000000000000000000000000000000003854c000000004d7c000000000002451800000000000000024afc000000000000000086c00000000000000000000040380000000000000000000000000000000000000001408800000001cb2b4f0f4bec00030cb8000242740000000000000000000000000000000000008ae0000000000000000108600000000000000000000000000000000000000000000000000000000000000003cd8c00000000000000000000847400000000436400000003017c00024136c5400000000000000000000000000000000084600000000380b80000000000024cc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfec000000000000000000000000000380980000000000000000000000000000000000000000000000000000000000000000000389c80000000000000000000000000000000000000000000000000000000000000000000000000003ccec00000000000000000000000000000000000382e9c01c000000000000476445c000000000000000000000000082dc000143b80000000205cc00000000088f0d67cc940000000000000000470800000000000000000000000000000000000000000000000382058ba80000000000000000000247e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000002499c0000000000000000000000000000000000000000000000000000000000000000000000000003c5280000000384c8000083c80002486400000001c45c000000000d740000000000018478000081a4000000000000000000030691c1b000000003021c00034b4a44980000000000 else (if j<5 then 0x180d400000000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000000010a7800000000000000000001038000000001c69800000000000000000000000000000001c604000000010ef24f800000000000000003cc58000000000a0c0000000000000002cd17468c0000000000cc00000000000000000000000000000000000000000000000000034f20000000000000c960000000030e60000000000000000000000002cdc0000000000000000000018214000000000000000000000000000000000000000000000000000000000000000000008e900000000000000003009c0000000386f4000000000000000000030bcc0000000189ac000000000000000000000000000000000000000000000000000050080000000000000000000000000000000000000000000000000000000000000000000000000000000000028fac000000000b900000000000000000000000000000000000000000000184340000000086100000000000000001c9140000000000000002484400000000000000034ad8000000018e145002c0ec0000000049340000000000000000000000000003c56c0000000000000840000043100000000149a80000000000000000000000000390000000000000000000000000000142d7007c000000000000000000000000000000000000000000000000000000000000000000014e4800020f04000000000000000000000000000000028190000000000000000000000000000000000000000000000000000000000000000000000000000183dc00000000000000000000000000000000000000000000000000000000000342a4000000000000000000000000000000000000000000000000000000020ef80000c61504bc0000000000000000000000038bd0cb7400000d9400000000000000000000000000000000000000000000000000000958000000018d9c000000000002c421c6cc0000004400000000000000000000000000000000000000000000000000000001c38c000000000000000000000000000000000002ccb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c77800000001cb5c00000000000000000000000000000002cfcc0000000000000001cf6c00000000000000000000000000000000000000020bcb055800000000000000000000000000000000000000000001c03c0000000000000000000000000000000000000000000000000000000007c0000000000000000249d8000000000000000000004f580000000000000000000000000000000000000000000000000002c5e40002c1d2087400038554000000000000000000030c3042e0000000000000000000 else 0x14ff4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c780003027000000000000000000000000000000000000000000000000000038f7400000000000000024cf04c7c000000000000000282be0ca40000000000000000000000000000000000000000cf94000000000002cfd8000000000000000000d00000000000000000000000000000000000008d4c0000000000000000000000000000000000000001cbf00000000000000000000000000000000000000002c4d9062b85b0000000000000000000000000000000000000000000000003026c00000000000000000000000000000000000000000000000000000003c65c0000000000000000000000018acc0000000000000002c3f4000000000001c0940000000040c4000000000000000000000000000100dc0000000000000003ccacc486431ec0f800000000000000000000000000000000000109480000000000000000000000008ee1c8340000000000000000000000000000000000000000000000000000000000000003485800000000000000038dc7c324000000020aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cbd4000000000000000204800000000000000001c82c0000000000000002408c00000000000000000000000000000002c70c0000000000000002072c00034bad8f2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce74000000000ff0000000000002c578000000000000000000000000816400000000000000000000000000000000000101f24f8c00000000000000000000000000000000000000000000000000000001030c00000000000000000000000000024f5000000000000000000000000000000000000000000000000000000000000000000000000000000001900c000000010052ce3400000000000000000b78cf980000000000000000000000000003073800000000000000000000000000000000000000000000c3bc00000001035f075c00000003cf780000000000000000000000000000000000000000000000000001cee8000000000000000000000000000000019004000000010fb4000000000000000000000000000000000000000345d00000000000000000000000000000cda4000149200002cf470a1400008a4000000000000000000000494c00028a5b000c0000000000000001c1c800000000000000000000000082c187d90ec74a88000000020970000045f40002885c000000010fa80000000000000000000000000000000000024d08000000000000000000000000895000000000cd880000000000))) else (if j<9 then (if j<7 then 0x14410000000000000000000000000000000000000000000000c88000285ec000000000000000000000001cd600000000000000000000000000000000000000000000000000001867400000000000000000000000000000002801b87b6c17800000000000240540000000000038d2c000000000000000000000000000185100000000000034bdc00000000000000000000000000010148000000000000000000000000000000038c3e84c4000144b400000003c580000000000000000000000000000000004f600000000000008108000202800000481387ac00000000000000000000000000000000000000000000000000014705cb9c0000866800000000000000000000c16c000000000000000000024ff800000000000000000000000000000000000000000000000000000000000000000000000000000002025c00000fe0000000000000000000000001046400000000000105d80000000000000002cadc0000000000000000000000000000000000000000000000000000000000000000000000000000000382d00002cc8d8ae40000000000000003c85400000000000000000001013c00000000000000000000000000018b8400000000000000000000000000000000000000000000000000038368000000000001ccb000000000000000000000000000000001c9880000051c00008dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000000000c2f800000000000000000000000000004e7800000fdc000103214a7d4a6709e4000249ec0000000000000000000000000000000000000000000000000000000000004af00000000000000000000000010dc800000000000248b400000000000000024cbec12c0000000000000000000000000000000000000001881800000000000000014250000000010f038f8800000000000000024150000000000002ca49cd934504000000000001469c0000000000000001499400034d2000030c800000000000000000000000000000000000000000000000000000000000000003c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014414000000038ed80000000000000000000389fc0001810400000002809000000000000000000000000000000000000000000000000000000000000000000000000000005018000000000000000000000002431ac2f400000000000000000002006c00000000000000030a5000000000000000000000000000000003c91c0000000000000000000000000000c7600002cbb1c01000030a8c000000000000000000000000000000020a280000000201734a1ccce0000000 else (if j<8 then 0x303c7812000000001824ac1e00000c5940000000000000000000283b00003c1ac000000000000000000000000000306c400000000000000000000000000000000000000000000000000000001c5bc000000000000c9d40000000000004d5c0000000000000000000000000000000000000000833c0000000000000000000000000000000000000074000000000000000000000000000000000000000000000000000000000000000384eb47200000000000000000000000000000000000008e1c0000000000000000000000000000000000000000000000000000000000000002c2d990100000000000000000000000020100000000000002094741a000000000000000000000000000024a000000000000014a700000000000000000000000030c540000000347ec0000000241d5c8fc00000000000203880000000000000000000000000000000000010d6c0000000000000000000000000000000000000000000000000000000346500000000000000000000000000000000000000000000000000000000000000000000347a400000002c2600002cf9c0000000000020b4000000003cdf5c8ec0000000000020ed40000000000000000000000038b000000000000000000000000000000000000000000000000000000000000000000000000004eb0000048d8000000004bb400000000000000000003c5c400000000000000000000000000000000000000000000000000000000000083a1828400000002881c0000000000020ed08b300000000000000bd800000000000000000000000000000000000000000000c8a00e5800000000000000000000000000004eac0000000000000000000000000000000000000000000000000003c2400001c346c12400000000000000000002449c0000000000000000cbbcc5d64cc800000000000000000000000000000000000000000002c520000000000000000000000000000000000000000000000002c3f00000000000000000000000000000000000000000000000000000000206d000000000000000000000000000010998000244f2459ccdb000000000000000028e03ccfccdcc00000001044ec93bcf40000000000003c4cf092800000000000000000000000281bccd31815d4a44000000000000ce44000144400000000000020ec0000207314141484c00000000000000000000000000000000000349100000000000000000000000038647404800000000000000030bfc000000000000000082f00000000000000000000000000000000000000001418400000000000206ec00020ab000000001c1d8000000000000000000000000000000030bc400000000000389d0000083ec0000000000000000cee60b6c0000000000000000000000000000000000000000000000034c5c000000 else 0xc98588000000000000cf540000000000000000c47c0000000000000000000000000000000000000000000000008c16018f84d4000000000000000000000000000000000002c4e400000000000000000000000000000000000000000000000000008f1186dc000000000000000000000000000000008b10000000030b58000048c00000000182640000000000038b8c00000002ceba040800000000000000000000000000000000000000008fd4000000000000000000000000000000000000000000000000000000000000000000000003c19c000000010a9400000000000288b000000002cb200000000000034450000000000000000000000000000149c48ec800000000000000000000000000000000c80400000000000000008080ca9000000000000000030a2000000000000000000002cea443e8000000000000000000000000000000014b9400000000000000000000000000000000000000000000000000000002c658000000000002028c0000000000000000000000000000000000024200000000000000000000000000000000000000000000000000000000000000000000000000000000000002c78b0cd0000000000000c564000000014c9c000286948ca8000000000000000000000000000000000000000000030c270c480000000000000003062400000340000000000000000309f9cb7000000000000000000000000000000000000000000000000000000000000000034925c194000000000000000000000000000281e800000000000000000000000000000002c6fc000188d10f5c855c00000001c10c000000000000000000034e6800000000000184314df8000000024661c4a00000000000000000000000000000000000000000000000000000000000000002489306000002040c0000000000038ac4000000000000000000000003c50c00000000803301b4000048c8000000000000000000000000000000000001cecc00000000000000000000000309e0000000000000000000000000000000028814000000000000000000000000000000000ea8000000000000000000000000048c000181ec0000000203d98c64000000000000000207180000000000000000000000000000000000000000000000000000000000000000000101c000014f300000000000000000000000014a68000000000000000000000000000000000000000000000000000000000000000000010a0800000000000000000000000000000000000000000000000000000000000000000000c3cc0000000000000000000000000000000000000002079c000000000000000000000000000000000000000000000000000381a800000000000000000000000000000000000000000000000000)) else (if j<11 then (if j<10 then 0x207f000000a9800000000000000000001c4e00000000000000000000000000000000000000000000085e80000000000000000000000000000cb7d46a8000000000000000000000000000086d4000000000002cd44000000000000000000000000000040b0000000028e4303d000024d000000000000024c600000000000000000000000000000000000000002c52400000000000000018bf800000000000000000000000107680003cc9a8d86cc180000000000000000000000000000000000000000000000000000000000000000000000000000000000000378000000000000000000000000000000000000000000000000000000000000000000004004000207100000000000000000000000000000000000010208000000038fe80000000000000000000000000000000000010dfc0000000000020f140000000000000000000000000000000000000000000000000001c71c000000020684000000000000000000004ebc00000001ce380002cbf640b4000000000000000000000000000284ac0000000000000000000000000aa8000000000000000000000000000000000000000309f4000000000000000000000000000000000000000000008880000000000000000000000000000188f40000000000038c840000000244c0000000000000000000000000000000000000000000028c4386f800000002c43bc8300000000000000000000000000000000000000000000000000002433400000000000000000000000000000000000000000000000000000003c46c000301f4000000000000000000000002ce524e70000000000000000000000000829000000001c39c00000000caf504700000000000000000000000000000000000034980000000000000000000000000875000030634000085ba0be800000000000000000000000000000000000000000000000000014e13c1e4000000000001422000000003815947d000000000000000000000000000000000000000030254000000020e64000000000000000000000000000000000d540000000000010f7c0000000000000000000000000001c7fd501400f400000002c7c800000002c6180003041f4de8000000000000000000030da000000000000000000000000000000000000000024404000000000000000000000000000000000000000000000000000000000000000000000000000000000002041800000000000000020a3400000000000000000000000103140001c9180003cddc00014ac0000000008f2b05000000000000030d800742ce0800000000000000000000000184dc000000000000000000000000000000000000000000000000000000018d34000000000003cba4000000008dd400000000000000000003cd04000000 else 0xb400030c7000004e7c00000000000000000000000000008338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038a3800000000000148dd4225ce3000000000c5a80000000000000000c678c1380000000000000aac000000000000000000000000000000000000000388200003854800000000000000008a5c00030671c3d784b8000000000000000000000000000344f8000000030c20000000000000000000000000000000008ef400000000000000000003cf36c3840000000000000000000000000003860800000002018800004b4c0000000000000000c23400028ad0000000000000000000000000c2680002867c000000000000463c00000000000000000001892e81b800000000000000000001c35000000000000000000000000242b80000000000000c6b02fc000143a9caedcb14000000000000000000000000000000000000000000000000000380e00002027c0000000000000000c2308fc400000000024c00000000000000000003ce8c0000000000000000000246bc00000000000000000000000000000000000000000000000000000000000000000000000000004560000000000000cd28000000000b0400000000000000018774000000000000000000000000000000004c340000000000000003c60c0000000000000000000000000000000000000000000000000000000000000000000000000001c4a40000000000000000000000028dbc00000000000000034fb00a540000000000000000000000000000000000000000000000000003037141dc0000000000008a74000000000000000000014fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d1c0000000000000000864b4fa40000000000000000000000008e200000495400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c118000209a24d680000d01c86d80000000000000000000000000000000000000000000000000000000000034e54000187440000000000000000000000000000000000000000000000000001c2780000000000000002cf4c000146a0000000000000000000000000000000000003ca9ccdac00000000000000000000000000000000000000004ce400000001c1290b98000000000000000000010330000000000000000341c40000000300d800000000000000008078000000020428000000000000000000000000000000008b3800000000000000000003c89400000000000000000000000000000000000245090dec0000000000000000000000) else (if j<12 then 0x2cae80002042400000000000000000000000000000000000000000000000000000000000000000000000000000000000087ab03e40003c7d4000000000000000000000000000000000000000000000003422800008c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006800002c7bc000147cc000000000000000000000000000000000000000000034400000003ae4e98000384ec000000000002c1fc00000000000384d000000000000000018b240001c93c464c0000000000000000000000000000000000000000000000000000000000000000000000000000000308b8000300a00000000000000000000000000000000000000000000046200000000000000000000000000000000000000001480c0000000000000000000107540001402400000000000180fc000000000000000000020974000000000000000000028efc00000001c21985dc00000000000000000000000244a8000000000000000000000003c794000000000000000000000001cf8400000573c113007000000002c11c000000000000000000000000000000000003c3580000000000000000000000000000000000000000000000680000000000000000000000000000000000000000000000000000000000000000000000000000c88800018b50000000000001c3f8000386b800000000000000038060000000000000000000000003c3a509334fd0822c0000c39800000000000000000000000000000000000000000000000000000000000000000000000000000000848800000000000000000000000000014878000000000000000000000000000000000001cbb889f0000000000000000000000000000000000000000000000000000000000000000187e4002c000000000000000000000000000000024630000000038e8800034cf8000000010e2e4be4000000000000000000000000000000004c1c0002c53400000000000000000000000000000000000000000000000000000000000000000000000000004494000000000002c8980000000000000000000000000000c308000000000000000109b00000000000000000000000000001478c000000000000000000000003c6a400000000000000000000000000000000000000000000000000030f90000000000003cd70000000000000000000000000000000000000000000000000000000000000000286e4000285ff09bc00000000000000000000496fc9e80000000000000000000000000001cb3f404c000000000000000000000000000000000000000000000002c0e4000280a80000000000024c74000000000000000000000000000000000000000000000000000000004a32458c862c0000000000000000000209 else 0x1ca24000000000000000000000003434800000000000000000000000044fc0000000000000000000000000000000000000000000000000000000000000000000000000000083dc8f00000c7fac44b0d1185300000000000000000000000000000000000030edc000000000000000000000000000087b000000000000000008544000000000002cb1c00000000000000000003cd4800000003ca600000000000000000c16800000001c354000000000000000000))))
def g63D10 (j : Nat) : Nat := 0xb149cc81492c53c8d0a6c820b5091461882c91442e920510b50fa481461cb3c8a4514b529185cc81c824b14ed0a6c820b1494b429b20b152a732062c53a920fcc72c54a920fcc72c550ea732075082f34a91462082cea451482d2a451482d43a91461c81492c42052b424b1855292f320614f2292c5169d083cb18916920b148d292c51862292c51084d4a4b1462135291852c7205a7438b188152a4b154205a4b4b31c82453a92c6a453b2614a490d15a19402798e59b633c618b71532824bc8b9081e6378660b714a2404086c0a80fc16815000ff21ff50ffc85fd42ff997f8cbfa65fc32ff20ff507fe63fe31fe98ff0c7fe43fe21fe90ff087fc81fd40ff987f8c3fa61fc30ff907f883fa41fc20ff887f843fa21fc10
def g63H10 (j : Nat) : Nat := (if j<1 then 0x2f624c000000000000000000003d9b00000000000000000000000000000000000000000000000000000000e024000000000000000000000000000000000000000000000000205500000000000000000000061c4000a298000361c00082b68f960778bd0000000a508000000000000000000000854000150e0000000a6240000000000368e59c00000000000000c44000005fc00000000000000000531c000000004200000000000000e2d000000000000000000316c0000000c6b0000000936000015454ba00000000000000018c0000000000b4f00000000000000000000000000003d930000000c0340002510000000207d000000000000000000000000000000000000000000839c00063138a852740004104000000000082b8000b6a4000000000000034c900000d50000000000000000000000003c393254000000000000000000000000000000000000000000000000345a000151e00000002444000000000000014f40000000529c00000000000000000000000000000000001cfb00000000000000000000000000000000000000000000000000268000d2f8000000000090d4000000000002ac000000111cd678000f41c000a5a0000000096fc47400085000000003d94000000000000000000000e6428650000000000000000000000000000000344f0000000405800084f8000000000000000000001d8400028ac0000000c1a8000000096e00000bf00000000001c200001534000046ef1840000000cc5000000031a4000000000000000000000000726c0000000000a240000000000000034a90000000b2300000000000e0600005208000d45e14c000110f0000000000204c000045205340000002c98036400044c800000000000003133f0319430000000362dc5700000000000000000000000840000000000000000000000000000000d3d4000000000000000000000000f5d400000004c80000c6c20ccc6683e8000000000000000000000000000000000000000000000000188400000000000000000000000000008190000000256985220db00000000001d0815c000041604df0000000000000050040000002112000000000000000000000651400000000000003c3700000000000000a5f80000000000000253d000000000000000000000000000050f400000000000000000265800014584ca0000000000000000000000000000000207f00000000000000a24a118a02e960000000000000000000000704000036a000000000000000000000000000000000000000000000000028ec60b80000000000000000000011a10000152d2ec000000000000000000000000000352b0000000c617ce4000000000000060348e45000a01618043201403208004002700258008200658400049209040 else (if j<2 then 0xa63000000000000002515a3440000385cd40003c790000000000058a0000000000000000000000000000000095c000000000014a400000001028000000000071700000000000d6740000000000000000000000000000000000000061c181f00000000002113b1140000002d740000114737b09100000000000000000000000000000000000263847300000000000000969247ab2cc00076688ea00000000000000346c000000213600025630001cc07100000019c000e0480000000000000000000000000000000a17c000a34800000000000000000000096c0000000000248d00000000000000000311f00000000000d41958800000000000000d25000000000000000000d2300000000002c2700000000000000a3f000000000000000000000000000000000001c4a92d800000000000000000120c000a69dc510000000000000000000000003ce20000000752c0000000000233c00000000000002849000152700000000000d310000000000000000000000000000000000000000000002d3f8428c08000218100000000000000000000000000000000000000000000000000000000000000000000000003135c340000000000000000000000000000000092e0000000000034dc000000000062bfc7825aa4a300000000002921000000000000008590000000000000010f7e3bbc440003d6d0000000000000000000000000000000000000000000000000000000000000002138000000000000000006634000000000000000000396846000000000010f6d6ad83f000000000000000002101000288f0000000e43000000000000000000000000023f400004b40000003c7b0000000000000000024a500000000000000201d1590000000838000000000000000000c27c00081780000000000000390900e800010a8000a6800000000000000000000000000000000000000000038ef00028e6000198f00000000000000f2c00000001191000086800000000000000000000075ac000000000000005920000000000000000000000000000000000000000000000000812000000000000000000b67d00f8409d46000000000000000000000b4a00000000000000000024e800000000000000000000000033e2165a4ec0000000000000000000000000000000857c9490000000916400000000000000000000000044b00000000000d30c00000000000001813b0380000000000b4b8000f620000000000000000000000000000350d000000000000000000000135e8810000000000000000000000000000000000000000000000000000000000000000000000c56800000028b932164250000000000000000000000000000f11dce800000000000000c2a80000000000a1f8000400000000000000000000000000005f3c880000000000000000000000 else 0x2598000000095d8000b6080000000000000310b05e24ebe1b755d00000000000000c0a784b000000000000000003497b1d40000000000000000000000000000000607188bb4e2499001414e00031a6b4a4000156000000000000000d2a00000000001d5470c4000000000061dc00000000000000000000202c0000000630ac2200000000000000e090000000000000000000000000000000000000000000000000283e000000000000000000000a5c80000002cda000000000038a0000000000019610000000000000000000007158000000183c0000000000303b000000020a38060000000000000043c400000000000000000000000000000000000000c21a0ed000045d506400000000000000000325000000000000000014000000026a99830000000000000000000000000000000000000000000000000000000000000000003904000000000019710000000c5eacdc0000000000000051da0320002966834c00000035500000000e35ac040000000000000000000000000000a0e0000132c000000000093fc00000029a20000924000000016b889c0000000d65c0000000000606c000b38c00052c40000000000000081500000000000000000000000000000000000000000000000000239453000000093f8000000000095dc000000000000000000000000000000000000004464000000000081805396286d530000000414141113cc00000000000000000a1d00000000000000000000000340000000000000000000000000000f55800000000000003599533400000000000000000000000000014bc00000002098179000000000029ad0000d4700000000000000b418000000349e0001d7bd258000000000000000000000000000000000014c60000000e078000108c0000000000000000000030ccb55400000000000000000f306d200000000259d080000394f0000000321c00044bc000000000000000000000000000000000021000000000000000011f00000000000200c000000000000000000000000000351a356c000000143600011570000000000000000034b520680000000000000000000000008498000000000061c80000000000000000000000000000000861a42b000000000000000000000000002dc600000000000000000000000000c3c08f2a3a70dd0002c6fa05c000000000000000000000000000000000000000000000000000000010cee2c800000000000000000000000000000000000000000000052dc00000000003188000000054a0001d73640d995000000062280000000000d4c310500034a200000000002d7d900804d30c0000069400000000000000c89257800000000000002c4300000000000000000000000000000000000000212200000000000000d6b000000000000000))
def g63D11 (j : Nat) : Nat := 0x1330bf
def g63H11 (j : Nat) : Nat := 0x2810000080000000000000000000000c900000010000000000057f700066c00e440000000000000000000000002d4000000000000000438000000000000003470000000000000000000025a050000000000f3400064000000000000000009190ba608cb4b43000006280000000000500000057c000000000000003dd000000000000000003de0000000000000000038200000922cf000000019306a9500000520
def g63L : Nat → Packing
  | 5 => (7,6,5,0,0,3,0,g63D5)
  | 6 => (62,5,5,0,0,9,0,g63D6)
  | 7 => (452,4,5,0,0,14,0,g63D7)
  | 8 => (1032,3,5,0,0,16,0,g63D8)
  | 9 => (431,2,5,0,0,15,0,g63D9)
  | 10 => (32,1,5,0,0,11,0,g63D10)
  | 11 => (1,0,5,0,0,0,0,g63D11)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 35 0 8 3 1 g63H6
  | 7 => lookupWord 12 193 3 11 6 1 g63H7
  | 8 => lookupWord 90 911 5 14 9 1 g63H8
  | 9 => lookupWord 206 6199 3 16 11 1 g63H9
  | 10 => lookupWord 86 1731 3 14 9 1 g63H10
  | 11 => lookupWord 6 135 2 10 5 1 g63H11
  | _ => fun _ => none
def g63 : Forest := ⟨63,11,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 7=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1 : block g63 6 1 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_49 : block g63 6 49 13=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 62=true := (@block_merge g63 6 0 1 61 g63P6_0 (@block_merge g63 6 1 48 13 g63P6_1 g63P6_49))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_3 : block g63 7 3 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_51 : block g63 7 51 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_99 : block g63 7 99 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_147 : block g63 7 147 32=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_179 : block g63 7 179 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_227 : block g63 7 227 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_275 : block g63 7 275 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_323 : block g63 7 323 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_371 : block g63 7 371 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_419 : block g63 7 419 33=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 452=true := (@block_merge g63 7 0 179 273 (@block_merge g63 7 0 51 128 (@block_merge g63 7 0 3 48 g63P7_0 g63P7_3) (@block_merge g63 7 51 48 80 g63P7_51 (@block_merge g63 7 99 48 32 g63P7_99 g63P7_147))) (@block_merge g63 7 179 144 129 (@block_merge g63 7 179 48 96 g63P7_179 (@block_merge g63 7 227 48 48 g63P7_227 g63P7_275)) (@block_merge g63 7 323 48 81 g63P7_323 (@block_merge g63 7 371 48 33 g63P7_371 g63P7_419))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_10 : block g63 8 10 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_58 : block g63 8 58 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_106 : block g63 8 106 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_154 : block g63 8 154 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_202 : block g63 8 202 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_250 : block g63 8 250 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_298 : block g63 8 298 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_346 : block g63 8 346 38=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_384 : block g63 8 384 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_432 : block g63 8 432 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_480 : block g63 8 480 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_528 : block g63 8 528 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_576 : block g63 8 576 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_624 : block g63 8 624 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_672 : block g63 8 672 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_720 : block g63 8 720 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_768 : block g63 8 768 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_816 : block g63 8 816 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_864 : block g63 8 864 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_912 : block g63 8 912 18=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_930 : block g63 8 930 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_978 : block g63 8 978 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1026 : block g63 8 1026 6=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 1032=true := (@block_merge g63 8 0 528 504 (@block_merge g63 8 0 250 278 (@block_merge g63 8 0 106 144 (@block_merge g63 8 0 10 96 g63P8_0 (@block_merge g63 8 10 48 48 g63P8_10 g63P8_58)) (@block_merge g63 8 106 48 96 g63P8_106 (@block_merge g63 8 154 48 48 g63P8_154 g63P8_202))) (@block_merge g63 8 250 134 144 (@block_merge g63 8 250 48 86 g63P8_250 (@block_merge g63 8 298 48 38 g63P8_298 g63P8_346)) (@block_merge g63 8 384 48 96 g63P8_384 (@block_merge g63 8 432 48 48 g63P8_432 g63P8_480)))) (@block_merge g63 8 528 288 216 (@block_merge g63 8 528 144 144 (@block_merge g63 8 528 48 96 g63P8_528 (@block_merge g63 8 576 48 48 g63P8_576 g63P8_624)) (@block_merge g63 8 672 48 96 g63P8_672 (@block_merge g63 8 720 48 48 g63P8_720 g63P8_768))) (@block_merge g63 8 816 114 102 (@block_merge g63 8 816 48 66 g63P8_816 (@block_merge g63 8 864 48 18 g63P8_864 g63P8_912)) (@block_merge g63 8 930 48 54 g63P8_930 (@block_merge g63 8 978 48 6 g63P8_978 g63P8_1026)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_4 : block g63 9 4 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_52 : block g63 9 52 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_100 : block g63 9 100 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_148 : block g63 9 148 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_157 : block g63 9 157 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_205 : block g63 9 205 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_253 : block g63 9 253 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_301 : block g63 9 301 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_349 : block g63 9 349 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_397 : block g63 9 397 34=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 431=true := (@block_merge g63 9 0 157 274 (@block_merge g63 9 0 52 105 (@block_merge g63 9 0 4 48 g63P9_0 g63P9_4) (@block_merge g63 9 52 48 57 g63P9_52 (@block_merge g63 9 100 48 9 g63P9_100 g63P9_148))) (@block_merge g63 9 157 144 130 (@block_merge g63 9 157 48 96 g63P9_157 (@block_merge g63 9 205 48 48 g63P9_205 g63P9_253)) (@block_merge g63 9 301 48 82 g63P9_301 (@block_merge g63 9 349 48 34 g63P9_349 g63P9_397))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_0 : block g63 10 0 32=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B10 : block g63 10 0 32=true := g63P10_0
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

def flatValue (x : Fin 6 → Bool) : Bool := Nat.testBit (4276808392 * 2 ^ 32 + 4242598016) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem flat_correct : ∀ x : Fin 6 → Bool, sixEdge x = flatValue x := by decide +kernel

def monoWitness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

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

end PEqualNP.Outside.L_meta_90409

open PEqualNP.Outside.L_meta_90409 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_90409 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808392 * 2 ^ 32 + 4242598016) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808392 * 2 ^ 32 + 4242598016) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
