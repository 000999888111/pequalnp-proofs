import PEqualNP.Defs

-- The live-state and cofactor checker is adapted from PEqualNP/Outside/L_meta_8459.lean (Apache-2.0),
-- which follows L_meta_1674, L_meta_670 and L_meta_1667 (Apache-2.0).
-- The handling of circuits with a NOT gate follows PEqualNP/Outside/L_meta_10458.lean and L_meta_8463.lean (Apache-2.0).
-- Bits 0-8 of a mask are the free inputs and bits 11 and up the inputs fixed to one; all other inputs are zero.

namespace PEqualNP.Outside.L_meta_89227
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
def graph : Sig := 0xeee8e8e0eac0c880eee8e8e0eac0c880eee8e8e0eac0c880eee8e8e0eac0c880eee8e8e0eac0c880eee8e8e0eac0c880eee8e8e0eac0c880eee8e8e0eac0c880
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 1 && ((x 2 && (x 0 || (x 3 || (x 4 || x 5)))) || ((x 4 && (x 5 && (x 0 || x 3))) || (x 0 && x 3)))) || (x 0 && ((x 2 && x 5) || (x 3 && x 4)))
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
  (x 1 &&& ((x 2 &&& (x 0 ||| (x 3 ||| (x 4 ||| x 5)))) ||| ((x 4 &&& (x 5 &&& (x 0 ||| x 3))) ||| (x 0 &&& x 3)))) ||| (x 0 &&& ((x 2 &&& x 5) ||| (x 3 &&& x 4)))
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
  (x 1 &&& ((x 2 &&& (x 0 ||| (x 3 ||| (x 4 ||| x 5)))) ||| ((x 4 &&& (x 5 &&& (x 0 ||| x 3))) ||| (x 0 &&& x 3)))) ||| (x 0 &&& ((x 2 &&& x 5) ||| (x 3 &&& x 4)))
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
def sixEdge (x : Fin 6 → Bool) := (x 1 && ((x 2 && (x 0 || (x 3 || (x 4 || x 5)))) || ((x 4 && (x 5 && (x 0 || x 3))) || (x 0 && x 3)))) || (x 0 && ((x 2 && x 5) || (x 3 && x 4)))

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
def neighborRow (i : Fin 6) : Nat := [6, 5, 3, 3, 6, 5].getD i.val 0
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

def g4109Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffffffffffffdd,0xffffffffffffffffffffffffffffffffffffd1),(0x0,0x0),(0xffffffffffffffffffffffffffffffffffffe7,0x24),(0x3a,0xa),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4109C : List ColumnInfo := []
def g4109A : List (List Nat) := [[]]
def g4109D3 (j : Nat) : Nat := 0x7
def g4109L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g4109D3)
  | _ => emptyPacking
def g4109I (_ _ : Nat) : Option (Nat × Nat) := none
def g4109 : Forest := ⟨4109,3,fun i => g4109Y[i]?.getD (0,0),g4109C,g4109A,g4109L,g4109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4109P3_0 : block g4109 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4109B3 : block g4109 3 0 1=true := g4109P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4109T : checkedTables g4109 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4109 0 0 0 = true)
  · exact (rfl : block g4109 1 0 0 = true)
  · exact (rfl : block g4109 2 0 0 = true)
  · exact g4109B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4109G : graphValid g4109 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4109 : Lower true (varsX 4109) (graphGoal 4109) 4 := lower_forest (g:=g4109) (i:=0) (hints:=134479876) (before_sound [] baseKnown) g4109G g4109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4109 := extendKnown [] 4 [(4109,[]),(8227,[83,33]),(34854,[83,16]),(36905,[50,82]),(67610,[50,66,16]),(69657,[50,66]),(81927,[49,33]),(81939,[67,33]),(98311,[49,33]),(98315,[33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4109 : Known true K4109 := extend_ok (m:=4109) baseKnown low4109 (by decide +kernel)
def g2078Y : Array (Bits × Bits) := #[(0x0,0x0),(0xfffffffffffffffffffffffffffffffffd0ff7,0xfffffffffffffffffffffffffffffffffd4495),(0xfffffffffffffffffffffffffffffffffe09bb,0x28b2a),(0x3fe4c,0x21a40),(0x3f038,0x1e5b8),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2078C : List ColumnInfo := []
def g2078A : List (List Nat) := [[]]
def g2078D3 (j : Nat) : Nat := 0xf
def g2078L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g2078D3)
  | _ => emptyPacking
def g2078I (_ _ : Nat) : Option (Nat × Nat) := none
def g2078 : Forest := ⟨2078,3,fun i => g2078Y[i]?.getD (0,0),g2078C,g2078A,g2078L,g2078I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2078P3_0 : block g2078 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2078B3 : block g2078 3 0 1=true := g2078P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2078T : checkedTables g2078 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2078 0 0 0 = true)
  · exact (rfl : block g2078 1 0 0 = true)
  · exact (rfl : block g2078 2 0 0 = true)
  · exact g2078B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2078G : graphValid g2078 (boundsBefore K4109) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2078 : Lower true (varsX 2078) (graphGoal 2078) 4 := lower_forest (g:=g2078) (i:=0) (hints:=550024775680) (before_sound K4109 V4109) g2078G g2078T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2078 := extendKnown K4109 4 [(2078,[]),(2094,[84,50]),(16407,[66,48,16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2078 : Known true K2078 := extend_ok (m:=2078) V4109 low2078 (by decide +kernel)
def g4149Y : Array (Bits × Bits) := #[(0x18fada,0x8631a),(0x0,0x0),(0xfffffffffffffffffffffffffffffffffff775,0xffffffffffffffffffffffffffffffffe00045),(0x0,0x0),(0x31aae,0x17b2a2),(0xfffffffffffffffffffffffffffffffffc1dab,0x1edda8),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4149C : List ColumnInfo := []
def g4149A : List (List Nat) := [[],[84],[64],[80],[64,80],[80,64]]
def g4149D3 (j : Nat) : Nat := 0x2790e209d43883a48020af42442b10910ae42042b50810
def g4149D4 (j : Nat) : Nat := 0x1f883e907c20fe21f843e887c10
def g4149H4 (j : Nat) : Nat := 0x2c13020a000000000000848a1400710000000082400000c60000000000000000000070c4b
def g4149D5 (j : Nat) : Nat := 0xf
def g4149H5 (j : Nat) : Nat := 0x46c0000000000000580000000e78000018d000008140000000366010039300000000000000000084e00000000000000003ce9080064918430000009c0025100000000000000059800003c300000000000016e000000035a00250000000025d001c61900
def g4149L : Nat → Packing
  | 3 => (7,2,1,0,0,0,0,g4149D3)
  | 4 => (7,1,1,0,0,0,0,g4149D4)
  | 5 => (1,0,1,0,0,0,0,g4149D5)
  | _ => emptyPacking
def g4149I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 2 29 0 10 3 3 g4149H4
  | 5 => lookupWord 4 79 4 10 3 3 g4149H5
  | _ => fun _ => none
def g4149 : Forest := ⟨4149,5,fun i => g4149Y[i]?.getD (0,0),g4149C,g4149A,g4149L,g4149I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4149P3_0 : block g4149 3 0 7=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4149B3 : block g4149 3 0 7=true := g4149P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4149P4_0 : block g4149 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4149B4 : block g4149 4 0 7=true := g4149P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4149P5_0 : block g4149 5 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4149B5 : block g4149 5 0 1=true := g4149P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4149T : checkedTables g4149 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4149 0 0 0 = true)
  · exact (rfl : block g4149 1 0 0 = true)
  · exact (rfl : block g4149 2 0 0 = true)
  · exact g4149B3
  · exact g4149B4
  · exact g4149B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4149G : graphValid g4149 (boundsBefore K2078) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4149 : Lower true (varsX 4149) (graphGoal 4149) 6 := lower_forest (g:=g4149) (i:=0) (hints:=141012366524420) (before_sound K2078 V2078) g4149G g4149T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4149 := extendKnown K2078 6 [(4149,[]),(4156,[48]),(8219,[83,67,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4149 : Known true K4149 := extend_ok (m:=4149) V2078 low4149 (by decide +kernel)
def g65563Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffffffffee7,0xffffffffffffffffffffffffffffffffffc6c5),(0xfffffffffffffffffffffffffffffffffffdf9,0xffffffffffffffffffffffffffffffffffc969),(0x0,0x0),(0xf5e,0x3d16),(0xfffffffffffffffffffffffffffffffffff3bf,0x22ba),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g65563C : List ColumnInfo := [(0,8,81939,0,4),(0,2,69657,0,4),(0,16,98315,0,4),(0,1,67610,0,4)]
def g65563A : List (List Nat) := [[],[67],[49],[65],[16],[48],[64],[16,67],[48,65]]
def g65563D3 (j : Nat) : Nat := 0x8028023ca621021e02108010
def g65563D4 (j : Nat) : Nat := 0x4088058702f90810bc42043e08010
def g65563H4 (j : Nat) : Nat := 0x141000008000
def g65563D5 (j : Nat) : Nat := 0x83227c10
def g65563H5 (j : Nat) : Nat := 0x1401080000000f07c400000a14000000000000470009400000000000000024600000
def g65563D6 (j : Nat) : Nat := 0x3904f
def g65563H6 (j : Nat) : Nat := 0x9a880000000000000000000086600000000001a10a000000000
def g65563L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g65563D3)
  | 4 => (3,2,2,0,0,5,0,g65563D4)
  | 5 => (1,1,2,0,0,0,0,g65563D5)
  | 6 => (1,0,2,0,0,0,0,g65563D6)
  | _ => emptyPacking
def g65563I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 9 0 9 1 4 g65563H4
  | 5 => lookupWord 1 31 0 10 2 4 g65563H5
  | 6 => lookupWord 1 25 0 9 1 4 g65563H6
  | _ => fun _ => none
def g65563 : Forest := ⟨65563,6,fun i => g65563Y[i]?.getD (0,0),g65563C,g65563A,g65563L,g65563I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563P3_0 : block g65563 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65563B3 : block g65563 3 0 2=true := g65563P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563P4_0 : block g65563 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65563B4 : block g65563 4 0 3=true := g65563P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563P5_0 : block g65563 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65563B5 : block g65563 5 0 1=true := g65563P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563P6_0 : block g65563 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g65563B6 : block g65563 6 0 1=true := g65563P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563T : checkedTables g65563 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g65563 0 0 0 = true)
  · exact (rfl : block g65563 1 0 0 = true)
  · exact (rfl : block g65563 2 0 0 = true)
  · exact g65563B3
  · exact g65563B4
  · exact g65563B5
  · exact g65563B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g65563G : graphValid g65563 (boundsBefore K4149) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low65563 : Lower true (varsX 65563) (graphGoal 65563) 7 := lower_forest (g:=g65563) (i:=0) (hints:=206561088010) (before_sound K4149 V4149) g65563G g65563T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K65563 := extendKnown K4149 7 [(65563,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V65563 : Known true K65563 := extend_ok (m:=65563) V4149 low65563 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffff8f3cff7cee8f,0xffffffffffffffffffffffffff001c6de9ac87),(0xf7c7fedb7ff2,0xaa4128f26672),(0xfffffffffffffffffffffffffff8ff0fe7f97d,0xffffffffffffffffffffffffff45ae9605d969),(0xff07f31996da,0xfeffd7199298),(0x0,0x0),(0xfffffffffffffffffffffffffffff803a6a5ad,0xfff3ebb6258c),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(8,4,8227,0,4),(32,2,4109,0,4),(0,40,81927,0,4),(0,1,2094,0,4)]
def g47A : List (List Nat) := [[],[33,83]]
def g47D4 (j : Nat) : Nat := 0x8f59642043e02108010
def g47D5 (j : Nat) : Nat := 0x200841210840832044020001154854874a0f101402fca010df94b10df21621bd54042fca4085f14810df21021f421043f640087e08010
def g47H5 (j : Nat) : Nat := 0x464
def g47D6 (j : Nat) : Nat := 0x6406832234088110c80bfb5b300fc21ff10fc10de31dc31
def g47H6 (j : Nat) : Nat := 0x16ed200002500000146d200000000000002996600000000103b2800000000504000000000000013c100000000000000005034400
def g47D7 (j : Nat) : Nat := 0x1207f
def g47H7 (j : Nat) : Nat := 0xd200f300000000000000006a00000000008b0000000000000000a80000000000000000990044a100000000
def g47L : Nat → Packing
  | 4 => (2,3,2,0,0,0,0,g47D4)
  | 5 => (10,2,2,0,0,7,0,g47D5)
  | 6 => (5,1,2,0,0,6,0,g47D6)
  | 7 => (1,0,2,0,0,0,0,g47D7)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 11 0 6 1 1 g47H5
  | 6 => lookupWord 7 49 0 9 4 1 g47H6
  | 7 => lookupWord 1 43 0 8 3 1 g47H7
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
theorem g47P5_0 : block g47 5 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 10=true := g47P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_2 : block g47 6 2 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 5=true := (@block_merge g47 6 0 2 3 g47P6_0 g47P6_2)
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
theorem g47G : graphValid g47 (boundsBefore K65563) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 8 := lower_forest (g:=g47) (i:=0) (hints:=175922263886342) (before_sound K65563 V65563) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K65563 8 [(47,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V65563 low47 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[(0xfffffffffffffffffffffffffffffce3f0b3cd,0xfffffffffffffffffffffffffffff461f3d30d),(0xffffffffffffffffffffffffffffff3c3fdcff,0xd2815d8f6),(0xffffffffffffffffffffffffffffffffffef73,0xfffffffffffffffffffffffffffff296ea2663),(0x0,0x0),(0xfc03f169e,0xfdbbf1698),(0xfffc07bac,0xbff0c698c),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(0,48,98311,0,4),(16,4,8227,0,4),(0,2,4149,0,6),(0,17,34854,0,4)]
def g55A : List (List Nat) := [[],[80]]
def g55D4 (j : Nat) : Nat := 0x2766115020
def g55D5 (j : Nat) : Nat := 0x2100c01e7140bf290817e54082f8a8107e10020
def g55H5 (j : Nat) : Nat := 0xd00000000
def g55D6 (j : Nat) : Nat := 0xbc040731240fc40fc20
def g55H6 (j : Nat) : Nat := 0x12c340000c86c0000000000
def g55D7 (j : Nat) : Nat := 0x6909f
def g55H7 (j : Nat) : Nat := 0x4b5b00000
def g55L : Nat → Packing
  | 4 => (1,3,2,0,0,0,0,g55D4)
  | 5 => (4,2,2,0,0,5,0,g55D5)
  | 6 => (2,1,2,0,0,5,0,g55D6)
  | 7 => (1,0,2,0,0,0,0,g55D7)
  | _ => emptyPacking
def g55I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 8 0 6 1 1 g55H5
  | 6 => lookupWord 1 17 0 7 2 1 g55H6
  | 7 => lookupWord 1 10 0 6 1 1 g55H7
  | _ => fun _ => none
def g55 : Forest := ⟨55,7,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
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
theorem g55P5_0 : block g55 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B5 : block g55 5 0 4=true := g55P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_0 : block g55 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B6 : block g55 6 0 2=true := g55P6_0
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
theorem low55 : Lower true (varsX 55) (graphGoal 55) 8 := lower_forest (g:=g55) (i:=0) (hints:=176334178093574) (before_sound K47 V47) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K47 8 [(55,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V47 low55 (by decide +kernel)
def g2110Y : Array (Bits × Bits) := #[(0x0,0x0),(0x4063ff4cdb4778,0x6610944138),(0xffffffffffffffffffffffffbf831fccae59c7,0xffffffffffffffffffffffff0624014a2a0847),(0xc1fde0b359aa8e,0x128589a1498a84),(0xc1fe00f772b536,0xe57a125e323512),(0xfffffffffffffffffffffffffe0000c464feb9,0xf9d3dca444f6a8),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2110C : List ColumnInfo := [(4,32,67610,0,4),(8,16,34854,0,4),(16,0,2094,0,4),(32,0,2078,0,4)]
def g2110A : List (List Nat) := [[],[50,84]]
def g2110D4 (j : Nat) : Nat := 0xcd15121443345484110
def g2110D5 (j : Nat) : Nat := 0x402300884200c84041040198a9f2a545153e54c002a2828000bf280877d5010efca198df54331bfa82437c50486faa3985f54430bfa94217d5284378a8885fd4910bea9221f521443ec20884f15110
def g2110H5 (j : Nat) : Nat := 0x31000000900000
def g2110D6 (j : Nat) : Nat := 0x6421014190130508880fcb613cf000fc43ff31fd21ff30fc30fe10fd10
def g2110H6 (j : Nat) : Nat := 0xd5283d20000003d6000000000000059a4400000030fc800000016d00001d80000000000000000000000000000000000000000000000000000000000000018e00000c3640000000009780001e5c18000000004480100
def g2110D7 (j : Nat) : Nat := 0x205f
def g2110H7 (j : Nat) : Nat := 0xd8000000004a002b6299000000000000000000000000000071ed00c400000000000000000000000000000000000000000000000000000000000000000000000000002300a50000000000d000000026
def g2110L : Nat → Packing
  | 4 => (2,3,2,0,0,0,0,g2110D4)
  | 5 => (16,2,2,0,0,7,0,g2110D5)
  | 6 => (7,1,2,0,0,6,0,g2110D6)
  | 7 => (1,0,2,0,0,0,0,g2110D7)
  | _ => emptyPacking
def g2110I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 9 0 6 1 1 g2110H5
  | 6 => lookupWord 3 75 3 9 4 1 g2110H6
  | 7 => lookupWord 2 79 0 8 3 1 g2110H7
  | _ => fun _ => none
def g2110 : Forest := ⟨2110,7,fun i => g2110Y[i]?.getD (0,0),g2110C,g2110A,g2110L,g2110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P4_0 : block g2110 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B4 : block g2110 4 0 2=true := g2110P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P5_0 : block g2110 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P5_1 : block g2110 5 1 15=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B5 : block g2110 5 0 16=true := (@block_merge g2110 5 0 1 15 g2110P5_0 g2110P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P6_0 : block g2110 6 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B6 : block g2110 6 0 7=true := g2110P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P7_0 : block g2110 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B7 : block g2110 7 0 1=true := g2110P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110T : checkedTables g2110 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2110 0 0 0 = true)
  · exact (rfl : block g2110 1 0 0 = true)
  · exact (rfl : block g2110 2 0 0 = true)
  · exact (rfl : block g2110 3 0 0 = true)
  · exact g2110B4
  · exact g2110B5
  · exact g2110B6
  · exact g2110B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110G : graphValid g2110 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2110 : Lower true (varsX 2110) (graphGoal 2110) 8 := lower_forest (g:=g2110) (i:=0) (hints:=141287513131008) (before_sound K55 V55) g2110G g2110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2110 := extendKnown K55 8 [(2110,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2110 : Known true K2110 := extend_ok (m:=2110) V55 low2110 (by decide +kernel)
def g4157Y : Array (Bits × Bits) := #[(0x3da4763c23e,0x1b2042b001e),(0x0,0x0),(0xfffffffffffffffffffffffffffda5aabd13c5,0xffffffffffffffffffffffffffc00800000381),(0x1e5e75466ce8,0x3e40f1044c60),(0x47ba4ebd36,0x885caceb834),(0xffffffffffffffffffffffffffe06632f0fc5b,0x337722f0f44a),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4157C : List ColumnInfo := [(1,0,4156,0,6),(4,16,36905,0,4),(48,0,4109,0,4),(8,0,4149,0,6),(4,32,69657,0,4)]
def g4157A : List (List Nat) := [[],[84],[48],[48,84]]
def g4157D3 (j : Nat) : Nat := 0xe0843d4b6050930
def g4157D4 (j : Nat) : Nat := 0xe0082040000d3300000034c21ec0a12619ad4b6050930c3ac9a9ca69045f7654c534830f32a8621a411ddd951145208dee4b28868861f64d8d524430fb20c6a92219618f6054910
def g4157H4 (j : Nat) : Nat := 0x0
def g4157D5 (j : Nat) : Nat := 0x361021880840058021061822021062040861821600841601600858021861021861042000875821021040800821801000800842060c02180b45a2d1689c4e2d660b45a2d180618c2d13b18cc72391e0f0bd079c90278180b562ab4f8b4307239060e472168b5268a39204e466391e0e4662d09c5a51228c07e27180d85a27138c04e27138b44e270f060300f0027f62542439fd815110e7f62540439fd855010e7f62542319f58b504c67f6254031ded89500c77962540319fd8552cc27f6254730b7d8931cc35d524c730b7588434c35c43d49309f195424c39c4350930bed81424c2be64d4d20af59353482be6494d20af592534835f5394d20be58253482fb6054d20d754c534827e6590d209f596434827e6510d209f594434839d4310d20be580434827d6594520ddd4651482f96094520b7d8d51482dc6354520bed8151482de6314520b758c514837551145209f996314827d658c520be582314827f654c5209f19531482bf644c520af191314827e650c5209f59431482be640c520af59031482f9600c520bd586534427e6510d109f59443442f56110d10be58043442dc6354910bdd85524435f6354910d718d524427f6154910ddd85524437b60549109f997324427d65cc910dbd4b32442f960cc910bd99621442fb6048510fcd8121443eb5248110fcd8520443f06148110fa48520443e12148110
def g4157H5 (j : Nat) : Nat := 0x600000000000722870000000000000000000000303000000000000000b271100000de4000000000000002400000000000f18000000000000002c100000508000000000000000000000000144000000000000000000000000000000b17d000000002
def g4157D6 (j : Nat) : Nat := 0x3010411490088420c3010a180411c03140218c500882084020822040b0c815863004420c300f622064180411468088440c241082d84446c241161808480c411002087010435905008a3008221261140524021903012c55c08110a482c22102b8084005626f04089bc08226f01209b0903d9af3bcef3bcf4cd332d95b1dc7708572d9bced9b26c9abe9aa166b95a4188a087b9d46e9a0619715713d48d043bcd02c4971f4630bc490bc2f05400fea1261ff53483fca6907f54d20fe29a41fe43483fa86907f10d20ffa8a41fe51483faa2907f14520ff98a41fe31483fa62907f0c520ff29a21fc53443f886887fd4910fea9221ff32443fa42885f54243bea88877d5010efaa118dfd4131bea80637d52cc2faa398774c730ee21a617f524c3be64985fd4520bea96217f52442faa4887d88510fa90a21f9204433a8621cfd51319e2a2633e540c67aa818de54031
def g4157H6 (j : Nat) : Nat := 0x2098003c1c0000000003455601000000000181800000000000001478001824718b0eb0ec0018160001224150000a8a000347e000a2280000010366058000000000f0d0000000000000000000000000018100010300000002e420000000000c7800040bfa43c29e158128003423c093a0d433952892918a07c00000000060e40000000000001005327000441b27e20a20600000016200000000000a220000cd4696000113d89309724a70dc12000000000068cd48ee2f08400000000000000000000037181800014c000000000106a0007130000000000000000348341c00068e80000000000000000a1000058b00012385033414000000414800000000000000000000006000000000fbb0000000000b0ae02d930000000f16c02000000000000000016420000003c930460005110000000c96b01c85c000000203d464115e9504d094a84000020f80014190000000c5104300020f6443e1e401a08d85650241a5036f7e010c437140289860000c0008ce
def g4157D7 (j : Nat) : Nat := 0xb82412e08444b81216e0484b81412e09045b038121ac40844b20115084c05340110ad0045873e1bcc859260f464250c03400fe43fd43fc43ff31fe31fd31fc31ff30fd30fd20ff10fd10
def g4157H7 (j : Nat) : Nat := 0xd7800000000000023c000000000000000002826c50000000000860000c5549c0000000010b78a400000367400298400000080ae5556800000365141c000001c14000000000000000000002094000003036c88000000000000000000002086800000000498003420002e60000000000000000000000000000000000000000003c2c00204000000000000000000000000000000000382be5800000000000153c00000e81800286c000000000000000002010000000000000001e2000000000000258c0000034b103c00000000363400000000385c000980090000001c68000cb8000000000000000000000000000002a68000000001d8b4a0000000000000000000000001618003878000c6400000000324c000000000001240000dac0000000000000000000000038700000000000000000000000000000011b40008bd05b4440008a8000000000002480000000003c7608c00000000000000000000000020000000000000000000000000000000000000000000000000000000000000000133c000000000000000001848000000000038000c4c0035b000247c000000000000000000dba97c000000000000001cad1aa0300000000000008040000000000000000016060002
def g4157D8 (j : Nat) : Nat := 0xc05f
def g4157H8 (j : Nat) : Nat := 0x1300064b5e950014a002cb000000000000000000000000000000001400000000000000001240000000000000001648c00000000038261000a1400000000016100000002a0a040000348000000000000000002d8318000000000000002c300000000000000000000000007d000003b37500006c0000007000000000000000000000000c
def g4157L : Nat → Packing
  | 3 => (1,5,3,0,0,0,0,g4157D3)
  | 4 => (10,4,3,0,0,5,0,g4157D4)
  | 5 => (77,3,3,0,0,9,0,g4157D5)
  | 6 => (48,2,3,0,0,10,0,g4157D6)
  | 7 => (12,1,3,0,0,9,0,g4157D7)
  | 8 => (1,0,3,0,0,0,0,g4157D8)
  | _ => emptyPacking
def g4157I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 8 0 7 1 2 g4157H4
  | 5 => lookupWord 2 91 1 10 4 2 g4157H5
  | 6 => lookupWord 21 219 5 13 7 2 g4157H6
  | 7 => lookupWord 15 307 2 12 6 2 g4157H7
  | 8 => lookupWord 5 107 2 10 4 2 g4157H8
  | _ => fun _ => none
def g4157 : Forest := ⟨4157,8,fun i => g4157Y[i]?.getD (0,0),g4157C,g4157A,g4157L,g4157I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P3_0 : block g4157 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B3 : block g4157 3 0 1=true := g4157P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P4_0 : block g4157 4 0 10=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B4 : block g4157 4 0 10=true := g4157P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P5_0 : block g4157 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P5_1 : block g4157 5 1 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P5_49 : block g4157 5 49 28=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B5 : block g4157 5 0 77=true := (@block_merge g4157 5 0 1 76 g4157P5_0 (@block_merge g4157 5 1 48 28 g4157P5_1 g4157P5_49))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P6_0 : block g4157 6 0 6=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P6_6 : block g4157 6 6 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P6_25 : block g4157 6 25 23=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B6 : block g4157 6 0 48=true := (@block_merge g4157 6 0 6 42 g4157P6_0 (@block_merge g4157 6 6 19 23 g4157P6_6 g4157P6_25))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P7_0 : block g4157 7 0 12=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B7 : block g4157 7 0 12=true := g4157P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157P8_0 : block g4157 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4157B8 : block g4157 8 0 1=true := g4157P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157T : checkedTables g4157 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4157 0 0 0 = true)
  · exact (rfl : block g4157 1 0 0 = true)
  · exact (rfl : block g4157 2 0 0 = true)
  · exact g4157B3
  · exact g4157B4
  · exact g4157B5
  · exact g4157B6
  · exact g4157B7
  · exact g4157B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4157G : graphValid g4157 (boundsBefore K2110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4157 : Lower true (varsX 4157) (graphGoal 4157) 9 := lower_forest (g:=g4157) (i:=0) (hints:=141012500742148) (before_sound K2110 V2110) g4157G g4157T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4157 := extendKnown K2110 9 [(4157,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4157 : Known true K4157 := extend_ok (m:=4157) V2110 low4157 (by decide +kernel)
def g8251Y : Array (Bits × Bits) := #[(0x365f976db756,0x1a0f006316),(0xffffffffffffffffffffffffffffa1ef936da9,0xffffffffffffffffffffffffffc00400000429),(0x0,0x0),(0x27c1f8a681f6,0x37c9fa1e81c6),(0xfffffffffffffffffffffffffff801f0f9ead5,0x3d51f4f9ead0),(0x3ffe00fd12ca,0x3fe150fd10c0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g8251C : List ColumnInfo := [(24,0,8227,0,4),(32,0,8219,0,6)]
def g8251A : List (List Nat) := [[],[67]]
def g8251D3 (j : Nat) : Nat := 0x307b1ec5aa2218358d6255010
def g8251D4 (j : Nat) : Nat := 0x8fd91508865f6354221d954621882e960886208f590514825d631452097d8d52c425d63d4a108fd91518423d6494210b658e208432f62d5110cb18b544432f54d4910d3d4f524423f645491097d8d524426e6514910cbd50524434f5314910b658e204432e6255010cb589540423d64d48109758f520426d6594810cb552520432d5454810d394d520434d5354810cd55310043395484010da54a10042776544010cd551100427b6544010ce55110043695244010
def g8251H4 (j : Nat) : Nat := 0x5000038000
def g8251D5 (j : Nat) : Nat := 0x10480b808020704990f3c924f3c93c990f3c93cf26490f2492702589183cf3cfc2460960924f3c924000900902fca110df54221efa9a43ee21486fea090df14121eea9c417e51882faa3107b88620bfa8a417c51483da42907b88120bfa96217d52c42fea5085f54a10bea8c217e50843f441087e48210fb88421fb108437ea8885fd4910f7a92217d52443d8a4887e88110fc90221fb10443ec20886f55010bfa9021ee52042faa4087b54810bf288217e50043ee20087e84010fa88021f910042bea690d754e209faa2216f524427aa8085b54810
def g8251H5 (j : Nat) : Nat := 0x34400000000000f2de4800e3e00000600000003ad0000000000000000000000000000000003850b20000048ff020000050644800360000a400030c05888a44c4200000000000299000000cee0e000001d088d000002e780000000000597fa6000c1800001a1fcaf14001030497112a800000000e04e698f000aa400191800e140030b49bb20002ce000c10a2712800999d2a2800091600001094a307561
def g8251D6 (j : Nat) : Nat := 0xc08c2aaaa0000fe21fd21fe20fd20ff10fe10fd10fc10
def g8251H6 (j : Nat) : Nat := 0xdac003f08000000000000000000000000000c9d02800c0c0000018a00133a4980000103508000000000000000000000000000000000000e0e000508000018980000000000000000c120038a80000000000000001b4c000000000000000000000218000c096680000000000331b40c6200000000001e440000000000000000000cba0b800001a6d9500000000000054000000000000000000000000000000000001453e6000d5e000000000008a287a82fc0001d1000000620000000000014c81c3ae0000000000000000000aaa00000000000e3800000000000007a900000000000001c0000000000000001030001080000059a0012e0ac001a7c00000000000000000000000000034162c00000000000000000002580000071800000000000000d580000000000000000000000007ba0000000000000000000000003717250000004ea9275a0000000000000000000000000001cf000002d180000067800000000000000000000000000000189300800001e63ec7a08000258
def g8251D7 (j : Nat) : Nat := 0x85f
def g8251H7 (j : Nat) : Nat := 0x9bd00000000000020c0000fc00873400000030000003000000000003de540002b80000000000000000000000000000000001c800004
def g8251L : Nat → Packing
  | 3 => (2,4,1,0,0,0,0,g8251D3)
  | 4 => (38,3,1,0,0,0,0,g8251D4)
  | 5 => (50,2,1,0,0,6,0,g8251D5)
  | 6 => (8,1,1,0,0,4,0,g8251D6)
  | 7 => (1,0,1,0,0,0,0,g8251D7)
  | _ => emptyPacking
def g8251I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 11 0 6 1 1 g8251H4
  | 5 => lookupWord 10 111 5 11 6 1 g8251H5
  | 6 => lookupWord 13 279 3 11 6 1 g8251H6
  | 7 => lookupWord 2 55 3 8 3 1 g8251H7
  | _ => fun _ => none
def g8251 : Forest := ⟨8251,7,fun i => g8251Y[i]?.getD (0,0),g8251C,g8251A,g8251L,g8251I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P3_0 : block g8251 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B3 : block g8251 3 0 2=true := g8251P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P4_0 : block g8251 4 0 38=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B4 : block g8251 4 0 38=true := g8251P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P5_0 : block g8251 5 0 6=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P5_6 : block g8251 5 6 44=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B5 : block g8251 5 0 50=true := (@block_merge g8251 5 0 6 44 g8251P5_0 g8251P5_6)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P6_0 : block g8251 6 0 8=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B6 : block g8251 6 0 8=true := g8251P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251P7_0 : block g8251 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g8251B7 : block g8251 7 0 1=true := g8251P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251T : checkedTables g8251 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g8251 0 0 0 = true)
  · exact (rfl : block g8251 1 0 0 = true)
  · exact (rfl : block g8251 2 0 0 = true)
  · exact g8251B3
  · exact g8251B4
  · exact g8251B5
  · exact g8251B6
  · exact g8251B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g8251G : graphValid g8251 (boundsBefore K4157) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low8251 : Lower true (varsX 8251) (graphGoal 8251) 8 := lower_forest (g:=g8251) (i:=0) (hints:=35322079478274) (before_sound K4157 V4157) g8251G g8251T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K8251 := extendKnown K4157 8 [(8251,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V8251 : Known true K8251 := extend_ok (m:=8251) V4157 low8251 (by decide +kernel)
def g16439Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffe7ef3f1df3de67a5,0xffffffffffffffffffffffc000021940845125),(0x3a73c0face3f9b5a,0x1840020962a821a),(0xfffffffffffffffffffffffc7ff0e62525b0ed,0xfffffffffffffffffffffff67bb8d7284530c5),(0x0,0x0),(0x3f83ff0539d24cde,0x3ecbed861f520cca),(0xfffffffffffffffffffffffffc00062958ed33,0x3f7efee2e958ed30),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g16439C : List ColumnInfo := [(4,32,81939,0,4),(16,32,81927,0,4),(32,0,16407,0,4)]
def g16439A : List (List Nat) := [[],[16,66]]
def g16439D4 (j : Nat) : Nat := 0x25d63947409bd89511029c644ca30b6d81328c26f6254630c7152304c32e5488620d954621882e960886209dd8553482746154d20ab19132482e8604c9209758c51482ac6448520ab992204832f54d4910cb153524434f53d491097d8d524426e6514910cb150524434f5314910d314c524425d63d48109b596520432e5494810d394e520432e5454810cb551520434e5354810d354d520436952840109ed9510043695244010
def g16439D5 (j : Nat) : Nat := 0x48220088403210840210401003062158000900030090180000018348001800001208006c0030091200366c180006c1800650183060c19b280c003000c00d100c0000001bc544cafea0995f14132bf28e817d51d02fca2205f54440bea9461dd328c2fca3185f54630de2a2617f524c2fea2985f14530ef18261be54882fea7105f54e20bf28c417d51883dc43105fd4d20bea9a41ed32482fea2905f14520f690a41ee20482fea7085f54e10bfa94217d52842faa3085f94210fd10421f920843f621086fd5110de2a2217f52443dea4885f54910f629221fa20443f240887d84110df2a021bd54042fea4087b94810bea9021ed52042fca0087e84010fc880213c544ca78a8984f952209e2a2216f524427ca8085b54810
def g16439H5 (j : Nat) : Nat := 0x203000620000000016840000000000166800e1a000000003a491000000000a4c8f000001458004180000000000000026c0021f0016812a1050000000079c01800167391000000003a20000000000018a00000197117a6b808000000640010f6240000000040c00000289805b800049032800264000b08000007da00000280415493d5c0054c81c001689c69140008ed871200030f2
def g16439D6 (j : Nat) : Nat := 0x84182110122033e79db6cf3c0000fd32ff40fc40fe30fd30fe20fd20fe10fd10fc10
def g16439H6 (j : Nat) : Nat := 0xd6400000000000000000000000000000000000000000001d340000000000000592000000000000000000000030bc380000000000000690000f65aa0000000000000049800000318d3e000000000000015c80000000000000a520000039d000002438c9000000000000000000053a00000000000000000000000000000062b0000000000000194c0000000000000000e160000000000000000000000000000000000000000000000000000000000000000000000000000068400000000000000004bfc6600000001ebc00000000000002b600000000000000000000000000024ac3485800000000000000000170000032880000000000000000000000000000015f000000ca85a8000015b400000000000000000000000034b0010280000000000000000000000000000000000000000000000000000002b3800000000000000000000000000128c00000001688007d6000000000004700000000000000000000000000003b7c3400000000000000000000000003480000000112000000000000000000001d800000000007a70000000000000000000000e260022a800b2c00000000000000ce0000000940000000000000000000000000000014500000000000000000000000000000000008df1e000001410000000012900046600000000c060000000000000000000000000000000000000000000000000000000003fb000000000002bc00114384800000020000000000000000000000000000bc2000000000000000000000000000000000000000000000000000000000000000001c83c3000000000000000000000000000000000000000000005c07fa00000000000000000000000000000095000000000000ec000000b08003060000018f4000000009f00000000000000000001a07572420000000000000000000000000000000000000000000000000000000622002e578d00000000000000000000000000000000000058ce3800d9000000466000000001b10000000000000000000000000000003ad00000000000d1e0000000004c0000600000800040
def g16439D7 (j : Nat) : Nat := 0x205f
def g16439H7 (j : Nat) : Nat := 0x20a00000010c0033b486a00000011177000000000000000000000000000002040000000000000000500000000000000518000000000000000004a4011669803304400000c4000050000000000000e0
def g16439L : Nat → Packing
  | 4 => (35,3,2,0,0,0,0,g16439D4)
  | 5 => (63,2,2,0,0,7,0,g16439D5)
  | 6 => (10,1,2,0,0,6,0,g16439D6)
  | 7 => (1,0,2,0,0,0,0,g16439D7)
  | _ => emptyPacking
def g16439I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 9 105 4 11 6 1 g16439H5
  | 6 => lookupWord 18 547 3 11 6 1 g16439H6
  | 7 => lookupWord 3 75 3 9 4 1 g16439H7
  | _ => fun _ => none
def g16439 : Forest := ⟨16439,7,fun i => g16439Y[i]?.getD (0,0),g16439C,g16439A,g16439L,g16439I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P4_0 : block g16439 4 0 35=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B4 : block g16439 4 0 35=true := g16439P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P5_0 : block g16439 5 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P5_7 : block g16439 5 7 48=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P5_55 : block g16439 5 55 8=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B5 : block g16439 5 0 63=true := (@block_merge g16439 5 0 7 56 g16439P5_0 (@block_merge g16439 5 7 48 8 g16439P5_7 g16439P5_55))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P6_0 : block g16439 6 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B6 : block g16439 6 0 10=true := g16439P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439P7_0 : block g16439 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g16439B7 : block g16439 7 0 1=true := g16439P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439T : checkedTables g16439 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g16439 0 0 0 = true)
  · exact (rfl : block g16439 1 0 0 = true)
  · exact (rfl : block g16439 2 0 0 = true)
  · exact (rfl : block g16439 3 0 0 = true)
  · exact g16439B4
  · exact g16439B5
  · exact g16439B6
  · exact g16439B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g16439G : graphValid g16439 (boundsBefore K8251) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low16439 : Lower true (varsX 16439) (graphGoal 16439) 8 := lower_forest (g:=g16439) (i:=0) (hints:=175990580445698) (before_sound K8251 V8251) g16439G g16439T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K16439 := extendKnown K8251 8 [(16439,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V16439 : Known true K16439 := extend_ok (m:=16439) V8251 low16439 (by decide +kernel)
def g32815Y : Array (Bits × Bits) := #[(0xffffffffffffffffffffffffffed91f8777bd1,0xffffffffffffffffffffffffffc000380349c1),(0x366e0f8b9f2e,0x19b9a2a),(0xfffffffffffffffffffffffffff87f8fc9a0d7,0xffffffffffffffffffffffffffff7bce002055),(0xffffffffffffffffffffffffffff8ff076543b,0x3fdf447c141a),(0x0,0x0),(0x3ff00040efe8,0x3ffde760e7a0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g32815C : List ColumnInfo := [(4,2,36905,0,4),(8,1,34854,0,4),(8,32,98311,0,4),(4,32,98315,0,4)]
def g32815A : List (List Nat) := [[],[16,50]]
def g32815D4 (j : Nat) : Nat := 0x26d6215010
def g32815D5 (j : Nat) : Nat := 0x402e0e0bf28881bc41102fca8085f15010
def g32815H5 (j : Nat) : Nat := 0x4d80000000000
def g32815D6 (j : Nat) : Nat := 0x21a11901a203079e0fd32fc40fe20fc10
def g32815H6 (j : Nat) : Nat := 0x3580010000000000000000000018a480
def g32815D7 (j : Nat) : Nat := 0x7209f
def g32815H7 (j : Nat) : Nat := 0x3e8066000000003d000058000c200000002000000000000000000
def g32815L : Nat → Packing
  | 4 => (1,3,2,0,0,0,0,g32815D4)
  | 5 => (4,2,2,0,0,4,0,g32815D5)
  | 6 => (4,1,2,0,0,5,0,g32815D6)
  | 7 => (1,0,2,0,0,0,0,g32815D7)
  | _ => emptyPacking
def g32815I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 9 0 6 1 1 g32815H5
  | 6 => lookupWord 1 19 0 7 2 1 g32815H6
  | 7 => lookupWord 1 31 0 7 2 1 g32815H7
  | _ => fun _ => none
def g32815 : Forest := ⟨32815,7,fun i => g32815Y[i]?.getD (0,0),g32815C,g32815A,g32815L,g32815I⟩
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
theorem g32815P5_0 : block g32815 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B5 : block g32815 5 0 4=true := g32815P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P6_0 : block g32815 6 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B6 : block g32815 6 0 4=true := g32815P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815P7_0 : block g32815 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g32815B7 : block g32815 7 0 1=true := g32815P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815T : checkedTables g32815 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g32815 0 0 0 = true)
  · exact (rfl : block g32815 1 0 0 = true)
  · exact (rfl : block g32815 2 0 0 = true)
  · exact (rfl : block g32815 3 0 0 = true)
  · exact g32815B4
  · exact g32815B5
  · exact g32815B6
  · exact g32815B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g32815G : graphValid g32815 (boundsBefore K16439) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low32815 : Lower true (varsX 32815) (graphGoal 32815) 8 := lower_forest (g:=g32815) (i:=0) (hints:=105553251010568) (before_sound K16439 V16439) g32815G g32815T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K32815 := extendKnown K16439 8 [(32815,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V32815 : Known true K32815 := extend_ok (m:=32815) V16439 low32815 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[(0xffffffffffd333f3f016c9effcffdef7161f1f,0xfffffffffc0000f1600081c9d4ba56d3140b1b),(0x22dcc0d1ffb36b3f3fa6f0efffbe0,0xc011273b22270964a0cdf73c0),(0xffffffffffcefffe1fefb7950fe3e54da5647f,0x37ae33a2d8c44950f61a54421643e),(0xfffffffffff0f00fe1fc58eff25cbbb8c8ba9f,0xffffffffffbff65ea9fc7865ab4cb9a8c09897),(0x3ff000ffe0e6ece03673afb5ac1fc,0x3ffbbaedf3e6e9a03772a7b1a80ec),(0xfffffffffffffff0000f8f160c89b053fb9783,0xffffffffffffffcfdfc38f76c889f013ea9701),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(1,2,4156,0,6),(16,40,81927,0,4),(4,32,65563,0,7),(8,48,98311,0,4),(8,17,34854,0,4),(32,4,8219,0,6),(48,2,4109,0,4),(4,33,67610,0,4),(4,18,36905,0,4),(0,8,16439,0,8),(24,4,8227,0,4),(8,2,4149,0,6),(4,40,81939,0,4),(0,16,32815,0,8),(0,1,2110,0,8),(16,0,47,0,8),(0,2,4157,0,9),(4,34,69657,0,4),(0,4,8251,0,8),(8,0,55,0,8),(4,48,98315,0,4),(16,1,2094,0,4),(32,8,16407,0,4),(32,1,2078,0,4)]
def g63A : List (List Nat) := [[]]
def g63D5 (j : Nat) : Nat := 0x101000000030000000c1ee97985c07018532c1e297985c07018532c2ee93985c07018532c2e293985c0701853287cea580200714c84183eea580201761483183eea5802017610c21c1b297985c872185308adea5842106108530c0fa55942057614830837ea58320d769501082fea5842137654c1083bea5822097610c1082fea5842137654810837ea58320f7654810837ea58320d7614810837ea58320d761081082fea584213764c810
def g63D6 (j : Nat) : Nat := (if j<1 then 0xc3a1309822260fcae743a1d108cd4231566a111250e84c26231187426130984c26130984c26130984c26130984c26130984c26130e84c26130988442130f84c26130987436130be572613c984c1f8dc342a110681a0069da5681dc06154f4ed2b40ee030aa5ab694a07701854295fcc2e83a0c2996ad5d2811d0614cb5ad2740ee030a65ae692a077018532b7948ee1380c2994bee61701c0614cb5e502b80e030a659f380a00714c841cf8c010038a6420e3d65c814ca601071f701402ec290634f6912017614831c7cc0100bb0a418e3ee02805d8430869ed22402ec218438f9802017610c21c5eca10e994c3a06ad650814ca61d029ed23c30e2994815b691210714ca40d5acb102990832053da44861c53250297d2d420e2992818be9421d3218540c7b4890e990c2a06ada50814c86150297b2dc20e2990818dd9661c520c630b1f4a6eb3a8c29851f663759d4614c24ff30ba8ea30a6147f985d47518530b1f4aee93a0c2984afe61741d0614c30fd0f3aca830a6187e879d45418530e1f3aae82a0c29843fa63745c8614c30f90bba2e430a6187c855d1721853087ecc4e8390c2984bbe61721c8614c35cae5408e430a6127e989d55218530c3e43ceaa90c29869d9d481548614c30f92ac38a430a6187d871d45218530c3ec38a8290c29849fa5687d08614c356ae940e8430a618bc879d14218530d1e42ce8a10c2986ad9d081508614c2ced2bc20c210a61ab784a106108530d5ac2108308429861fa54815d8520c317d2840aec290618bd942057614830a7b48f0d388a418575a47839c4520c31ed23438a5308612bf985d0741852096fcc2e6398c2906b55ce811cc614831bb0fb988630a418f691a1c4398420c6fc1d06bb4a80863760c835da540430fb0f32ca93182187d879945498c10c3f43ccb2a2c60862fe1284dd95304317b08426eca982187c879956454c10c77c1504bb0860851fe55825d8430428fb2a412ec218218ed822097610c10c5fc2509bb2a40853da4684dd95204317b08426eca90218df83a0f7654810a7a48b07bb2a40863760c83dd9520430f90f32ac8a902187e879966354810c3e43ccab1aa408727ddb4390d520421f92ec3086a90210ff98dd8435481087ecc6ec21aa40871d995641c5520438eccb318e2a9021d974390c7154810a7acb08638aa408637e0e835d8520431bb0641aec2902147f9660c7550810c6fc1d06bb0840863760c835d84204317f09426ec990214f491613764c810c5ec2109bb2640853ba5e649893204336f09420e2990214f796610714c810e73324c438a640857ce59801c532043ba4c6c00e299021de262600714c81085fcc2e83a0c29943ee61701c0614ca0ff30ba8ea30a610bf985d07418530877cc2e4390c29859925582184214c217f30ba0e830a410df985cc7318520 else 0x1401080500c20140c080c02820541488102803c88300403c88301c11080a040406250403052505ce00420041cc81000800420801ec004080c04070785010202804093098742615cae2226130984c263f0984c26130984c2b95caecd261d098743a130984c3a130984c3a130e8573a3bdc4d53a130444)
def g63H6 (j : Nat) : Nat := 0xc3000000000010600000000000000000610000002100000000005a2000000000000418000000048e000000000128001a4801a699e00000000000000000000000000000000000000000000000000000000000000001c0000001174098a0000000000000000000000000a2094000000000000000000000000000000000000000000000670000000000000002
def g63D7 (j : Nat) : Nat := (if j<3 then (if j<1 then 0xf8654c41902afe193210640bb4814c8419023fa0676d4d40c7c651c5535023fa04764c9408fe861c532502bda077518540af6811cc615023fa1e5318540e5f5394c615023f21d5318540af48154c615023f21d5218540af48154861502bda0732185408fc874c861502bd2053218540af48154a61102ed20552904408fe8795261cc38fd525498730e6f5294a61cc23f21d5298730af48154a61cc23fa1c5298730abe8414a61cc2af6105298730eaf4290a61cc23f21d4298730a7f8550a61cc29f2154298730af48150a61cc23fa1c4298730a7d8614851cc23f61a7588730aed8614a21cc23f20576d52308fe81dd9428c39bd4a5298630af48154a618c2afa105298630af68114a618c27761e540c630f4f52948318c277e1d520c630bd481548318c27761c520c630b9e84148318c27761c420c630abe84dd4614c2af6137518530af681dd4614c31fdd67518530c7d751d4614c29fa177418530a7d85dd0614c32fdd27418530cbd741d0614c23fa1e54185308fd87950614c38fd525418530af481550614c33bdca7218530a7f855c8614c29f2157218530a7e851c8614c29f6147218530abe841c8614c2af6107218530ced721c8614c2bda047218530e6f52948614c23fe1d52185308fc87548614c2bd20552185308fe87148614c23f61c5218530abe84148614c2af6105218530af681d08614c3abd0a42185308ff87508614c23f21d4218530a7f85508614c29f2154218530af481508614c23fa1c42185308fd87108614c29fa1852145308fe869d6214c2bba185288530ee582184214c23f20576148308fe87952610c38fd525498430af681952610c39bd4a52984308fc8754a610c23fa1c5298430abe8414a610c2af6105298430af68114a610c2bda074298430eaf4290a610c23f21d4298430a7f8550a610c29f21542984308fe8710a610c2bda044298430f1f54952310c3d3d4a528c430add8614a310c2e7a10528c430b9d8414a310c2b761a428c430f8f4290a310c2b7e19428c430b5f8550a310c2d7215428c4308fd869d6210c23fa1c4398720add8610e31c823fa077650e20e9f4390e61882bda0443986208fd8799431883e3d0e4308620cbf749d061482b7e0d7418520adc835d0614832f5d07418520cdf739cc61482afe117318520abc845cc61482afa107318520abd841cc61483375cc7318520af6811cc61483a7d0e4318520af68190c614823fa1c43185208fd8710c61483ad6106110520ade8610e31483b560c610c5208fc815d8430823fa1c4398420af68110e61083375db430c420aed8610e210838f9956415010d76651c5520431f5d85414810d3c75991420436d9907150810ece63989320437598c714c810de6621c5320437ca00714c810df1801c532043c3d0e43d4a52a9d86d0e4314b275db4390c52 else (if j<2 then 0x31c5520433fe0d7614810cfe835d8520433f60d7614810cfc835d8520435f5d854148109fd8798c520433f5da6314810dbe7498c520427fe1d6314810cfd7658c520436f9d16314810dbd7458c520427f61a75d0810cfd7698f420433f5d963d0810ebd6458f420427fe1d6390810cfd7658e42043eb58f4290810cff83dd9420433f60f76508109fd861d5420435f6187550810d7d831d5420427f21d6350810cff7658d420435fdd56350810d7c7558d420437de0c7150810df5631c5420433fe0d7610810cfe835d8420433f60d7610810cfc835d8420427f61e6310810cfd7698c420427fe1d6310810cfd7658c420427f61a75cc8109fd87993320433f5da64cc8109fd8799232043f3993328c810cff84dd9320433fa13764c810cfd84dd9320433f213764c8109fd861d5320427fa1e644c810cff76991320427f21d644c810cff7659132043bb992624c810df7841c5320437da10714c810df5841c5320437d210714c810df6641c5320437d590714c810cfe845d8320433f211760c8109fd87990320433f5da640c810af681dc2619529fa177418553af681dc06154e9fa147018553b6e8010f5294ba7d0e4398252e9f4390c6154a3fa1c4318552af68110c6154abda077018552e9f4390c6054a3f61a70d0c52af681dce6114abda077098452e9f4390e6014a9fa067319542a7c815cc6550a9f2017319542a7e819c06550a9f2057019542af6811cc6150abda077018542af681dc26110b2fdd27418532cbd741d0614cabda047418532af681dc0614cb3edc27018532abf845c0614caaf2117018532abe841c0614caaf6107018532af6811c0614cb3e5c07018532e9f4390e601463f61c4398051af48154a609076d610714c8418fd8794e6010797d4e53980418ff8754e601063fe1d52980418ff874ca60106bd20532980418fd87952608c78fd525498231e6f5294a608c63fe1d52982318fd8714a608c6afa105298231abd8414a608c7abd0a42982318ff8750a608c69fe154298231a7c8550a608c63f61c4298231e6f5294a600c6bd2055298031abe8414a600c63f61c4398221e9f4390e60086af6107398750af6811ce61d43a7d0e43986508fe8710e61942bda044398650f1f4390c519429f6184314650a7e85dd0615429fa147318550e9f4390c61542bd20543185508fe8710c615429fa1443185508fc815da431423fa077650c50af48150e611425f61e4314450c7e659c653d023f618714cb40a7d851ce61d023fa1e53987408fc8754e61d023f21d5298740af48154a61d03b3cca32987408fc874ca61d02bd20532987408fe870ca61d023f20576d4e408fe81dd9329023f618714ca408fe8794e6190397d4e53986408fc8754e619023f21d52986408fc874ca61902bd2053298640abd86d4c41903c7d4e5310640ab else 0x8614c3af5d34218530afe87908614c2bf61e4218530aff87508614c2bf21d4218530afc85508614c3af9d14218530afe87108614c2bf61c42185309fd8714a414c2bfa185290530ef784184214c3bda106108530ef584184214c3bd2106108530cff869c6540c377e0e7195030cff861c5520c377e0c7154830cfe815d8520c33f2057614830cff869c4520c377e0e7114830cff861c5420c377e0c7150830cff869c4420c377e0e7110830afe85d0a610c2bf61a7414430cff845d8210c33f6117608430ebf749d061483af5d07418520edf739cc61483b75cc7318520afe8790c61482bf61e4318520afe8710c61482bf61c4318520edf7310c614833fa057610c20cfc815d843082fda044394b109fe8790d52c43e7d0e4354b109fc8750d52c427fa1c4354b10bf68110d52c437de0e7114b10df4839c452c433fe0d7695010cfe835da540433f60d7695010cfc835da54043b760e6598c109fd8795263042bf61a5498c10e7e65952630427f61c5498c10e7e65152630427fa1f5458c109fe8795163042bf61a5458c10e7e6595163043cfd525458c10aff86551630427fa1c5458c10afd8615163043af5905458c109ff87593530433f2117694c109fd87992530433f5da6494c10cff84dd9530433fa137654c10cfd84dd9530433f2137654c10d7e87995530427fa1e6454c10cff76991530427f21d6454c10cff76591530439f9956454c109fd869d7430427f61a7590c109fd87996430433f5da6590c109ff87596430435f9d56590c10f9d65d0e430427f6187550c109fe87995430433fdda6550c109fc87595430433fdd96550c10d7c75595430433fe157610c10cfd855d8430433fe097610c10cfe825d8430433f6097610c10cfc825d8430427f61a7510c109ff87594430433f5d96510c10d7e7559443042bf61b43988109fd8710e62042bf6184398810afd86d0d62043af59343588109fe8790d62042bf61a4358810f9f4390d620427f21d43588109fe8710d62042bf6184358810e7e6598f520433f5da6494810cfd7698e520433f5d96394810afd8610e52043db98f5294810f6d63d4a520433fe137654810cfe84dd9520433f6137654810cfc84dd9520433fe0f7654810cfe83dd9520433f60f7654810cfc83dd9520427fa1e6454810cff76991520427f21d6454810cff76591520439f99564548109fe8798d520433fdda6354810e7e6598d520427f21d6354810cff7658d520439f9956354810cff76d0d520427fa1e4354810cff7690d52043e7d0e43548109fc8750d520433fdd943548109fe8710d52042bf6184354810cff7610d520437de107154810df4841c5520437d9907154810df5641c5520437de0c7154810df4831c5520437d98c7154810df5631c5520437dd0c7154810df6431c5520437d50c7154810df44)) else (if j<5 then (if j<4 then 0xc542e20ae02a009fc25508d020a07c81d1069c186059413204680f003180a5023404800c001800033fdcf7098654cff731c2619533f1cc7098654cff741c06154f3f1d07018553afe8710c6154b3fdcf7018552cff741c06154b3f1d07018552cff731c06154b3f1cc7018552cff73dc26114b3fdcc7098452cfc731c26114b3fdcc7018542cff73dc26110b3fdcc7098442cfc731c26110bafdd27418532ebd741d0614cb3fdd27018532cfe749c0614cb3f5d27018532cfc749c0614cbbedc27018532cff741c0614cb3f9d07018532cfd741c0614cb3f1d07018532ef9701c0614ca7f21d4358051df7801c5529077d2007154a41df7801c5321077da00714c841df5801c5321077d200714c841e7c5414a608c6bf2154298231df7801c5520c77d2007154831cff805d8520c73fa017614831cfd805d8520c73f2017614831afe85d0a600c73fe017610c21cfe805d8430873f6017610c21cfc805d8430879f5da4314650e7d7650c51942bf21d4318550afe8710c615433fe187154f40cff861c552d033fe18714cb40cfd861c532d036f610714cb40afe87cca61d02bf21d3298740afe870ca61d033fe187154e40cff861c5529036f2107154a40cfe81dd9329033fe18714ca40cfd861c5329036f210714ca40aff865cc519033f2187154d40cfc861c5525033fa04764c940cfc811d9325033fa18714c940cfc861c5325036fa10714c940afe8794c61502bf21d5318540afe8714c61502bf2197314540cff861c5531033fe187154840dbf841c5521033fe18714c840cfd861c5321036fe10714c840cff869c654cc33fe187154b30cff869c452cc33fe187150b30cff869c442cc2bfa174298730afd869d051cc33fe1a7195230ddc839c6548c33fe187154a30ddc831c5528c2dfa045414a30cff869c4528c37720e7114a30cff869c4428c37720e7110a30e7c5414a618c27f61c5290630cfc869c6544c33f2187154930b7e81150524c33f21a7114930cfc861c5424c33f21a7110930afe859d4614c39fdd67518530afe851d4614c39f9d47518530e7d751d4614c2bfa177418530cfe75dd0614c33f1d77418530ebf749d0614c2bf2157418530cfe755d0614c33f1d57418530ebd741d0614c2bfa1e5418530afd87950614c39f9d65418530aff87550614c2bf21d5418530afe87150614c2bf61c5418530e7e75150614c3af5d05418530afe85dc8614c33fdd37218530cfd74dc8614c33f9d27218530cfc749c8614c3bbdca7218530afc855c8614c33fdd17218530cfd745c8614c33f9d07218530cfc741c8614c3bb5c87218530e7e75d48614c2bfa1e5218530afd87948614c39f1d65218530aff87548614c2bf21d5218530e7e75548614c2bfa1c5218530afd87148614c39f1d45218530e7c54148614c2bfa1f4218530afd87d else 0xde4b732d99b59ad3cb492d24b3a2cb5b276c7c90f243caeaa42d90b642d90b5c140002c1390f243ca1aec4390f2c5bb10c01890f001865b8f033c0d96e65ba43c90f243c90f242d90b6bc290b6c22740643c90f2c1390f2c13afc9aeb90b6bc290b6bc27ff9b36af6a42daf09c14a442baaa6500306cd85b890b6b7aae4ab7a90b6994ad66994ace2abda652b17abd891290b643c90b642d90b6ad590b5d01aaf6352aa4ea7ba946a4b8d4a352a8aaa00a77e9ac8d4a35290b6994a65242d90b642d6cda97ca5f2952000242d0001b3690f1c147052931705242d90b6910a3be8c570528a4a20e43ca1ae43ca1ae84aa03a43c9fda43c00627e79f3e7a590f276c9e1276c16e09129d51c1416e1c149cf273c65b811a8c05aeb9c6dffe9bea6d99ae268e99b5aeb990e61097e25e06e1e0797ffa5bf244a5a795f6565244a544948dd019409c6e2449c14244a4d892ba4ae6bae49f82800006e7e475912e43c90b64158fae3d3723cf548c423a38eee3a38e2cf548da8f548d4a3528c7e31f8c423013d51c8f8b222e08b2229e8a1996e899624d046a235880a1ea8749b8786a218785be1576bae1368431aeb6bae0e28305aeb82800006e7c0308221b9f6e1e0796dbdd0181e5aeb8161aeb80de0167ff9fdd7ef1f9b7da1f357a59eb77c2ded87adde9679f9e7e7975e336badaeb7801dc4768dd8b6e1dd73756dd31746491265b9b877405ce97051cc82448912729dc8f71b9c3b24489122448912708dc146badaeb6fa9bb76e7db876dbdb456cd8912244811a3c0daeb6badb036badad36aa400069b40306955a3468719fb67219a765f4f033c0d96e3c0d95664d591463cc03000618c9627d87561518333d518125fe97e25ee17855d9174c5cace5539557135ba56bf5a7966b594d62057fd5de56ad58a55a553f54794fd53294a052214673c0cf033c0d44650954044f8d3b91825398182536e182533b4c687ad4be47414b612c04a5927e497523c48911fa47651b846e11a0468052e46210b9459d13444711044368d1d22150b92214885244909841dc9e141350233e590021eb4fe13f00f963db0f543cf0f1b3c0c11a3b64d6e3abce8539b4e553558d563558d5638d0e1307c8de93720da73618d563474d5635b8d56267c4fe3474d351af4d1d1af433613f8cf33348cb1321cc663114c24300cbeb2f28ba92e68b792d84b612d84b402214b282c1c8852b508852a84a77221488522148852958885288c9f9221488527849c022148852214885221499f25b0885255092a24488e823a088522d489d221488520e885b20e88221fbc7ce1eb47ce1eb478c1d887411a947201bfc6de1af46a51a10663192c62a18245e8174056716e059715fc56715184bc14b851613f84d412f049b11e84500d3842610143ed0d383ba0e643990dbc3360d383360) else (if j<6 then 0x301c1018a68010068010128010940204510803a0040400852504040a0081036580408180c4a102006060c0a04600040629000810101590200203100203200182228054410a406100d441020020457880c0480a20080c4a28040610044a1500060a548940590200203548c000604ce2000430a80420580652185410ce204a45200280219026401948808040c070808030886110081c3c4818221e000808018800c101c06208009820188110181c301e0018181c100c0c0e11081808080a040380c4300180f05018b053000c33005c20301028181c1013ba40080088a0020200220800a010f2401370171229b8401624078537020537648021e1440010f1203c288010281402200f0a6e10060cc29b40c202818060c22030a064005010020814c403088044310182312002a1805160c0c198b0086010662c30300c181a2c02080608040662c302a2c02041006050601316280d16010c0611050605018203040302c2f080c04100c040819800187820185c34000c2020300c0310080c0306030204430203022281029681c2c19b4000506018508e002038042000100e01100c0700860ac7004302e3802181418060188150300410218808160cc4030a86030405430280c1015100a0000820401818202018201a0002180410101418030b880501d381020000a010408080384080204030382030400c0e1814078e040816c702033120002184414030c0e0308060708060a02060702040a088940e209414070c2225038605060102c201402040c038006060340030306007001a0018101c02030c1803c0078004220c01860ac004060081c30b01c2d80180e1ec00c14028105d80181401020bb0b90040821c818070c0b8e05033602818100c0388040385b03903030080c0e180407b00501c5060102400140e01100204080a0c0081040600c0c72020a72020401038401018580e209422070d64070896012000e44280d000a0cc5800186624000c331020028b10c58005066201a00302a0014180f000a0c140302066202040ac000c30300414180014100700030c1801c5860c00a2c300e2c20501020880408182c08162c08100f16040f040408182b0814070b0a03c00284400282005080c1e0018080c158504010401e141404130a0a02066902046900e171c0a17858502062b051a40820330a040c0a04080a0c02062b0280c1404140945050204008ac2548280818025e2ba1080503820300030102b1008080808050407a9204b54a208880110c0e08030601050200d4014140808012245aa4405494524011440c2006ce200440994a42a070233870300c20400c2040042c8971d1c2d30b4c7ee43cc8970b4c7ef1d1c2d31a7c5f7153c4cb108c37b0b4aaf5aebc273072c0ff01eb492febbf06f85bd26d24bcc6136bc42ee6bb3ae9bb9a2e47b89ae058432 else 0x800e01018800038180620000e16018820038ac0220000e2b0088000383156200002040c40070500440001c14011000070080c40ac802370001001100203449b800281185200cdc0082804062810110500881545c140389018c6e0030a0a08008c113684030304438481010011081090a1225020200228284b09040045020500a18300a030c020308860c6001c303b002000941807018a000381807221492003101040001c2000180e0a040306000180e0a060a060084050880c30a80410185410101022010c0e08200e010c220c082201090a010806160b12010806050086050180430181802181806010c08030086030084010181418202ae411c818040088001418010c180a01804403010021818e40c02004502804239030202030060610180601860604004300818061ac8080c00880b06010359030081844061488184b0c800a1280c972218061108140828221124140500880c018283018282008282020282c00100618000e030d000403060c2001c32001c220c102201658606568040622b4220101818501814200988202ca406180cc414b4020437892d0304060081030b004061c9652030d16290080c420044020310440c2c06065488008581a52200c1008203568405088055a20055a10142210295a109406101006060c0a0c080aa90601808281410302050212c3128302028440669125203080a0104078504040c258406948142204140aa20ade08080a010228840301406180580100d80104402030c4a110080c40080c4a111002cb08860601a8830304420882850080c3c0018061a1414030c14030800850186040300c3128440619000e03088045200200e11018a40038440621004a070880452001006190006040c0803080803050640020964420940e010184450302002031284460)))
def g63H7 (j : Nat) : Nat := 0x25a000441000000d10421178000000d6fa07000000000000000000e27633263000e45b2526512446bb6d26ad1e01a000000000f1633c000000156358562912713000136050000000000000000000601251e0a00062365d526000000a76000f2896442b00000000076030200000020ec5700000031da54175073c7033b00074417a000000c39d3a82e000d3f45300061f00000064fa0f00010c000000f2a000000000000d49b18000000e32e72e38c4d000000614834000846000000000000f7400036700000000026900015200066e00000010300000034a00d00020636800000000055e000000000000379000000000009000000000029000c05000471f3d000d19b43a4200000000011c00000000000000032f45f00075c000000000000000000000e0b000000820f30000000000000000d47000604000e0800000016c000066000f2284cb5bf3e000777d4e331a2c00021101531b561035000000548000000000b40000317000a55837d4b00000000000000085900000032d00024c4018427d80800b0a2400c230054
def g63D8 (j : Nat) : Nat := (if j<6 then (if j<3 then (if j<1 then 0x27ebb664204fd768c840f9e65190813fdd9321027ebb064204fd76944409faec28881bd986311027ebb062204fd76884409faec108813f9c665cc27ebb6a9984fd7695330cfccb2a661cfd5254cc2fd384a9984ff76553309faec2a661dbd4a52cc27fbb2a5985f87054b309faec296616f9d052cc2deba0a5984fd76d0b309faed21661ebd0a42cc27fbb2859857f7550b30af8eaa16617e1c142cc27ebb085984fd7694730cfccb28e613f5d851cc27ebb483984fd76107309faed10e613f5d821cc27f38ccb184fd76d52309faed2a461cfd52548c27fbb2a9184fd7615230edea5294613fdd9528c27ebb0a5185be7414a30b7ae8294613f5db428c27ebb485187af4290a309feeca14615fdd5428c2be3aa85184fd7610a309faed28c613f5d8518c27ebb483184fd76106309faed10c613f5d8218c27f388ca984fe76d51309fced2a261cfd52544c27e3b2a89867c65551309fcec2a261dbd4a524c27e3b2a4984fe7614930b7ce8292616f5d0524c27f3b684984fe7690930f5e85212613f1d9424c2bfbaa849857c75509309fcec212613f9da514c33e32ca2984fe76145309fced20a613f9d8414c27f3b442984fe7608530de8c210a617e9c0214c27f38cca184fd76d50309faed2a061cfd52540c27fbb2a81867e65550309faec2a061dbd4a520c27fbb2a4184fd7614830b7ce8290616f5d0520c27ebb684184fd7690830f5e85210613fdd9420c2bfbaa841857c75508309faec210613f5da510c27ebb0a2184fd7690430decc3208613f5d8410c27ebb442184fd76084309faeda1e413f5da43c83cfa1c87904ff7650f20bf0e0a1e413f5d843c827ebb483904fd76107209faec18e413f9c6658827ebb687104fd7690e20f3e8721c413fdd9438827ebb087104fd76906209faec20c413f5d8318827f388ca904fe76d0d209fced21a41e7d0e434827e3b286904fe7610d209fced20a413f9d8414837a30882905fa70105209fcec18a41bd18431482fd38062904fd76d0c209faed21841e7d0e430827fbb286104fd7610c209faed208413f5d8410827ebb0621073f5495310ebea729e21e7d0e43c42fb388878876f5294b10b7ce8296216f5d052c42ef398a5885dd7314b10bece229621ebd0a42c42bfbaa858857c7550b10f9e65196213f5db540427ebb4a80867e6595010e7ea92a0213fdd9540427ebb0a8084fd76d4c109faed29821d7d4e530427fbb2a60867e6554c109faec298213f5db430427ebb4860879f4390c109feeca18213f5d843043b7a94a4084ff7654810be8e2a90213f5d852042df3a0a4085bd7414810bbce629021775cc520427ebb684084fd7690810f5e85210213fdd942042bfbaa840857c7550810be8e2a10213f5d8420427ebb664084fd768c810f9e65190213fdd932042fa38a64084fd760c810 else (if j<2 then 0x2cfae632a859f9c46550b3f380caa167d70195429fce332e653f9c4654ca7ebb68728cfd7690e51f3e8721ca33fdd9439467ebb08728d7e7510e519faeda18a33f5da43147cfa1c8628cff7650c519faec218a33f5db539067ebb4a720f5f5394e419feeca9c839f995539067ebb0a720f6f5294a419feeca94837d1c5529067ebb0a520dde7314a41bbae6294833f5db329067ebb46520fcf328ca419feec994833f5d8329067ebb6a620cfd7694c41ebea7298833fdd9531067ebb0a620f6f52948419feeca90833f5d852106ef398a420ddd73148419faed990833f5da32107e79946420cff764c841be8e2990833f5d8321079faa4a918f6f5294a31b7ce8294636f5d0528c7d7a148518d7f7550a31af8eaa14633f5db540c67ebb4a818e7e6595031e7ea92a0633fdd9540c67ebb0a818f6f52948319feeca90637d1c5520c67ebb0a418dbe7414831b7ae8290633f5db420c67ebb48418faf42908319feeca10635fdd5420c6be3aa8418df471508319faec210633f5db438867ebb48710f9f4390e219feeca1c433f5d8438867ebb68610cfd7690c21f3e87218433fdd943086fa38a8610cfd7610c219faeda1ea17e9c343d427ebb487a879f4390f509feeca1ea13f5d843d427ebb483a84fd76107509faec18ea13f5db43942bf3ae87284fd7690e50afceb21ca1e7d0e439427fbb287284fd7610e50cfaec28ca13f5da419427ebb083284fd760c6509fceda1aa13f9da43543cfa1c86a84fc7650d509fcec21aa15f9d4435427f3b482a857e75905509fcec20aa13f9d831542bf3a862a84fd76d0c509faed218a1e7d0e431427fbb286284fd7610c509faed208a13f5d8411427ebb062284fe71997409faeda9e813f5da53d033f32ca7a075f5394f409feeca9e813f5d853d03b7a94a5a04ff7654b409faec29681779cc52d02eeb98a5a04fd76ccb409faed19681f3cca32d027fbb265a05f8704cb409faec196813f5da51d033f32ca3a04fd76147409faec18e813f5da21d027ebb043a04fe71996409faeda9c813f5da53903afa9ca7204ff7654e409faec29c81dbd4a529027fbb2a5204fd7614a40bbce629481775cc529027ebb665204fd768ca40f9e65194813fdd9329027ebb065204fd76946409faec28c813f5d8319027ebb443204fd76086409fce232a813f9db535027f3b4a6a075f5394d409f8eca9a819f19553502fc382a6a04fe7614d40edea5292813f1d9525027f3b0a4a05de7314940bbae6292813f9db325027f3b464a07cf328c9409f8ec992813f9d8325027f3b4a2a067c65945409fcec28a813f9d8315027f3b442a04fe7608540de8c210a817e9c0215027f38cca204fd76d4c409faed29881d7d4e531027fbb2a62067e6554c409faec29881dbd4a521027fbb2a4204fd7614840bbce629081775cc5210 else 0xc37f390c2986fd7218530df8e430a61bfd48614c37f290c2986fd5218530df8a430a61bfd08614c37f210c2986fd4218530df88430a61df948514c3be290a2985fe7590530bfceb10a61fb14a214c2ff38ea8185fe7195030bf8e2aa0617f9c6520c2fe38aa4185fe7114830bfceba10617f9c7420c2fe38a84185fe7110830dfea930861bf952610c37eaa4c2186fc5498430dfea530861bf94a610c37ea94c2186fc5298430dfe8530861bf90a610c37ea14c2186fc4298430efca428861df148510c2ff3a882187df548c430fbca918861f7552310c3ee2a462187df528c430fbca518861f754a310c3ee29462187df428c430fbc8518861f750a310c3ee21462185fe7588430fd8a5108617f9c443c837fb9cc3906fc7398720dfe8730e41bf10e61c83ee21c63905fe71d0e20dfccb21c417f9c6438837f32a87105fe7110e20dfe8730c41bf90e618837ea1cc3106fc4398620f788720c41bf99631883ee21c63106fe650c620fde8610c41fb90c21883f6a1843107ec4308620df8cb21a417f9c6434837e32a86905fe7110d20dfee830a41bf9d0614837eba0c2906fc7418520dfee630a41bf9cc614837eb98c2906fc7318520dfe8630a41bf90c614837ea18c2906fc4318520df8cb18a41f710e314837e32862905fe71d0c20bfce221841bfd0e610837e21cc2107bc4390420fb88718841f7d0c31083f7a1c42107ec4388420bfceb21e21bf99643c42fe3aa87886fe6550f10bfcea21e21df15252c43be2a0a5885fe75d0b10bf8eaa16217f9d732c42fe3aa65885fe7599010bf8eab2021bf99564042febb6a8087be64d5010bfaed2a021df99654042ffbb2a8085fd7615010efcca2a021df59454043deb20a8085fe7598c10dfccb318217f1d5630437f32ac6086fd6458c10bfaeda9821df99753043beb2ea6085fd7694c10bfeeca9821df99553042febb0a6085fd76d0c10bfceba1821ef59343042febb486085fe7590c10dfccb21821bf19643042ffbb286085fc7550c10dfccaa1821bf19543043df32286085fd7610c10bfcea21821bf992620437f31cc4085fc7558810dfac8b1021bf58d62043bf32ea4085fd7694810ef8a9290217fdd952043bf32aa4085fd7614810ef8a8290217f5db42042ff3ae84087bd64d0810bfaed210217fdd942042fe3aa84087be6450810bfaec210217f5db32042ff3ae64087dd63cc810bfaed19021fb58a32042ffbb264085fc754c810fbcc699021fb98932042febb064084fe71997439fce332c873f9c46550e7f38cca21f9f4390f52afce22a4a5e7d0e4394bb7a1ea52976e43d4a52eda87a94a5db10f5294a7f3b686a94fe7690d52f3e8721aa53f1d94354a7f3b086a957e71150529faeda18a53f5da4314bcfa1c86294ff7650c529faec218a53f9c665d0a7f388caa167e731954)) else (if j<4 then 0x21dfa8730043bf10e60086ff38c87a85fc7150f50dfee730ea1bf1ce61d437f21cc3a86fd4398750f7c8620ea17f1c543942ff38887286ff4398650dfc8730ca1bf50e619437e21cc32877f4314650efc8628ca1df50c51943be218a3286fe4398250dfa87304a17f1c543542ff38886a86ff7418550df8e830aa1bfdcc615437e398c2a86ff4318550dfc8630aa1bf50c615437e218c2a85fe7190c50bf8e2a18a1bf90e611437ea1cc22877e4394450efa87288a1df90c51143bea18a2287be4310450bfce329e817f1c553d02ff38ca5a05fc7154b40bfce3996817f1c532d02ff38865a06ff7398740df8e730e81bf94e61d037ea9cc3a06ff7298740df8e530e81bf94a61d037ea94c3a06ff3298740dfc6530e81bf4ca61d037e194c3a077e5214740dfcca18e817f9c653902fe38aa7205fe7114e40bf8e2a94817f9c732902fe3aa65205fc714ca40dfea730c81bf94e619037ea9cc3206fc5398640dfea530c81bf54a619037f994c3206fd3298640f7ea620c81ef94c41903dea9883207bc5310640f7ea420c81ef54841903df99083207bd3210640bfceb18c81bf99631902ff38ca6a05fc7154d40bfce229a817f1c552502ff38e64a05fc754c940bf8e299281bfdd4615037e3a8c2a06ff7318540df8e630a81bfd4c615037f298c2a06fd5318540df8a630a81bfd48615037ea90c2a06ff3218540dfa6430a817f9d6315037e32c62a05fe7194c40bf8e2a98817f9c652102fe38aa4205fe71cc840bf8e2990817f9c4321037ea9cc2206fe5298440dfaa530881bf8ca611037e994c22077e5214440f7aa720881ef94a41103dea9482207be3290440f7a65208817f9c754cc2ff38ca9985fc7155330bfce3296617f1c552cc2ff388a5985fe75d0b30bfce3a16617f1c542cc2ff38885986ff5498730dfca930e61bf55261cc37e2a4c3986ff5298730dfca530e61bf54a61cc37e294c3986ff4298730dfc8530e61bf50a61cc37e214c39877e5214730ef8a428e617f9d441cc2ff3ac43987ec5288730bfce32a4617f1c5548c2ff388a9185fe7194a30bf8e2a9461df150528c2ff388a5185fe71d0a30bfce3214617f1d5428c2fe38a85185fe7110a30dfca930c61bf152618c37fa94c3186fe5298630dfaa530c61bf14a618c37fa14c3186fc4298630efca428c61df148518c2ff3ac83187de540c630fb8a818c61f7d48318c3ef29063187dd520c630fb8a418c61f7d08318c3ee21063185fe7588630fd8a510c617f9c6544c2fe38aa8985fe7115130bfce3292617f1c5524c3be2a0a4985fe7114930bfce3a12617f9c6424c2fe3aa84985fc7150930bfce221261bfdd4614c37f3a8c2986fd7518530df8ea30a61bfdd0614c37f3a0c2986fd7418530df8e830a61bfd50614c37f2a0c2986fd5418530df8a830a61bfdc8614 else (if j<5 then 0xb2088c08660848081207f407c60788075a072406fe06d806b20684065e062005e205c405960560051a04e404ae0468043203fc03b603700332030c02de02a800e0026a022c01f601a0016a012400fe00e000b2006c00260000ffc87300a3ff50e60147ff21ac028ffd4358051ffae628c81ffd4a31903feb98a2a07ff528c540ffce828e61ff5d0518c3ffa9483187fc5290630ffae828a61ffd4a414c3fe29482987fe7414430ffc87a9621ff50f52c43ffa1ca5887fc4394b10ffe86a9621ff90d52c43fea1aa5887fc4354b10ffce732821ff5ce65043ff2a4c6087fc5498c10ffea8b1821ff95163043feaa2c6087fc5458c10ffac9a9821ff99253043ff322a6087fd6454c10ffacba1821ff99643043feb2c86087fe6550c10ffacaa1821ff59443043ffa1cc4087fc4398810ffe86b1021ff90d62043fea1ac4087fc4358810ffac9a9021ff98f52043feb1ea4087fe43d4810ffa87a9021ff99252043ff31ca4087fd6394810ffe8729021ff10e52043ff322a4087fd6454810ffcc6a9021ff58d52043ffa1aa4087fe4354810ffa86a9021ff10d52043ff318a4087fd6314810ffcc7a1021ff58f42043feb1c84087fd6350810ffcc621021ff58c42043ff32664087fe648c810ffcc899021ff59132043ff32064086ff7398654df8e730ca9bfdc2619537e384c32a6ff7418553df8e830aa7bfdc06154f7e380c2a9dfe70d0f52bfce321ea57f9c243d4aff38087a95fc7050e52bfce221ca57f9c04394b7fa1cc3296fc4398652dfe87304a5bf90e6094b7ea1cc1296fc4398252bfce221aa57f9c04354b7fba0c2a96fc7418552dfee630aa5bf1cc6154b7fa18c2a96fe4318552dfa8630aa5bf10c6154b7fb80c2a96fc7018552dfe86302a5bf90c6054b7ea18c0a96fc4318152bfce1a18a57f9c24314afe38286295fe7010c52dfee7308a5bf1ce6114b7fb84c2296fc7098452dfe87300a5bf90e6014b7ea1cc0296fc4398052dfee630a85bf1cc6150b7fb80c2a16fc7018542dfee730885bf1ce6110b7fb84c2216fc7098442dfee830a65bf9d0614cb7eba0c2996fc7418532dfee030a65bf9c0614cb7eb80c2996fc7018532dfc87304a3bf50e60947bfa1ca428f7c4394851dfe87300a3bf90e601477ea1cc028efc4398051dfaa730483bf94a609077ea94c120efe3298241dfa6530483bfd4e601077f29cc020efd5398041df8a730083bfd4a601077ea94c020eff3298041dfa6530083df150528c6fe3aa8518eff5498231dfca930463bf552608c77e2a4c118eff5298231dfca530463bf54a608c77e294c118eff4298231dfc8530463bf50a608c77e214c118dfe75d0831dfca930063bf152600c77fa94c018efe5298031dfaa530063bf14a600c77fa14c018efc4298031dfe8730443bf10e608877fa1cc010efe43980 else 0x844ea44c4449e44784452441c43fe43b8438a4354431e42e842b242844246420041d2419441664128410240cc40a64080405a40343ffe3fd03f9a3f7c3f5e3f383ec63f123ec63eec3ec63e983e6a3e343e0e0cf03de83daa3d6c3d063cc83c8a3c5c3c363c083bca3b943b563b083ada3a7c3a4e39e8398a394c391638e038b23884385e3024382837fa37cc37963760371a36ec36b63678363a35fc35b63580354a34f434a63468340a33ac33863348331232dc32ae3270323a320431b631803152311c30d63090305a30242fee2fb02f7a2f442f062ed02e8a2e5c2e2e2ad82e1012b62df22dd42dbe2da02d822d64239e1cd40af62d462d202d022cd42cb62c902c722c442c1e2bf00ae02bca2ba42b7e2b602b3a2b142af62ad814a221742aba12b62174217414b82a942a5e23bc2a402a0a0be029e4263e29be0af629a0263e297a2954293629000af6277e28da28ac0be0288e14ce286014ce284228240ae027f627d80ae0239e14ce27ba0ae0279c277e270c270c270c27582732270c26c626a825cc268a265c263e262025fa25cc25ae2568253a24b2104e251c24f624d024b224742446241014b80edc23e223bc0edc0af60ae00e72239e2378234a0be02334230e22e822ca22a40be00a50227e0af60af622582232220421e621c02192217414ce21560af60dd42130211220e420ce20b0206c0ae0208a206c1710131820360d160cc40cf00cc420101ff2117812cc1fdc145e131815481fbe12cc1f901f72145e0e5c0cda17c61f4c1a641f2e145e0cc41f101eea0edc1ebc1e9e1e781e5a1e2c1e060af61dd81db21d7c1cf21d4e0af617e41cf21d101cf21cd40f4c1ca61c781c4a0cc41c1c1bfe1782178218301be00af61b1218461bb21b941b660e5c0cda1b121b301b120cc40cc416ea1ae412621abe1aa01a821a6411961a021a0219981a021a461a201a0219e4119619b613821998197a195c1030193e14b81920190214b818e418c618a018461882178218301710186418461846183018020d16178217e40cda17c617a01782174c172e0d1617100cc416ea16cc0bc20edc16a61688165a0e5c15480e5c163415fe154815e015aa14a20ae00e5c159415661548150a0e5c14a214b814e414ce14b814a212b6147c13181318145e145e1440135c141a13e4131813be13a01382135c1336131812ea12cc12b60cc412900be00ae012621234121611f811da11ac00e00fbe11961178115a1124110610d0109a106c104e1030100a0fec0fbe0f9000e00f720f4c0f2e0f100ef20edc0eae0af60ae00e900e720e5c0e360e180df20dd40da60d880d6a0d340d160cda0cf00cda0cda0cc40c9e0c800c4a0c240bf60be00bc20b9c0b860b580b320b140af60ae00aba0a9c0a6e0a500a1a09ec084809be0988096a093408fe08e007f408))) else (if j<9 then (if j<7 then 0x9410207c02d01d004221a3c8b43240f00b4941020a40a22d2504081b4100040c1c182088801040b0c110088283c001040b22173900040f409688a48320b0140cea225292004102c88495749546951894da94b4946094869460943a9414939a93e693c0939a9374933e931892f292c4928e92689232920491ce9190915a913490fe90e090aa9084904690208ffa8fc48f868f588f228ef48ec68e988e7a8e4c8e1e8df08dc28da48d5e8d388d128ce48cbe8c988c628c2c8bf68bc88b9a8b6c8b3e8b188af28acc8a968a608a2a891689f489c689a089728944891688e088b2888c8856882087fa87cc878e87508722841486ec86a686708652862c860685e885ba857c855685308502820084dc84b681968478844a841483d683a8836a833c830e82e082928254821e820081da81bc81968160813a810480c68098805a801c7fe67fc07f8a7f647f2e7ef87eca7e9c7e5e7e307df27dbc7d8e7d507d127ccc7c867c307bf27b8c7b367b187af27acc7a9e7a687a3279f479b67998796a793c791678e878a27884785e783866ba781a77e477be7790776a7734770e76e876b25948768c7586763e761875f275ac75867550753275144b0474ee74c8748a7464743e7400740073da73a4737e7350732272ec72be7288725a722c71fe71d071aa7184715e7138711270ec70c670987072704c70266fe86fca6f866fa46fa46f860e5c6f686f3a6f146ede6ea06e6a6e346e0e6df06dca6d9c6d6e6d486d226cfc6cce6c986c5a6c3c6c066bd86bba6b8c6b666b306b0264f86ac46a9e6a686a426a1469e669b0698a656a695c692e691068d2689468766850681267dc4bea67b66778675a672466f666d866ba6694666e6640661a65f465ce6598656a6544651664f864c26494645e642863fa63d463ae63706332630462e662c0628a6264623e1a02621061ea61bc6196617061526134610660e060c26004609c60766050602a577060045fc65f985f6a5f3c5f3c5f065ee05ea25e6c5e465e105d885dea5dcc0cda5da65d885d5a5d245cf65cc05ca25c745c3e5c105bea5bc45b9615485b605b325b045ade5aa85a7a5a5c5a2e59f059c259a4597659485922592258ec577058ce58a85872584458264c905808498e57e257b4578e5770573a570c56d656a0565a562455f655c85582554c5526550054d254a4514a54665124542853f253b4537653385312512452ec52ae5270523251ec519e5170514a512450de50a0506a503450164fe84fa24f7c4f364ef04eb24e844e564e304e024db44d864d504d1a4cec4cae4c904c6a4c4c4c2e4c084bea4bac4b7e4b604b224b044ade4aa04a724a4c4a1649f049ca49ac498e4958491a48fc48de48a048724844481647f847d247ac3f7c47864768473246fc46be43fe46804652461c45ee45c045924564453645 else (if j<8 then 0x50313001018300c5400a030c1101080c4020605001115080c1834200030c2010300c4040a030c440411080c505040908180c30104420312c0141030ac5040c2d0618040c001c40507010c1c2820601070c08040c1c1850604070c4429380441104070d381844301060a0410040ec13c1c50300140e8895000c41104140c4410281c0c507402914101c040c882050740031411001c040c88206222907010814553500a494200470403080c1c0c183050c03000414040c002844501032200081444941d380c51107040c001c0c3020103070814201c0c30502290807153820a495341c60803070c140421380c5010308071038201c30c08070c1400043040a010c1c0c041842204010c0818103082207010614048810301040a0c28100430106040c2c04103000a040c00881030507030c941c0410406070a0d38280c31103070c1c0c202034b0a07141c2820311070a0c44280c1041107030e3c342028100c60025040c181c0c3014e03111010180c301030b0710300004311250c0401140450100c4071103c0010c1808301030a0711c00c0118100424911250c041430100438f0d030cc925041c143018104010808104420c04089430100440607010d38045031101070c13c0082030041c6051122041020045030a040c0c441c0430411250c0410441c04308032225041444041c3060c080d380444401034e0a1114040ec1383050e49070c20003030500030c968804100c50406081c180c340030a0c1c440700880c64022030c1d4c29000c8861101c022070a18441410880c5140a080c28881031104030a1100c80c3110422070314200810c80c50322060c040c004440d06040c0c2c103000a080c284420c030a002214203010304080c0c103022f11420411081020301044208100508103010300820614281c0c30a07010f1418103300286110a070c040c181c40a0708181c229040a03102010043060ac5080c04191430102841145c20a0414181024e080a0f0915382840a0808140ec148105c2455204130800103040c030c200420a040c08102030283080c4004421410182032f010342000818cc2810010850b29030607142c280c1820106060b040c040f4018201c60a01d00608071b401c103d001082907140818201c4d00432071340101c30703d0250804182c101c32d2540080115001c040f40bc887a907402206170004b7401088601042206100453400c4a225d003105804102c8852904062211001c040f40a4887d0050740a906221c302c043050c04d00315001410202c0460a03c0040608290b20140d00134028605400c04060b1b40040f00181c2088840070103d02218380d001c44886400103d0060708222340280700181c20888d0c02d0c0604221c18102c884060708292214040f390050206d0c001320408221f400688b4 else 0xc00ac15a50b0a141086901850a041400442a140410207040385080a141508ac0614281078007060c1019342804ac1060706450410182010304c2402b08100e0020304030180822b0818192708102054d0c80012b08183010203800c080e02082820407450406101d14181040306250410040c94201c5040103070614a4100c04201c603040607100c04181c40a2904012580061c58a4100c96001872f8b7205a96962030022ad0630a4b410049421007b2a9010a0840061ca410bc89005a92240061100a4108818506290403a225401c5aa40c950018605a90103af22401ecaa4b694440c20bd009030b258006141994a6b5880c281488022cb0129258006142c19c996b410301488040058c162f06b27200a20c0ba9042ca4200c1a88950070b0325a940061abc0c188aa500606a9042240141820a48900506a9224010940c4419001060001062504141850bd001051101250b08401b02a40c94101862207034001458b06200501162c1850a11292508401800a4b49410301870a22ce4045a9061c2805000d14185872fb20a010608a940209410442c19006110001250406192cc8103004b40289bc20a6f320a08032900a24b245828a41200881872f060aa969a5030022b2082c582c28141020048ac801a4b164022061018a4108820950076f0703012508181c18a4108900625a9062240141ca4101820890072d070103080618a4128895002060629040003070122082694440cbd002062d2904224014a4b6889411006292d00010304220620bea40418128ac9008082904062240181aa68894110060301000422061a94a404128ac90070a062908224018c828208aa5006ce0604a22529401c000c1c04881860aa51101030bb2402014208aa5005060b04224014182c5030506030c301828303080810200c303060c0c042820308010a0c1020300c4080a0c0c001c19080c50306080c0810300c40208010c2434103020502080c0a10001ccd081850d0306141014201050406040314100c1850308600503102010140c48206030c30180430c06030c001c044440a04c52d0806182c18443000725a20603182c88180c404d022031340180c30f11220310080c182040b06040f401408a4182060b030408100134c8101850108030c188810440450a08010c20180430a0501060814201828301080a0c24c8043220a080c1f40b430407d0010c101f4030044d02d0c04033206c920200410304060a0c880444100c52206030f40280c307d0220310001f40880c51122030c28001d4f400c1888807d022110a14100c2830a01060410040cc8104d022040e3c17243420100c70d0803320414001f4088442860bc50c080a14001c284440a080c0c28243020400072f420b140c18245c2010410283018104060a040c143010184b045c204100501080c408c0)) else (if j<10 then 0x1101044890004501250806101045002818525030a0410281100044220a040c1988103060462800114118a000440a62040c94042018462060104101a000420400040603101a00100444b0425070801031d2c18440c1c54b06110703152c14440c1c5060103084b07182094041c44b06010825ce0a1e3d2c2288941064b11070a1004281c0e2c106068b070412380c283058b0703100e2c1c349030a8b07141422001e2c2860b49030a04143800280e2c1060a8b070e2c44940c1c5060a08258b071a2c2094042858b25070a10462c281c4110401400c14189689000c046112501400c141044050030504080a0c1018042011003060625084001141030283060325040c163f242094050010711040c4001160010303720c04800114040dca00305040c800110240c041200306800c040c94060030406080125800c18180c940410580040a0e0030283040c8003124c2812003050a800104120004103080a0480250c1828209600305708d11072f0c19c02044181c046700006250711030121c0441c0494306701107010c14501044283057008110103060c0721c0182338c80467008070a10180c5c3047008a2250415c018201c045720405018e0cb01dc81404101a38307b0720c08010419c832c028123804772090c08b001041ec1c8302a0010047050c0104101ac0041c4b07205038007011c04141029ca38307b00401087289071c100428163832c1c88b00004010b7208890724140c05c81c5b00501071016c0041c40b05040301b0890722c20001c8201c047b0090b0a0407182806c01430106b001070ec04404941c5060811010cb02507200ec094104b00811010306170c22c0282044322c941c8090825a24001031c24440d002850611224003144500940c40911224003142420040d0088181d2c9091125010a141820049500286094b08a22504182444890028549010a62038b041c0e00283068b62041200280c380620a0c158a000c46280030d2414280e018a2c7050862800a140c281034e00490a038b041d8a0028311802503101828222c4600947098b25010a14262c041044e0b0901800a181a2c301040180030a122c302830c80030d382c2432000c60b0a090301800c1c2a000438b0a040d380024280e2c1070b090c80011424449600285110580220a14af081030880041111483010444528204081030ac10305400c06040a18000c1c04501860006050307080a1c18140c1d00ac287118503800a144614042a00206850380080a140e141e00285060304800a141c2c00183050603802b0a14241c00182850a800c0c2a0a00204040c0a08101e0a0028407041406101814300420106060c0a0c2a2634181708ac1080ac285080416c0230a1638286050ac28508041823081216382860485c28e690a18ada70a141058ec285040a69b01 else (if j<11 then 0x7010320111a00300c30182800312002830307828003103c2480300c186000401081000243010282060f8904c23320061c801c0c302052004070c112b081c00ac1030201c4472b0c07082011180e0030184050173828008181e00302040773820c800618821411a40c2064f0103080414021708102054f6985c22004081c801c2804205200407110a01081c002810041c2060a0111070815b882241214042076e2015b00892011db8802c122614042086e204215b0080a0120200456c080130a2615b8a08016e89c285201c210804548014130a2616c1b8c058908016e0bc242852028045018300070c0612140c182044007850806140f0a15a60018601c2856d804b18b829a70a15b60072e03c2854b80061c10185030604800308140011880c1850a620408100c19a6001050f080103620a80062006002832e628001101828100448001080c18143188102060f8001081028b41c301850703060c101424322c100462e01800c101806003047205030c8001181432000442e0b0904030501800c2421ca000440a04800c10b800240414322c1082e0c80011024201c041828604800a0e000c2830462800310100e002840103490a0480621c0c12002840462800a100006141c0c28207076f800c112e081c32002060780080c101dbe02092c50a082b010414142028301810685c280040617080615081018685c20106041417082818105060a08010414282031000c540c206031200300c18482018003102832000c4820380061010300c18482802b011014440e00305038082061006081018404070c0611c024282010300c7c206040e0004104440104110c1004503b00a11040c144608101840ac20507400118b414202900301870c0785802b0618301e1601a41860701140612001830385802b0610221601b41850a2dc201061444ac1c04406110701101404201c40605110107140c943010ac2867009040bce0a011c201c2830c070a80040619340428181050706040c153404181c5078e0a0611343004281c186050706010814ac300418141c107064d0a0712c000182a380460806070410144404181c58d01450604143c10281cac0c611224003103c440d005050c04032b081404185030f090b254001081d3c14203200180c78062040d380e005047205620c0380041e00040d88182060c030804113c18158a01a42078006030c3d88ac20041064e62018003144404103620a080c3e00200440a030804103c2a00200452501060310000d14044892b070311c02c24441c0c6050c0106031420440c1c40c04082b031404181c30f0b25ce0108193c140c1c20516698e0306081858180e00102064f0103040814141c0c1842b080307113c3ac000200c1c7720805070c06041c040dc8201c50308070c300c10204060580076908181804940c44e03450 else 0x1004440c1858504111780160044040c185800007011103061c1444040c40b11060103162d88280441105010310180c1004404250603011444180c04406620a03109418040c405494d1101031806881820425a20a081214100c182054007852506081a0011a40c42f80041101081a0028101c0c506802540040718592ca40e008894725040122806918060011884802901046f0318a40410306292d038062193a0018104160b25038029011ea4100c184002d06041238b40d001a8862f0b29014004a21ea410440c1852f22034006ad19011406b588522034006ad151405018ab450062060e141201bc2053285804ba21428320011a452f0022b208149428203062904220c80b24b22c822881840140b2a210580d02ca8850108a206101a88282046f00252d06081894a405012e8860b03402569a21812140c1820540852506a214b40d02881852f014008a214100502884290340a21200100c1842f80851101081a02144428200c68040042506a2182c940d01a6886080140af04140c2102bc42f000b69041638a4050010529014004a2142c200d01a6bc6002d016f0414b418282048e06030a40a91ac820041102a46002d6f0810801c0c301852006040701110a1c0010040c181c44701030706111454801c0c04446150004010389071120040c1e2480446030c060c2007082840120140a102b081830004030a0815008010141c180c704c220031214200c304200785080614141c200440703800c11008013081c180c70f04c220031480101c040c446152008070301111c801c0c04445200504070103111c1a0010300c50880040114142200100c28520820780040511060324540010040c1c447050))))
def g63H8 (j : Nat) : Nat := (if j<1 then 0xd402000249b000000000000000526800000002061000072ed8206ca1d13f0001021b010586f0000e35c00018395092247404b8000a2bb82f800000005242000000000009382a2b2cbc08b60001816000030a1000043fd13580c134240003cdf0196f11660d000018fb93cb66b40000000c08e0000000200f0000256c00021690000000000068180000e6b800071e800012256c46523ee49121140000000b4f2e4df43d0000000000000000000000168e30c38000a110a70d144000051f4a4ac00000000000000386980000000000000000000000000304880000000074400018f7225a00000007842e4e188c8ce58000000107d0000000080dc0001c2a08b9127000038dd8000000005d0c3a8000309143b7cbf0000000000000000000f16bc144d438000a22aa51c00028d4000000020a4000000000001ca90000000000000000000000000000000000e340000388f68ae000000024eac06db34e0001523c22d000000000000000f0218374000781f0001a490514425c0000000000000000001221000051a6529e0002004ca6e13552732886f0740000000000000000001062d50c32750132e6200000a0e0001679f0c0d1ebc47f218285a694d241105b650f8000325089b0000215380c20001464889f73ace55851b000034400647934b04e00012057d32800031f126e0d0e215a542b85328fd000000000000000695c00000000000582b000000000000000445c000000061ee00000000000000042c6000000048d013c8000000050dc000000020bd800074ba0002d28000081a508f000039a4d48c00014470000a0c626a00000000b19108ac00b21ecf336000380d00000000c77c000000024f1e4bc000000000000000000787b0001c94e8d6419542d6000000010690000285e87c8000000142ad8fe09310000493d891d9600000a2e892d80000001047c000000040b3e4d6cac10660000000147e8000c24a20c8000423dd31a000000000000001e544000000000000000000000000008924ccd0000e120c00c00051a20001c169c115037d274836400000000001c4c00005a1aa18c00000000000000000000000000b12c00011214a5e00000000000126a0000000213b0000e0ce000000068790001e83400000000000070243e80000001248a90351930001a0fc000000013e42104000191600000001c2f800064f5a4d000018230001214000011390001414e4da108283d4000205059f30001a80111892240228607000030070000262800079670293a6bc00000000000000012851412032c410f0423c25c02401c207a0c13c15c12029c700108024104208108c08834900005200114024510508000f0441400800c43412460420813010040052000001010c60002400010010001812c40821500100010820450851cb0890c8 else (if j<2 then 0x5e40278000c418a499cc0607013c6a9d14c7000023304590917e02c0223c3cc065e0e27406c4138052083f3c460208ff60e00428e99f01e8982c2f800000001a550001c864930000d000000000007237000000030f080000001e2340007a440000431000038a600000000cc83146324f61fc000000083740000cde0000422449ec4268000000048d4000326600008044000000052e40000ced49ab00008826cfec03843b120860a2800091cc000302d8000000121700000000000000000000000b3a6000345469a9b0520002c63a16e63c0000381b0000f177088c00000000000000201af89d00000000000492e000000000000000000145e888c800003ea61dc8ee000000000000000298550bc000000000008502000244e0000000000030aa2a13320c00000000a30b3a80988000000044ee00000000000000063b2847800000000002c5980000000e33400069750000000184c00000000000000011db0000000146f01b5c4a4000106c18e100000000000204400000000000000091fc00000000000000000000000000c1e9e02c00000000237c9f800000000001872b08d180574db264b4b30000000000034528000d0d8c2bc000680400000000000101d6054250000000000001611811d6117e1ab6250000000014b00002418485d927800024e3724d000103d4000617000000001cf4e9cd233e2749d425a59000163bed1132610000c55c0000000000000024618000a338e06c0004a2583ef018b01e000034200000001000003dba248c4d8000000000014828000b33c0000459000000012950c8c694e000149cc000000000000000000000000000003c3e00f6000106c148830ca000000034ce81d7341e68cd8bf8251000000000005a4000000001538b1f800000000000790005000000058800000000000000010e4213a346d2b10a70001a9f000078bc000042f74448000000000000007a02e1146859017f932000000000000000922600038bb800000000000000000000000001809800000000001456f955319984cd4c6390b0000000000079c960e4c5cd513b8b874b4e7da8d8d0556487233b449c90cb2c2000000019a500000000000000011d00002c030000739e00000000000000000030738000000000000000000000000ed813980000000000000706a000000038b88000000021ce90f725f000089bd87e0000000127100000000000000000128000232e0000000000091b5a3c000000007473e4200002801000000014130000e01800000000000545306fdceca8b70000a3ca054d12ab2960000000121d0000071400038120000a6500000a4154140000c8080000000e0b7cc300000000000000011b300000000000207850d76844000201900000000000313b914668878ccf83354c942a88a500000000000000071c80000000000000 else 0x1c51727f10fc00000000000936e000000049a30001482c000000000000000cee80000000000000000000000000000000000001a6e400000000000000144d18eee2bc67ec0003014320509c800000008149237cc87f9f90000000000031622050e8b14f30000f48a00000000000000000014a820400000000000000000000000000048db0000000292b8000b1c8021c0000000704948d000071591285481000000000000e3a80000000000000024c7800000000001d0280000001e4b0000000073a1a57dd318000f477e2c0840318300018939074924b0000000293ef83a919e00034290000000000030ef29410000e07800000008342a19400011c70000615800000000000000382b80005507e5f583880003454859400000000000000309038f10000ca1400070c0000000000000000309561db4188000000004f4000000000008428000113ea36400010c4812900000000000196a000000000007868b3e00002c8e2864000000010db216c0001a40d026000083e20000000104bb2de67080000000705d2610c4280000000210c0000000b01dc05c000422692d0873800008d6c18a07be8dee24c00006a180000000028843ad10de09ea17f841c000483e00000000000000000000002871aa4a0000000000018e500000000000000000004a0800011ff000000000007a070000a))
def g63D9 (j : Nat) : Nat := (if j<3 then (if j<1 then 0x4440ff14440ff8c440ff0c440ff88440ff08440ffd5330ff95330ff55330ff15330ffd4b30ff94b30ff54b30ff14b30ffd0b30ff90b30ff50b30ff10b30ff94730ff14730ff90730ff10730ff88730ff08730ffd5230ff95230ff55230ff15230ffd4a30ff94a30ff54a30ff14a30ffd0a30ff90a30ff50a30ff10a30ff94630ff14630ff90630ff10630ff88630ff08630ffd5130ff95130ff55130ff15130ffd4930ff94930ff54930ff14930ffd0930ff90930ff50930ff10930ff94530ff14530ff90530ff10530ff88530ff08530ffd5030ff95030ff55030ff15030ffd4830ff94830ff54830ff14830ffd0830ff90830ff50830ff10830ff94430ff14430ff90430ff10430ff88430ff08430ffd0f20ff90f20ff50f20ff10f20ff90720ff10720ff8c720ff0c720ffd0e20ff90e20ff50e20ff10e20ff90620ff10620ff8c620ff0c620ffd0d20ff90d20ff50d20ff10d20ff90520ff10520ff8c520ff0c520ffd0c20ff90c20ff50c20ff10c20ff90420ff10420ff8c420ff0c420ffd5310ff95310ff55310ff15310ffd4f10ff94f10ff54f10ff14f10ffd0f10ff90f10ff50f10ff10f10ffd4b10ff94b10ff54b10ff14b10ffd0b10ff90b10ff50b10ff10b10ffccb10ff8cb10ff4cb10ff0cb10ff99410ff59410ff99010ff59010ffd5010ff95010ff55010ff15010ff98c10ff58c10ffd4c10ff94c10ff54c10ff14c10ffd0c10ff90c10ff50c10ff10c10ff98810ff58810ffd4810ff94810ff54810ff14810ffd0810ff90810ff50810ff10810ffcc810ff8c810ff4c810ff0c810bf98754bf98354bf98654bf98254bf18554bf18154bf98454bf98054bf98753bf98353bf98653bf98253bf18553bf18153bf98453bf98053bf99743bf98743bf98343bf99643bf98643bf98243bf19543bf18543bf18143bf99443bf98443bf98043df15252bf98652bf98252bf18552bf18152df15052bf98452bf98052bf99742bf98742bf98342bf98642bf98242bf19542bf18542bf18142bf98442bf98042bf99732bf98732bf98332bf98632bf98232bf19532bf18532bf18132bf98432bf98032bf98251df94851df14851bf98051bf99641ef10e41bf98241bf99441ef90c41bf98041bf99631f710e31bf98231bf99431f7d0c31bf98031bf99621fb14a21bf98221bf98021bf98750bf98650df14650bf98250bf18550bf98450df94450df14450bf99740bf98740bf99640bf98640ef10640bf19540bf18540bf99440bf98440ef90440bf99730bf98730bf99630bf98630f70c630bf19530bf18530bf99430bf98430f78c430bf98720bf99620bf98620fb08620bf19520bf18520bf98420fb88420bf99710bf99410bf19410cfd5254d7d4e53e7d0e43dbd4a52af99052af59052b798c52b758c52ebd0a429fd95429f19542f3cca32 else (if j<2 then 0xdd55caa665442a7714cf29675244a39145a2876507ea0053de27934e809bb511ea6a84cd498b12f3a59b4aac94612662480484c8f691d52373465c8bdd1592266447a87e10d9a167423682cd033a0143f3c7d48f869e9e3cb277fced61d523a0c7294e2c9c14379e6e0cd949acf34dc6834ce09960322862e8c3017f12f585d80b948ee81d7e5b907f016982cc25854aef15ae192455c06cf153229f65310a3c144828304f689d5137a266a4c1496a929e24ea493090391d7232422608b1111611304344842904e20123f807cd8f561e4c3ba075f8e7a1c8638306e38d9e1ac034886790cbb192420fc6348c3905542fec5e58b8d169e2c7c5740ab115100dfc5218a05139c25ec4a5890d1130232044c0876107e20043e187a80f0c1d3c38886da0d461a04325060c0b9c16402b3852909f212ec242046208560fd01d7837f06c80c9817082aa052c096010d01e3038206280a2810e007a03cc06c00c4015200f4047007300b000f400d8000ffd0f52ff90f52ff50f52ff10f52ffd0e52ff90e52ff50e52ff10e52ffd0d52ff90d52ff50d52ff10d52ffd0c52ff90c52ff50c52ff10c52ffd0e51ff90e51ff50e51ff10e51ff99051ff59051ff98c51ff58c51ffd0c51ff90c51ff50c51ff10c51ff98051ff58051ffd4e41ff94e41ff54e41ff14e41ffd4a41ff94a41ff54a41ff14a41ffcca41ff8ca41ff4ca41ff0ca41ffd4c41ff94c41ff54c41ff14c41ffd4841ff94841ff54841ff14841ffcc841ff8c841ff4c841ff0c841ffd5231ff95231ff55231ff15231ffd4a31ff94a31ff54a31ff14a31ffd0a31ff90a31ff50a31ff10a31ffd5031ff95031ff55031ff15031ffd4831ff94831ff54831ff14831ffd0831ff90831ff50831ff10831ffd0e21ff90e21ff50e21ff10e21ffd0c21ff90c21ff50c21ff10c21ffd0f50ff90f50ff50f50ff10f50ff90750ff10750ff8c750ff0c750ffd0e50ff90e50ff50e50ff10e50ff90650ff10650ff8c650ff0c650ffd0d50ff90d50ff50d50ff10d50ff90550ff10550ff8c550ff0c550ff99050ff59050ff98c50ff58c50ffd0c50ff90c50ff50c50ff10c50ff90450ff10450ff8c450ff0c450ffd4f40ff94f40ff54f40ff14f40ffd4b40ff94b40ff54b40ff14b40ffccb40ff8cb40ff4cb40ff0cb40ff94740ff14740ff8c740ff0c740ff88740ff08740ffd4e40ff94e40ff54e40ff14e40ffd4a40ff94a40ff54a40ff14a40ffcca40ff8ca40ff4ca40ff0ca40ff94640ff14640ff8c640ff0c640ff88640ff08640ffd4d40ff94d40ff54d40ff14d40ffd4940ff94940ff54940ff14940ffcc940ff8c940ff4c940ff0c940ff94540ff14540ff8c540ff0c540ff88540ff08540ffd4c40ff94c40ff54c40ff14c40ffd4840ff94840ff54840ff14840ffcc840ff8c840ff4c840ff0c840ff9 else 0x400c3800b12c088f0440b123c1001478e1a001820c4c2923c7001b0828b1c78d044c28c0038f1cc000d14204822478d120800a3c70d00083090a40f1c0068984158103c6c2121400c3c7001a2010b1c78d260800b3c108a01459e00308a01461c005890636805200040c0c68b185890a083041a0081c00589023e8052000a100478b185890a0840f0038f1c006810a2c700180af1628f1c00686064e8052400a0818193a0bc81e34282084c00e3c70016246820c228052c0020c228051878b12344420a0081ec05891a1610e0c48f16246820030522080083c5891a181001c78b12358111c0881e2c48d0d0828020302001900c002882c481e03c7051c589601410f1c18816241ce1a0028e2c48504206801c5881e00416241f01c3428e2c48504c068e1040b120808f00102902c485041820f0040b0c10680147861a0818e161481e342821c2c61e3410112002052078d0a08209003cf084c0083c58d0c384851c78d0a0848e6038f0c3414e06005852478d0a0800b1a7801618f602c48d10381103c5891a1c302001491e2c48d841400e080043c48d160830e0a40f162468e84158103c5891a201001c412040041e2c48d0c1400e3c5891a1a700a01491e2c48d0c0028e2c4820c5891a1f0041701e083262c107c04820f812041f01a083e00828d10592041ebdbd757ae0b5aceb29d601ab4354cea69d465a80b4dee978d267a39f454e879d0a1a04b3f4e7a4cef79cdb37c66b3ccc197ff2d9e575ca6f93cb15864b4c909915320b63dfc7198d8f18f62d2c5618993116e1efc38d86770b36128c1c7825f033e01bbfd77eb6fb7df31bdbd7a9ef385d17bc3b777eed0dd55ba2f732ed525b19b90d7176e135be8b72b6d0ad8cdadbb549697ed10d9eab34b659ec9858ddb14d61bec18d7faaf5d5da6b8ed6c3acfd591eb04d5d9ab3755e6aabd52eaa195372a56546ea87cbb5ea0753dea76b4e169b1d333a6074ade92ed20aa3a746568a850fda17f420682c50289fc73ee9b7ecf8a9e8b3c1e7684ea09cef391e6fdcdb69ad534ce673cca298e530d25fb4bb897032d0e574cab9951328da50349e49315251648048c99117213640ec7d88f431daa3a0c7188d991aaa33d463c8c1917722bdc52889ab124221b43dc87590dd61a6431c85d90aba12dc22483cd064e0b541488207031604ac06c806affddfe3bf9e7ec0fcddf83bed07d16f951f0ebded7b88f689ea7bd0a7998f271e2bbc1977b6e889dc7bb517634eb71d44ba447444e775ccfb97d7254e3cdc5ab8707064dfd1be5b7946ebadc99b7eb6d46d02d97db1435f86b90d67da9bb4e4693ed1319fcb3b466d0ccfd980b2ca6526c91d8fa31af62f0c4cd87ab0da611cc12580caff75f80be417b3af305e00bb5d7502e5b5c56b7b56d7ad715a66b3b965bac6b5876aff55dfab88566aab)) else (if j<4 then 0x3af24445c20830f1ac21041450d02be14e103af9a2008b12c270c2490916c2104182ce0d154c2802880a227455b0a00a22285101062d80288171434e0b0a00a2030a92a424584b40123c7060b0800a1c5d215356818b094802870b0b0800a189850d14629141081e2b80d8b0a904222851a2060a083800c246825e2e2c2a410b1e1828d84c2904203051a3e1309c288a42a684022e2b0853949638289062c130a41092618509053a02f1848f00286ce6708410286841c006081c30a123674066be112ce48d180e1001040a02be1001032f16266880200610bc50806ce1001d78e00c82d0441081c01484020e82f0e48ea0002071403252041844b4112f9c5af00c828309411069ca4b5e100831c028290e48e00c9485442c2103800a18194d00840e00c85030e2058424700642818d0e228042873214021070c2c2122a68c04199500e42f520c28404044500e52f1c0148404041d00e5535e38029181010611403980052902112d0453979438002a01038c1470045419041c70014a4201a0bc39238005442d9041d78e0010401a0a4392be68100112d0453949438004161c55e2d9295a19125004af16154ad020d100245b2523452202197802878b64a41a208216802978f1d005b252040504a1112d3800b52041ce81417a22a00b523a82d02003044458016c82a95a34101073a025a0897a0bd9095a0c522082c014bc5b25a31101520095f4000b64156820696740441949ebc7405a04004168895e39680020e8299d005a23178e64a56800c112a2165806434522181a740a0a57980190a440c44e80b45943c03214881d0522274016b4d00c8522841a7405e2ca5e2c2a95a30422004af16a568a4a899002428a9a303c00cca8222978b52b42830222740a088c5e0058552b40839d028223178016a56d3181844e814111a005a95a345019d012d044bcd1d005a918016d00888a1f005b2523a48008968225a68016a45019d0282f4452f1d014895a280044a88598be80024b40a9113a00b446135e3968201340ce809515064a4f5e3a02d140020b4448d1c0058904202b00250b1236105020071c00589601888d0448f1c005890d082b00650b123e105060071e3800d121a105600ca1e344c20a0c00e3c7001a0858c3c7001ac08890440f1c0068184145903c69384140801c706003c4840a38f1c00205042433006505043c4830030e012468b0a30e00141080234590141131a0400c38070123428c3800d0a08488602890a0848d140061c0248f161461c002820c3c58e141131e00510041af0a28f1c005891a218052478b12340051878e002c48d22c01123410a10bc28c3c700162468660201143800b12080f01e1491e3800b12083056050a162410f0a5000e3800b124580a1a08916246820028e002c483e0086852470016246c260144122c4c20a3 else (if j<5 then 0x5864a899042068222287870239313c194e0230e0c2c2071468f0208307185a592085010a8a7062a90a0e3058961380921848d020c78b6028214043020ac270a1c5921a1060104c2787287ce0c352a253001923c40b1a10a0c1c8811c02029284324a378054410190446020e29940284000338282062071e440ce1b011032298f0c1548c063604e4420c1200584640c6033802944206263e70b021202544a66963c10d080c40c081802820b0b248b252226a24a0c0194990b10301cd5200964284c2442c1800848a9295132002071c2d48c06880082030504951299c0c8123440b061c6263c709e0341030e4b2102d2a29c0c7043030a653438e1414e062051bc0107062d31e1548c0634107105709cc81884c78d522038c0f80c9c943cd524091a2c4070630f1a098030e30b92098320aa48cd4a0c44e36932602c64e100c0299a58f64284c20e2c6b00610b602a4824a8994e1048f1c40592523018d04203983c5051a081ce00951290c60f1a0110414300220e7404404700140840c2cd0e1510a0c34e0a220220230d220c7ce80880914c684103008f81391062c3054a0110a083c0004838210280903e70b9a3410e01019012c30d9e8820a040220c20b0b2408a4a880062690a128860b00048161808a001060c151001428b08300cf008871e2b80d4a8a70320711160818718111160c38a3c30d0416703144110a0850714282222c38318705222c1070638b0c24108062a9872468fe09514e1438a120888b0e0c71e378329c0c6044458a0e282062c3881a6820a4418a9c9438b2c7d2150838d062c21218681063c5ce14403041670b1434f242848806085872498f4a2460d0804826441ce130178c20332123670f148a0012a691041c53280308220e705808808e4c8839c2602202453261820210044ce8030b1e2848d113a0320248200106084c78b1a946496410926288ce130110120101003040c1669164124a24a040163d90c1a040041d90a1b0860f0004814104014a8a4b2004cf1c104020200610244024a882840240de13978c147891bc0104183b20bc12a29c0479a0b80a653860fc02820e04513c0107022930c1448410080f09c30be1399011098fe02468418389e095132083091bc07870230904c0087143499a088b064142224a2c0ce38786a4c84c218341b0085b2143610c1ec27012450410080a5452584e645939e389041004130921cb122010b141510406480121c8811c2e0221451116111031670b0c042c0062880e44605808850e440ce0b011031c0090e4408e1701103283091938288062a0534458b4a200ce0a8a00a24592220820a0638e002440216119032449103385c0442884400186182cd22285a24a0c0144290a1b09103161091e18083002860a8800a1278a100c580443861a087841830917082081498f123670818 else 0x70a08606142875a1a10a18288042860a1c2c2141850814106180c60814101102840e14103103040e042f0840c71210106180c61e10688030818e34202102818c3420702157f0840c9263c684041c48c0c48f0a246840ece1082498f0a242071a08608287891a103c2661881a0818f0c306080808b2828f0010107a0b46100038b841855c005a91a140862248f0a0c3111570012b41860a2c892b800b5a182a92242e00282848b09486257000a2820822b6294165ae001548a08228118a2c62d3570014101450b085862870b52b43050044816a56800c15711207d004942a21a181923c0040e36822064321a88586083500a081940c35000103850420190006840f411031c7d000154841a081861058d6410583147d0001038d44a44123e7000c112d04535494345a20824e5c0068f14151060250f5c0038b442875c006871f4110120784142c08a1c2a20c2855c002829e2008e3d7000a1e8220242e003410a033c308247ae00184844a8858a28682143c401189ce5c0048d1f41901287ae008840a1820b129512da00485c005890f4178c217000e2c4d0440489cb800b64252854540097343820cca80c1d7000e16822023ae00b43811624406a030b9cb800b1341901217000e2c4d05a3085c00201169682292b4a5c005890f411012078a0a245a21b40184287ce1634105a00c5121c2d0442850010385a08818e00585081e8220640012104070c0c550a688b1f3800b4a342054540516245d0441051e2468ba0119032000b081e822143ae00242050d0a80a2570017142c214208a01628d182840eb800404143421628900342020f4178c20009081c5c2103931e40009080838d1030b00482075e2e10e4c50c1c242061c78a0bc06c584108141780d8b0820e3c5091b085820a103143d852840828d0c10952342011e2a2c29c18a01482cd022c230841a7293000a120858561082130048404186031c78410340c0840c81a22740840c61a067065f02103206c2000c41f0800110589180008a2e100062061a3e70c063091604242063131e2780d090819044581090818c347b0853808c2c4b0193808c245b08410566a46850c1c61e14307103095a0c007185865a040071870a8a0804e0b094862814014144078aa42420cb4c80a400a11143840c316962a7008b099861e94593081ad00188663d48115161000c4ce174a6ad021a2c25200b5a185048b099802098a0a251069c0481dc01010e28d05c07810e30e0c14482162820124505041c30a382f0041c08d4c684043008f0e1891c24)))
def g63H9 (j : Nat) : Nat := (if j<4 then (if j<2 then (if j<1 then 0x17800000000a2d9000000000000000000000000409a03d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2640000e217000051e8c03400000000a01700000000000000000000000000000000000000000000000000000000000000000000000002b000000000f35f0000000000000000000000000000000000003040000023b8019b0000331a000000000000c1b90000d3e9000023510000000011c7e3f2000023a4e2610000000000000000c07800000000000000000000428c000000000000b27d0000b313722300000000000000000000902400000000610a00000000000080140000613700000000000000000000000000000000000000000000b3520000000000000000f26900d353a51407d0d4118d00000000138d21b6000000000000711e0000c3030000a19300000000d0fa0000000012dc00000000d1260000000000001260f2e80000000000000000739d0000000000000000000000000000000041bee2a100000000000000000000000000000000000000000000000000000000000052eae00100000000e391b1310000b2f80000000000000000000000000000000000000000000000000000000052af0000000000000000000000000000000000000000000012b20000220672a20000000053b3f003038e737f509d00000000b1f6b146000000000000000021de000000000000000051bd41b10000000000000000000070b100000000000000000000000000000000000053b1216c206600000000000000000000000072ab000000000000528d92d830a16282f2c193dd0000000000000000000000000000d334000043f0000000000000000000000000000070d9000000000000000000000000000000000000007900000000000071210000a0c1000000000000e3b00000000000000000c1060000a15400000000000000000000000060ed000000000000a293208ad11873f1000000000000000000000000000080f30000b1e70000a2a90000000000000000000000000000000000000000000000000000c1e08343000000000000f0b6000000000000000000000000000000000000000000000000d3a20000004500006162000000002324000000000000000000000000a406000000fe000000000000000000000000000000000000524400000000000000000000a2e7000083c5000000000000000000000000000000000000000000000000000010390000000000000000000000000000000000403301200024010012202220000004100110302000010014150100111220102011010100164011002201011101201110920030013201002010000000000001133000510003020310102012004100213050201100001006300000510010612001101420600001 else 0xc25e0000000000000000e3d30000000023610000000002aa1304f2ed0000b3cf000000000000814d000050c900000000000000000000e3d7000000000000c15100000000e2d40000d3b9000000000000000000000000000000000000000000000000000083a1a01bc34c00000000000000004183000000000000000000000000000000007057000000000000000091240000000000000000000063888185000073124013000020870000e3818044821b00007086000000000000f11a604b00000000000072f600000000000000001393000000000000a0470000b21d00000000f24000000000031f51e5000000000000000000000000f294e33900000000f0bd0000401e938961ec00000000000000000000000010420000000001560000b05d000063ba0000000000000000000000000000000000000000000000000000829c237e00000000920c0000000070dd00000000000000000000000000000000000000000000133a6335000000000000000000000000333000000000000000000000000070bf00000000000052a8000000000000000000000000d3cb1299f1ca802f619d00000000000000000000d02e0000000000000000805c0000000000000000000000000000000001c900000000f0a793360000000000000000000000000000636d2051831b13ae0000013b000000000000000000000000000012b900008214000000000000000000000000000000000000000000000000000000000000c14ad16972fb0000c23d000000000000000000000000e0dc000000000000530d0000e362234b000000000000522b0000d30200000000f1a30000514cd27b0000000000000000413600000000829000000000703e000000000000f17600000000000000000000b0650000000022340000000000000000000000000000000000000000000000000000001200000000000000001174931700000000d0920000000000000000000000000000b0710000e2480000617ca2eb00000000000000000000000000000000a2c20000000000000000715b000000000000000000000000e33d0000a23300000000c256c3a6000000000000000000000000000000000000000000000000000000000000a15c0000000000b3808972490000b378000071220000f059000000000000000000000000206100000000000000000000608e0000b18a00000000000000000000000000000000e272c12b0000000000000000000000000000000000000000000000000000000000000000000082b50000000092590000000000000000000091a461f3000032120000c1d800000000613200000000b1900000000000000000000000000000000000000000000000007277000000000000c2fe0000101800000000010791e20000e35800000000c1cf0000000000) else (if j<3 then 0xa1c500000000000000000000000000000000000000000000439200000000000000000000000000000000e1ac00000000104a62bad103000081ae000003df0000c0ac0000703c000000000000000000000000321f0000000000000000000020c200000000e30a0000000000000000000000000000000000000000000000005328d3aa0000000000000000f33e00000000c213000000000000000000000000000000000000800b000000000000000000000000000000000000000000000000d0f80000000000000000c04c0000b11f41ef00009069b3f3f224d10100000000a2da0000000040fd0000000000000000f1bf411100000000000000000000800073fb000012450000d1820000000000000000000000000000000000000000000000000000000000000000000011bc0000000000000000000071fd0000000000000000000000000000000061d1000000000000902d0000537600000000000000000000000000006306000000000000000000000000000000000000000083d891f833e212d0c07f0000a2539139000000000000000000000000e262000000000000000000000000126f00000000000000000000000000000000000000000000504f00000000000000000000000000000000000002ee000000000000000000000000000000000000b3d900000000000000000000000042a653d40000000000000000000000000000008500000000000000000000000000000000000000000000b25a00000000000000000000f1f9b2b300000000113e000000000000524f00000000000091ff000073a90000000060ad000000000000000000000000000000000000000000000000409870350000000000000000000010f70000000000000000b157f0e1000000000000a22200000000824190380000000000000000e3c2000000000000000000000000000061ee00000000f3d2b01c0000000000000000000020360000b15dc3640000000000000000000000000000000000000000000000000000534e00000000e375d06f000000000000038a000060ec0000000022cd000080a90000000000000000000083e40000b00200000000000000000000000072f1000072ac000021f0000000000000f3ea000000000000000082fa0000826b0000f0970000100513310000000012c80000832f833bb15981fb00000000000000000000000000000000000000000000735c000070f9000000000000c09400000000000000000000000000000000000090d7b2040000e04d00000000c3f8c3e0b0f2000052866199931c129ec05a00000000000000000000000000000000000003370000e29b0000e093000000000000832ce0be000060cf035d00000000000000009114000000000000c16800000000000000000000000000000000000000000000000000 else 0xf02720460000000000000000d26500000000c2a40000e1ce00000000e18c0000906000004141000000000000000000000000714900000000a140000000000000000000000000000000000000000000000000000000000000000013b500000000e0ae7179000000001399a1fcc2b70000d167931d42c000000000831800000000e1b4b340200a0000e1d40000016a000000000000000000000000439600000000000000000000000000000000128100000000000000000000b08b00000000000082e0000090080000c09c0000000000000000233243140000000000000000c172e12f00000000f3bd000000000000705e3194000000008105d18f3257237d0000f05400000000a08100000000a34f00000000b0e6c209e10e030c000000000000000000000000000000000000000000000000000000000000000000000000818700000000000000000000000000000000000000000000d36800000000c25842d60000e20a00000000000000000000000000000000000000000000000083450000000000000000000000000000000000000000000000000000c2dba3590000c0e800000000000000000000e0ba00000000000093fd000030b90000000000000000000000000000000000000000b112000000000000000000000000629f00000000000082750000000000000000000001660000000001c30000000000000000139e0029113f00000000f12d000073d500000000000000000000000000000000000000000000000073e12384d10b000083b700000000000041b2000000000000000000000000000000000000a39400000000000000000000000000000000000000000000000000000000000000004135307d000000000000000003e80000000000003366000000000000000000000000000000000000000000000000000071b3000000000000000000000000000000000000d39500000000000000000000000000000000b28e000000000000000073100000820b000000000000000000008177a16d0000e32d000071c00000b0da00000000000000000000e0b500000000305f00000000000000d090f10000f0530000000000000000000000000000730700df0000000000000000000091b8000000001355000093a7801ac377d28a00000000000000000000000091c8000032b600000000a1ed00000000000000000000000000000000000000000000b3630000000000005116000000000000000072080000000050550000000000000000000000000000000000000000208c0000000020520000400690af00000000000000000000000000000000000000000000000040db00000000000043f423da01dac06d00000000000000000000d3de02880000000000000000916400000000000000000000000000000000000000000000000000)) else (if j<6 then (if j<5 then 0xe1d933c6319ac26d0000d28b00000000427a0000a02600003404000090ce000000000000000000000000000000000000c12792c680490000a3c4000000000000000000000000000022ce0000a3720000000000000000e3a30000000061e3c0210000000000000000000063c700000000a04ef2e2000032d20000121e000000000000000000000000000000000000000000002110000063cc00000000000000000000000072a50000423f00000000426a00000000000010f4000000000000d250d3080000000000000000000052390000c30fc2c500000000911b0000000000000000000000000000d09900000000e1d70000000033190000a3ee0000521c0000000081630000000000000000202262890000000000000000f2d500000000000000000000f0480000000000000000000033ac00000000000000000000b31e000000000000000000000000000000000000a23c0000c1a900000000000070150000000072df0000000000000000b1dd83150000f07c00000000b38700000000000073b2114300006158e3bba100000000000000000000000000807e0000000000000000000000000000000000000000000000000000000000000000011c000000000000000091600000000000000000e15f13be000000000000000000000000000091db00000000d1a6000000000000000063e70000f17d10320370000000000000604300000000c2050000d155524d00000000000000000000000000000000000000000000a22100000000000000000000b025d28f0000000090ea0000000000000000000000003242f2959145000000000000000000000000f37c0000000000002341a1a100003371009e000000000000000000000000008ff1dfb287b1a200000000a120325c100e6133726800000000000060e0000000000000000000000000000000000000f1fe000000000000000000000000000000000000000000000000000000000000c1eb0000000000000000000000000000000000000000923a000000000000326c30ffd3d100000000827e0000000000003398000000000000000000000000b16b814b000000000000d38b71e6000000000000000000000000000000000000d2d100000000624600000000000000000000000030670000636ea0c300000000000000000000000000000000e26700000000000000000000000021ab00000000000000000000000000000000533c0000c1cba142630e62ef00000000000000000000000021cc000012c4000000000000000000000000000000003128000000000000000000000000020d0000000000000000f03a00000000b22f00000000000000000000000080196270000000000000000000000000d338000000000000000000000000127fe14e901f80e300000000000000 else 0x6e000000000000535753f7000053210000d36000000000b2fc803700000000000000000000c10d000000000000000000000000000000000000000000000000d171b36a0000000000000000000013860000000000000000000072f50000000000000000a2b100000000000001c280f6d0e9000080d2000012dd000000000000000081f1000000000000000000000000000000000000e0b200000000000000000000000000000000000000000000b1b5000000000000000000000000139700000000000000009309000000000000000000000000d2920000000000000000f0d53004000000000000000000000000000000000000000000000000000000000000337a10c4000000000000e2ae01650000000000000000000000001401000000a400002153000000000000000000000000000000000000000000000000000000000000d1dc000000000000000000000000000000000000f03100000000000000000000915e0000e2980000000000000000000000000000b3c300000000f0f00000000000000000000062bbb0a30000105853480000000000000000000000000000434220c5000000000000000000000000000080c7000000a8000031250000609600000000927471920000521000000000000013a00000a0e2000000000000000000000000000000000000000000000000000000000000b0230000000000001235000000008109a40560b4c3ed000000000000000000000000000013ef0000000032bee3f600000000000000000000815000000000000000000000c03b0000b3f50000000000000000000043e30000319e00000000227600000000d3c800000000b075e38f000000000000000000000000000000000000000043ad00000000a0e50000000000000000000000000000f17a0000000000004180818e0000e27c00000000000000000000000000000000000000000000000000000000000000000000000050f500000000a1382161c173000000000000000000000000000000000000000043bca285c35600000000000000000000000000000000000031a800000000913000000000000000000000000000000000507b00000000d175000040330000000000000000007ae25d0000b379000000000000625461130000000000000000b3460000a0ee00000000322c00000000000000000000000000000000702b000092e40000e15200004064c24300000000c2fd000000000000424c000041f522f0e0c6000003e50000000011d3000000000000000000000000000000000000000000000000000000000000e34700009170c35400000000000000000000000000000000706c7020f36772c900000000f35a00cad28000000000000070a5000000000203000000000000c3fc000000000000000000000000f3db000000008197000000) else (if j<7 then 0x7119000042b80000000000000000736fe2f7000000000000000000000000000000000000000000000000000000000000d21520c00000000000002230000000006296000030b023b400000000000000000000000000004115000000000000d12ab32e000000000000000000000000833f000073738251e084e19c000000006072000030d820736247000000000000000052bf0000000000000000523100007390000000000000000000000000f297000000000000f3250000000081810000f076000000000000a0aa52f3d4000000a0bc5082000051890000b21121f2000000000000000043d600000000939c0000000000007201000062f4a3850000000000002283c0a2213a00000000000092c70000000021c40000324a00000000627161e10000a1cd0000000000000000000000000000000000000000000000000000000000000000d3ec00000000c369000000000000023b000000000000b2550000000000000000000000000000537b000080fb0000000000000000000000000000c23600000000c3c0916f00000000b0880000e16e00001198f117000000000000000000000000f188000002b451fae2f20000f01d000000002083327841d2b2e300000000000000000000000000000000000000000000000000000000000000000000000000000000c32200000000000000000000812e000000000000000000000000000000000000a202d301000001470000f0a60000000000000000536b00000000115a0000217f0000000000000000000000000000000000000000000000000000418600000000000000000000b19f00000000000084030000f24e000000000000000011ada350f00c0000f3ca0000000000000000103d6104e0e7000000000000000040950000000000000000000000000000f39a42ec000000000000f1080000f3fa00000000000000000000802a00000000000000000000000000000000000000000000000071d6c0d1b09000000000000000000000417b0000b36500000000000000000000517e0000000000000000000000000000f05b0000100d0000010f000000004007239b0000000000000000000073ff00000000e1a5209100000000000000000000000032ff000000000000000062a0000000000000000000007011e0d60000b22d40abc01000000000000000000000000000000000000020de0000000000000000905000000000000000000000718b532072c30000000052630000e2de000011af0000d2ad000013dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c38000000000000000000000000000000000000060fc0000000082370000829a00000000000000000000000000000000110c0000000020 else (if j<8 then 0xc20e0000309b0000d1c600000000000000000291000000000000000000000000000063740000000000000016000000000000000000005333738300005279a21a0000000000000000000000000000000001f40000000000000000000000005184000000000000000000000000000000000000000071e40000f300000011bb000000000000000072cc000000000000000000000000000000000000102cd1d5000000000000000000000000000000000000e3bf939f0000000032d7000000000000000000000000000000000000000000000000000022270000000023f90000000072e10000000000000000834d00000000000000000000000000000000000000000000a323032961f7e3cd000000003041000000002063000040ef1196f35b000020b8000032cf0000000000000000000000000000000061e9c0cc0000000000000000000000000000000000000000520f00000000000000000000000000000000332a000033ce00000148731600000000000000000000000000000000000093530000000000000000000000000000000000000000821671ba10b70000000012520000d2840000925bd134000000000000000000002349429dc35ee3ab00000000e077000020c800000000000000000000c05600000000722a00000000e13d0000206b3080000070e400000000706a0000021800000000000000000000000000000000000000000000000000000000000000000000000000004402000000000000000000000000a1aa000000000000000000000000000000000000000000000000e0eb72e6000052a3000000000000000000000000321900000000000000000000e2a700000000000082e900000000000000000000000000000000000000000000a3c900000000e1b061910000c232000000000000000000000000000000000000000063260000d2d300000000000053c10000d3eb00000000000000000000000000000000000000000000000000000000b327922000000000000000009028000000000000d11d000000000000b2251068814f800f82f903af703f0000631100000000322e000000000000000000000000b0cd000000000000000000000000e38c0000000000000000000000000000326612cb00000000000000000000000000009144208d000000000000000000000000000000000000000000000000a19500000000000000000000b0a00000000000000000d30b009fc1d0b36c0000000000000000000000000000a34a8273d2280000000000000000f2000000e0bb0000000000000000407400000000000000000000000031b7f070000000000000000000000000000000000000000000006062000000000000000000000000000001290000e123b30571a700000000000000000000000002290000c38200000000000000 else 0x82e5a32b00000000000000000000000000000000000000000000000000007030f3e6000080cb71ea00000000000091a0d2bcf3a8000000005102000082ca00000000000000000000613c00000000524b0000f0090000000000000000426e00000000d238000000000000f3b6d12c0000b23e03fe0000525fe34400000000922600000000000071c1000000000000000000000000000000000000000062bd0000000000000000000092070000000000))))
def g63D10 (j : Nat) : Nat := 0x133ce489c0508d25339224dc0508f2533ce48dc0508924f39224dc0509324e482c0f2463920b04cd18e482c093463920b04cf1b04820d33ce24dc021d33893701423c84ce2703421933922701423484ce2703c218f3893701424c83ce37024218f3923701422483ce3704c21933ce48935008525339224240d1d339224240f1cf3923424091cf3923424131d33ce24d1424122533ce24d4021d33d224dc0508e2533d024d3800884cf41224d3800852934890b03ce1d33d048908e00d2534890b038d1d341224d08e00f24f48d0b04ce1d33d048d08e00924f48d0b03891cf41224d08e0132533c93703821d33d024d38508048a4cf24dc0508e4894cf41224d3800894cf48934240e2133d224d08e400261317a1922041f514a1621e61db9d11c69bc1b61aa1aa1aa19c99218497a16c96215494a0f013b12f12311710b0fc0f00e10d384b0c30b70a809c08d08107206605704b03a82b81c80f0003fea9fe54feaa7f153fea7fe53fea9ff14ffe87fe43fea1ff10ffea5fe52fea97f14bfe85fe42fea17f10bfe65fe32fe997f0cbfca3fc51ff20ff107fc63fc31ff10ff087fea1fe50fea87f143fe81fe40fea07f103fe61fe30fe987f0c3fe41fe20fe907f083fe21fc10
def g63H10 (j : Nat) : Nat := (if j<1 then 0x3186000000000000000000000000000000eb98c71ba9de00038de00000000000000d58000000000000000000000000000000000000000f406d5800000000000000000000000018fea2a4000000000000000000000881000000000000000000000333b5c0000000000000000000000000000000024ca000000026540000000000000000000000000003d5a00000001420000964000000014fbb17800000004497564000000247000000000002066000295ca6a80000000000000000000000000000000a5380000000000f34e075a2944af000000000000000003876000000060dd4b8851bc61000192a00011c4000000014e49ad000117f0000000562000000000000000000448800000000000000000000000003f000000000000000000000086a00000000000000c5200000000000f04c00000000000001147000000000025550000000b696c5a6412cd55588000f1f00000000000849000000000000000000d4ce11821cdd4a0000123865c51b0000181011c8cc000000000000000000000e2f800034980000000000000000000010ba000149c00000000001803e118000e050000000000000038600000000000000000000000000000000000000000000000000029c0004558000b684000000291200004b2000302000000000000000244400047700000000000000149686740002541943000000000000009221007f06c00000029bd00000380000000504586d225c000247f92c0000000f2c7c41000000000000000000000e44c00000018580000000b1e000000015100000000000000002d4000000000021a400000000000000000000000071380000000000000000000000000000000000000000005440000000000059c0000000f3d0000000000000035200003c2f000011a16fe0f7443400084f0564d2f0000620047dd14a5b0819c000907d80500000000000000000193400024c10240000000000000028ab00005a300000000000000000000092d000000004ee503fc830000000000000051340000000000b38800093b4000565000094325690000ddab27dc2c439400000010cf21dc000a4dbc2ba1300000003d0e0000000528800095ec93500000000000000000000012298ade00800000000005458000000382366b1538e5485a9c1234dc000000000000000000000409c00000014efc3b0000d290000b1ea92e00000003730000536e9d4000000006ec0000000000000000000000000002c32000290700000002164000000000085d4000170b5d50000000000000000000000001cf66072ce900000000000000d30c0000000000000000000000000003463f23a0daf1a04dd44c413e00005b2000281e00029a80a17d015111221305126001230112b2000152303251033110a0000200000130632000732034020250301310951a8300b else (if j<2 then 0xc09149d0002115f0d0000e3eb079259400000000008428000435000092240000000000000000000000000000000b6264a8000056700030cb00000000002580000000026e4000000000022cc000000000000000000000cb900000000000433e188000000000005340000000000000000000000001550000a3a00000000000000082d00000000000000c4a4000000000000000000000000d4c3cf50244000c408000e0a64850000000000100c8334000764fd5300000000002c4f000213d004800096c78500000000000000000000000003c4562801730000000f230000b4bc00000000000000000000000000000000000000000110f00000ae0000000000259a0003917000395bb38c0000000000857bca30064000000000000000000000000f3c40000003071000000000000000000000a690000000000000000000000da70000000f4fe8c006ce56f000000000004aa0003c72d038000a0f9cbb0000000000000000000003094000000000080a00000000000000000000000000000000e474000000000000008950000000b37c000a5a00000003c8700000000000000000000000000000002d49025000000000003108000000154c000000000035d90003996749400000000000000000000000000000000001c3c14a0dd832f400000025bc402105d00038935018cc6922c000000118300000000000000c0271c90000000b3ac000f2b24c2000019f00018a60001d1c0000000f26400053cc00000000000000000000000095d3c00f6bc0000000000000393b976cd6e000000000000000003d4200015d0000000006d944495a80000000000d72000000000002698000000347e0000000316c4c700000000000000005c0000001cd9000195d0000000000000000004e1000000000019b8923754153e79b580bad14000000000000000000000826000000034b00000000000000000000000000000000000000000000000074000000000000000000000000097a000000000000000000000255e87f000217600000002758000420800000000000000000000000000004e70003d8e00008c40000853b780000523c00000020650000000768800016f80000000d4b215000000000000000000e3e00000003084000000020ec00000025719028dd1f49c000d61096c000000000000000000000000000000000004738000000000000000000000000808459e00031c650aa506000000ba6ac0000000000000299234ea53700009090000000306000000011aef5170b700028e60000000000000000000000000000000000000024b60002d2123c0000f74e8c8f08a172000000000000000000000000000000000000000000b34400000000000002d00000281a000000015e0cff00000006628055000000005f4000266400000000000001830f12c0000 else 0x39c10000000521800000000000000000000000000000000000000b09800000000000000000000316b635c000940c00000039cd00000000000000239000051ac00000021d700019c50000000d58646f53a800000000000000000831400000000000000000000000000000000003932000000000000000000000d680000c34000000000000002cf200000000000000072800000030920000000b1eec10a73c57c00021d285b400022840000000000000000000c40001360c9b00000000002d77271c000000000000000000000000000000000000000000000b6165c3000116300d4000c0e641600000000000000a6ddce0862d1ba4774000000000000000000002440a53c0000001c3f000081500000000001d1e0000000a17c04ad15d4fdd0dbd0564ad4d600000000001d79800400000031b40002d400000000b348000000000000029820000000000000000000008324000b010000b0740000000000000000005f8d8f00000000000c6c0000000077d18d00000000000000000000011440001544000000157060f40000000000000089e00000000000000000000000000008464000f42c0008268000000352d01700000000000000000000000000003043000000080340000000000000000000000000000000357c0000003d8700000000000000000000000000004598000f644000072d0640000000000059800000000000000000000000000000003456000299b12fc0000000))
def g63D11 (j : Nat) : Nat := 0x1007f
def g63H11 (j : Nat) : Nat := 0x390200000000000000000000000066c0032681c000004b000000000000001e50000000000000000060e00000000000000000000000000000000000000000000000000000000008e49ac4083000606030a5c000000002bb90805a488a800516844000d40000000038ea9f0000000000054e00000000b11e28007310000024680071f42c000840000008a8000000000000044624400000001c080000003364800000f0200301800000000000ab0000000022d000a4c16000c4a00000000000000000000000000000081200254a9e000003d78000000000a81808
def g63L : Nat → Packing
  | 5 => (18,6,5,0,0,3,0,g63D5)
  | 6 => (123,5,5,0,0,9,0,g63D6)
  | 7 => (649,4,5,0,0,14,0,g63D7)
  | 8 => (1032,3,5,0,0,16,0,g63D8)
  | 9 => (481,2,5,0,0,15,0,g63D9)
  | 10 => (50,1,5,0,0,12,0,g63D10)
  | 11 => (1,0,5,0,0,0,0,g63D11)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 3 115 1 10 5 1 g63H6
  | 7 => lookupWord 24 253 5 12 7 1 g63H7
  | 8 => lookupWord 129 1305 6 15 10 1 g63H8
  | 9 => lookupWord 206 4135 4 16 11 1 g63H9
  | 10 => lookupWord 96 1450 4 14 9 1 g63H10
  | 11 => lookupWord 10 157 3 11 6 1 g63H11
  | _ => fun _ => none
def g63 : Forest := ⟨63,11,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 18=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 18=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 8=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_8 : block g63 6 8 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_56 : block g63 6 56 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_104 : block g63 6 104 19=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 123=true := (@block_merge g63 6 0 56 67 (@block_merge g63 6 0 8 48 g63P6_0 g63P6_8) (@block_merge g63 6 56 48 19 g63P6_56 g63P6_104))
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
theorem g63P7_147 : block g63 7 147 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_195 : block g63 7 195 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_243 : block g63 7 243 21=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_264 : block g63 7 264 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_312 : block g63 7 312 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_360 : block g63 7 360 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_408 : block g63 7 408 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_456 : block g63 7 456 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_504 : block g63 7 504 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_552 : block g63 7 552 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_600 : block g63 7 600 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_648 : block g63 7 648 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 649=true := (@block_merge g63 7 0 312 337 (@block_merge g63 7 0 147 165 (@block_merge g63 7 0 51 96 (@block_merge g63 7 0 3 48 g63P7_0 g63P7_3) (@block_merge g63 7 51 48 48 g63P7_51 g63P7_99)) (@block_merge g63 7 147 96 69 (@block_merge g63 7 147 48 48 g63P7_147 g63P7_195) (@block_merge g63 7 243 21 48 g63P7_243 g63P7_264))) (@block_merge g63 7 312 192 145 (@block_merge g63 7 312 96 96 (@block_merge g63 7 312 48 48 g63P7_312 g63P7_360) (@block_merge g63 7 408 48 48 g63P7_408 g63P7_456)) (@block_merge g63 7 504 96 49 (@block_merge g63 7 504 48 48 g63P7_504 g63P7_552) (@block_merge g63 7 600 48 1 g63P7_600 g63P7_648))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_48 : block g63 8 48 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_96 : block g63 8 96 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_144 : block g63 8 144 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_192 : block g63 8 192 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_240 : block g63 8 240 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_288 : block g63 8 288 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_336 : block g63 8 336 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_384 : block g63 8 384 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_432 : block g63 8 432 13=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_445 : block g63 8 445 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_493 : block g63 8 493 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_541 : block g63 8 541 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_589 : block g63 8 589 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_637 : block g63 8 637 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_685 : block g63 8 685 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_733 : block g63 8 733 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_781 : block g63 8 781 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_829 : block g63 8 829 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_877 : block g63 8 877 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_925 : block g63 8 925 28=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_953 : block g63 8 953 48=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1001 : block g63 8 1001 31=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 1032=true := (@block_merge g63 8 0 493 539 (@block_merge g63 8 0 240 253 (@block_merge g63 8 0 96 144 (@block_merge g63 8 0 48 48 g63P8_0 g63P8_48) (@block_merge g63 8 96 48 96 g63P8_96 (@block_merge g63 8 144 48 48 g63P8_144 g63P8_192))) (@block_merge g63 8 240 144 109 (@block_merge g63 8 240 48 96 g63P8_240 (@block_merge g63 8 288 48 48 g63P8_288 g63P8_336)) (@block_merge g63 8 384 48 61 g63P8_384 (@block_merge g63 8 432 13 48 g63P8_432 g63P8_445)))) (@block_merge g63 8 493 288 251 (@block_merge g63 8 493 144 144 (@block_merge g63 8 493 48 96 g63P8_493 (@block_merge g63 8 541 48 48 g63P8_541 g63P8_589)) (@block_merge g63 8 637 48 96 g63P8_637 (@block_merge g63 8 685 48 48 g63P8_685 g63P8_733))) (@block_merge g63 8 781 144 107 (@block_merge g63 8 781 48 96 g63P8_781 (@block_merge g63 8 829 48 48 g63P8_829 g63P8_877)) (@block_merge g63 8 925 28 79 g63P8_925 (@block_merge g63 8 953 48 31 g63P8_953 g63P8_1001)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 12=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_12 : block g63 9 12 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_60 : block g63 9 60 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_108 : block g63 9 108 19=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_127 : block g63 9 127 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_175 : block g63 9 175 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_223 : block g63 9 223 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_271 : block g63 9 271 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_319 : block g63 9 319 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_367 : block g63 9 367 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_415 : block g63 9 415 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_463 : block g63 9 463 18=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 481=true := (@block_merge g63 9 0 223 258 (@block_merge g63 9 0 108 115 (@block_merge g63 9 0 12 96 g63P9_0 (@block_merge g63 9 12 48 48 g63P9_12 g63P9_60)) (@block_merge g63 9 108 19 96 g63P9_108 (@block_merge g63 9 127 48 48 g63P9_127 g63P9_175))) (@block_merge g63 9 223 144 114 (@block_merge g63 9 223 48 96 g63P9_223 (@block_merge g63 9 271 48 48 g63P9_271 g63P9_319)) (@block_merge g63 9 367 48 66 g63P9_367 (@block_merge g63 9 415 48 18 g63P9_415 g63P9_463))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_0 : block g63 10 0 48=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_48 : block g63 10 48 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B10 : block g63 10 0 50=true := (@block_merge g63 10 0 48 2 g63P10_0 g63P10_48)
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

def flatValue (x : Fin 6 → Bool) : Bool := Nat.testBit (4008241376 * 2 ^ 32 + 3938502784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem flat_correct : ∀ x : Fin 6 → Bool, sixEdge x = flatValue x := by decide +kernel

def monoWitness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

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

end PEqualNP.Outside.L_meta_89227

open PEqualNP.Outside.L_meta_89227 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_89227 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241376 * 2 ^ 32 + 3938502784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241376 * 2 ^ 32 + 3938502784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
