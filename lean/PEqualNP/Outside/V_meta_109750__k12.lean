import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109750__k12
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
def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
theorem frc_eq {α : Type} (z : Nat) (k : Nat → α) : frc z k = k z := by cases z <;> rfl
def fL {α : Type} : List Nat → (List Nat → α) → α
  | [],k => k []
  | x::l,k => frc x fun x => fL l fun l => k (x::l)
theorem fL_eq {α : Type} (l : List Nat) (k : List Nat → α) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fL,frc_eq,ih]
def lane : List Nat → Nat
  | [] => 0
  | s::l => Nat.add (2^s) (Nat.mul (2^256) (lane l))
abbrev PK := List (Nat × Nat) × Nat
def kOf (p : PK) : Nat × Nat × Nat := (lane (p.1.map Prod.fst),lane (p.1.map Prod.snd),p.2)
def pk (u : Bool) (K : Nat × Nat × Nat) (v : Nat) : Nat :=
  bif u then Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.mul v K.2.1))
  else Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.land (Nat.mul v K.1) (Nat.mul v K.2.1)))
def pkr (u : Bool) (K : Nat × Nat × Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.lor (pk u K v) (pkr u K l)
def pkKill (u : Bool) (K : Nat × Nat × Nat) (r a b z : Nat) (ka kb : Bool) : Bool :=
  !(Nat.beq (Nat.land r (Nat.lor (pk u K z) (Nat.lor (bif ka then pk u K a else 0) (bif kb then pk u K b else 0)))) r)
def pkOK (T : Nat) (p : PK) : Bool :=
  p.1.all (fun q => Nat.ble q.1 128 && Nat.ble q.2 128) &&
  Nat.beq (Nat.land p.2 (Nat.land (Nat.mul full (kOf p).2.1) (Nat.xor (Nat.mul T (kOf p).1) (Nat.land (Nat.mul T (kOf p).1) (Nat.mul T (kOf p).2.1))))) p.2
theorem mul_pow_bit (v s x : Nat) : (Nat.mul v (2^s)).testBit x = (decide (s ≤ x) && v.testBit (x-s)) := by
  change (v * 2^s).testBit x = _
  rw [← Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
theorem lane_bit (l : List Nat) (hl : ∀ s ∈ l, s ≤ 128) (v : Nat) (hv : v < 2^128) (i x : Nat) (hx : x < 256) :
    (Nat.mul v (lane l)).testBit (256*i+x) = (match l[i]? with | some s => (Nat.mul v (2^s)).testBit x | none => false) := by
  induction l generalizing i with
  | nil =>
    change (v * 0).testBit _ = _
    simp
  | cons s l ih =>
    have e : Nat.mul v (lane (s::l)) = 2^256 * (Nat.mul v (lane l)) + Nat.mul v (2^s) := by
      change v * (2^s + 2^256 * lane l) = 2^256 * (v * lane l) + v * 2^s
      ring
    have lt : Nat.mul v (2^s) < 2^256 := by
      change v * 2^s < 2^256
      have h1 : 2^s ≤ 2^128 := Nat.pow_le_pow_right (by omega) (hl s (by simp))
      calc v * 2^s ≤ v * 2^128 := Nat.mul_le_mul_left _ h1
        _ < 2^128 * 2^128 := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos 128)
        _ = 2^256 := by rw [← pow_add]
    rw [e,Nat.testBit_two_pow_mul_add _ lt]
    cases i with
    | zero =>
      rw [if_pos (by omega)]
      simp
    | succ i =>
      rw [if_neg (by omega),show 256 * (i+1) + x - 256 = 256 * i + x by omega,
        ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)),List.getElem?_cons_succ]
theorem full_bit (x : Nat) : full.testBit x = decide (x < 128) := by
  rw [show full = 2^128 - 1 from rfl,Nat.testBit_two_pow_sub_one]
theorem pk_pair {T : Nat} {p : PK} (ltT : T < 2^128) (hT : pkOK T p = true) (j : Nat) (hj : p.2.testBit j = true) :
    ∃ q : Nat × Nat, sepOK T q = true ∧ ∀ (u : Bool) (v : Nat), v < 2^128 → (pk u (kOf p) v).testBit j = !(same u q v) := by
  simp only [pkOK,Bool.and_eq_true] at hT
  obtain ⟨hall,hm⟩ := hT
  have hm := Nat.eq_of_beq_eq_true hm
  have hle : ∀ q ∈ p.1, q.1 ≤ 128 ∧ q.2 ≤ 128 := by
    intro q hq
    have := List.all_eq_true.mp hall q hq
    simp only [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1,Nat.le_of_ble_eq_true this.2⟩
  have h1 : ∀ s ∈ p.1.map Prod.fst, s ≤ 128 := by
    intro s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    exact (hle q hq).1
  have h2 : ∀ s ∈ p.1.map Prod.snd, s ≤ 128 := by
    intro s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    exact (hle q hq).2
  have hb := hj
  rw [← hm,tb_land,tb_land,tb_xor,tb_land,Bool.and_eq_true,Bool.and_eq_true] at hb
  obtain ⟨_,hf,ht⟩ := hb
  have ej : j = 256 * (j/256) + j%256 := by omega
  have hx : j % 256 < 256 := Nat.mod_lt _ (by omega)
  generalize j / 256 = i at ej
  generalize j % 256 = x at ej hx
  subst ej
  have fl : full < 2^128 := by rw [show full = 2^128 - 1 from rfl]; omega
  change (Nat.mul full (lane (p.1.map Prod.snd))).testBit (256*i+x) = true at hf
  change ((Nat.mul T (lane (p.1.map Prod.fst))).testBit (256*i+x) ^^ ((Nat.mul T (lane (p.1.map Prod.fst))).testBit (256*i+x) &&
    (Nat.mul T (lane (p.1.map Prod.snd))).testBit (256*i+x))) = true at ht
  rw [lane_bit _ h2 _ fl _ _ hx,List.getElem?_map] at hf
  rw [lane_bit _ h1 _ ltT _ _ hx,lane_bit _ h2 _ ltT _ _ hx,List.getElem?_map,List.getElem?_map] at ht
  cases hq : p.1[i]? with
  | none =>
    rw [hq] at hf
    exact Bool.noConfusion hf
  | some q =>
    rw [hq] at hf ht
    simp only [Option.map_some,mul_pow_bit,full_bit,Bool.and_eq_true,decide_eq_true_eq] at hf
    obtain ⟨g1,g2⟩ := hf
    simp only [Option.map_some,mul_pow_bit,g1,decide_true,Bool.true_and] at ht
    have g3 : q.1 ≤ x := by
      by_contra hn
      simp [hn] at ht
    simp only [g3,decide_true,Bool.true_and] at ht
    have t1 : T.testBit (x-q.1) = true := by
      cases h : T.testBit (x-q.1)
      · rw [h] at ht; simp at ht
      · rfl
    have t2 : T.testBit (x-q.2) = false := by
      cases h : T.testBit (x-q.2)
      · rfl
      · rw [t1,h] at ht; simp at ht
    have x1 : x - q.1 < 128 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ltT (Nat.pow_le_pow_right (n:=2) (by omega) (Nat.le_of_not_lt hge)))
      rw [this] at t1
      exact Bool.noConfusion t1
    refine ⟨(x-q.1,x-q.2),?_,?_⟩
    · simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true']
      exact ⟨⟨⟨x1,g2⟩,t1⟩,t2⟩
    · intro u v hv
      have eR : (Nat.mul v (lane (p.1.map Prod.fst))).testBit (256*i+x) = v.testBit (x-q.1) := by
        rw [lane_bit _ h1 _ hv _ _ hx,List.getElem?_map,hq]
        simp only [Option.map_some,mul_pow_bit,g3,decide_true,Bool.true_and]
      have eS : (Nat.mul v (lane (p.1.map Prod.snd))).testBit (256*i+x) = v.testBit (x-q.2) := by
        rw [lane_bit _ h2 _ hv _ _ hx,List.getElem?_map,hq]
        simp only [Option.map_some,mul_pow_bit,g1,decide_true,Bool.true_and]
      cases u
      · change (Nat.land p.2 (Nat.xor (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.land (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.mul v (lane (p.1.map Prod.snd)))))).testBit _ = _
        rw [tb_land,tb_xor,tb_land,eR,eS,hj]
        simp only [same,cond_false]
        cases v.testBit (x-q.1) <;> cases v.testBit (x-q.2) <;> rfl
      · change (Nat.land p.2 (Nat.xor (Nat.mul v (lane (p.1.map Prod.fst))) (Nat.mul v (lane (p.1.map Prod.snd))))).testBit _ = _
        rw [tb_land,tb_xor,eR,eS,hj]
        simp only [same,cond_true]
        cases v.testBit (x-q.1) <;> cases v.testBit (x-q.2) <;> rfl
theorem pkr_bit (u : Bool) (K : Nat × Nat × Nat) (l : List Nat) (j : Nat) (h : (pkr u K l).testBit j = false) :
    ∀ v ∈ l, (pk u K v).testBit j = false := by
  induction l with
  | nil => intro v hv; cases hv
  | cons w l ih =>
    change (Nat.lor (pk u K w) (pkr u K l)).testBit j = false at h
    rw [tb_lor,Bool.or_eq_false_iff] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact ih h.2 v hv
theorem pk_sound {u T k rest a b o ka kb} {p : PK} (ltT : T < 2^128) (hT : pkOK T p = true)
    (hr : ∀ v ∈ rest, v < 2^128) (ha : a < 2^128) (hb : b < 2^128) (hz : nb o a b < 2^128)
    (h : pkKill u (kOf p) (Nat.xor p.2 (Nat.land p.2 (pkr u (kOf p) rest))) a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  generalize hR : Nat.xor p.2 (Nat.land p.2 (pkr u (kOf p) rest)) = r at h
  simp only [pkKill,Bool.not_eq_true'] at h
  have ex : ∃ j, r.testBit j = true ∧ (Nat.lor (pk u (kOf p) (nb o a b))
      (Nat.lor (bif ka then pk u (kOf p) a else 0) (bif kb then pk u (kOf p) b else 0))).testBit j = false := by
    by_contra hne
    push Not at hne
    have eq : Nat.land r (Nat.lor (pk u (kOf p) (nb o a b))
      (Nat.lor (bif ka then pk u (kOf p) a else 0) (bif kb then pk u (kOf p) b else 0))) = r := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [tb_land]
      cases hx : r.testBit x
      · rfl
      · have := hne x hx
        rw [Bool.ne_false_iff] at this
        rw [this]
        rfl
    rw [eq,Nat.beq_refl] at h
    exact Bool.noConfusion h
  obtain ⟨j,hj,hc⟩ := ex
  rw [← hR,tb_xor,tb_land] at hj
  have m1 : p.2.testBit j = true := by
    cases h1 : p.2.testBit j
    · rw [h1] at hj; simp at hj
    · rfl
  have m2 : (pkr u (kOf p) rest).testBit j = false := by
    cases h2 : (pkr u (kOf p) rest).testBit j
    · rfl
    · rw [m1,h2] at hj; simp at hj
  obtain ⟨q,hq,hp⟩ := pk_pair ltT hT j m1
  have sm : ∀ v, v < 2^128 → (pk u (kOf p) v).testBit j = false → same u q v = true := by
    intro v hv hf
    rw [hp u v hv] at hf
    simpa using hf
  rw [tb_lor,tb_lor,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at hc
  obtain ⟨c2,c3,c4⟩ := hc
  apply sep_sound hq
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟨sm _ hz c2,?_⟩,?_⟩,List.all_eq_true.mpr fun v hv => sm v (hr v hv) (pkr_bit u _ rest j m2 v hv)⟩
  · cases ka
    · exact Or.inl rfl
    · exact Or.inr (sm _ ha c3)
  · cases kb
    · exact Or.inl rfl
    · exact Or.inr (sm _ hb c4)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × PK
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : PK := t.2.2.2
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x (Nat.mul ih 1000003)) l
def srch (key : Nat) (kd : List Nat) : List (Nat × List (List Nat)) → Bool
  | [] => false
  | q::l => bif Nat.ble key q.1 then q.2.any (beqL kd) else srch key kd l
theorem srch_ok {key : Nat} {kd : List Nat} {l : List (Nat × List (List Nat))} (h : srch key kd l = true) :
    ∃ q ∈ l, kd ∈ q.2 := by
  induction l with
  | nil => exact Bool.noConfusion h
  | cons q l ih =>
    unfold srch at h
    cases hb : Nat.ble key q.1
    · rw [hb,cond_false] at h
      obtain ⟨r,hr,hk⟩ := ih h
      exact ⟨r,List.mem_cons_of_mem _ hr,hk⟩
    · rw [hb,cond_true] at h
      obtain ⟨s,hs,e⟩ := List.any_eq_true.mp h
      refine ⟨q,by simp,?_⟩
      rw [beqL_ok e]
      exact hs
def mkNK : Nat → List (List Nat) → List (Nat × List (List Nat))
  | 0,_ => []
  | _+1,[] => []
  | f+1,x::l => (keyOf (((x::l).take 24).getLastD []),(x::l).take 24) :: mkNK f ((x::l).drop 24)
theorem mkNK_mem {f : Nat} {l : List (List Nat)} {q : Nat × List (List Nat)} {s : List Nat} (hq : q ∈ mkNK f l) (hs : s ∈ q.2) : s ∈ l := by
  induction f generalizing l with
  | zero => cases hq
  | succ f ih =>
    cases l with
    | nil => cases hq
    | cons x l =>
      unfold mkNK at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_of_mem_take hs
      · exact List.mem_of_mem_drop (ih hq)
def hintOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 228 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 233 then (match t.seps[i-228]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 261 then (match t.kws[i-233]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else srch (keyOf (kidN rest a b z ka kb)) (kidN rest a b z ka kb) next
def cut2 (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  keepB u q.1.1 q.1.2.2.2 ka a && keepB u q.1.1 q.1.2.2.2 kb b &&
  (bif av u q.1.1 q.1.2.2.2 z then
    Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b))))
  else av u q.1.1 q.1.2.2.2 a && av u q.1.1 q.1.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b)))))
def sep2 (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b)
def fH (u : Bool) (t : Tabs) (rest : List Nat) : List Nat → (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool
  | [],c => c [] [] []
  | i::l,c => bif Nat.blt i 228 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 233 then (match t.seps[i-228]? with
      | some q => bif rest.all (same u q) then fH u t rest l fun x y z => c x (q::y) z else fH u t rest l c
      | none => fH u t rest l c)
    else fH u t rest l fun x y z => c x y (i::z)
theorem fH_ok {u : Bool} {t : Tabs} {rest : List Nat} {l : List Nat} {c} (h : fH u t rest l c = true) :
    ∃ x y z, c x y z = true ∧ (∀ q ∈ x, q.1 ∈ t.cuts ∧ rest.all (av u q.1.1 q.1.2.2.2) = true ∧ q.2 = sumc q.1.1 rest) ∧
      (∀ q ∈ y, q ∈ t.seps ∧ rest.all (same u q) = true) := by
  induction l generalizing c with
  | nil => exact ⟨[],[],[],h,by simp,by simp⟩
  | cons i l ih =>
    unfold fH at h
    cases h1 : Nat.blt i 228
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 233
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-228]? with
        | none => rw [hg] at h; exact ih h
        | some q =>
          rw [hg] at h
          cases hr : rest.all (same u q)
          · simp only [hr,cond_false] at h; exact ih h
          · simp only [hr,cond_true] at h
            obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
            refine ⟨x,q::y,z,g1,g2,?_⟩
            intro r hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact ⟨List.mem_of_getElem? hg,hr⟩
            · exact g3 r hr'
    · rw [h1,cond_true] at h
      cases hg : t.cuts[i]? with
      | none => rw [hg] at h; exact ih h
      | some q =>
        rw [hg] at h
        cases hr : rest.all (av u q.1 q.2.2.2)
        · simp only [hr,cond_false] at h; exact ih h
        · simp only [hr,cond_true,frc_eq] at h
          obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
          refine ⟨(q,sumc q.1 rest)::x,y,z,g1,?_,g3⟩
          intro r hr'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨List.mem_of_getElem? hg,hr,rfl⟩
          · exact g2 r hr'
def kidOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (K : Nat × Nat × Nat) (r : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  pkKill u K r a b z kk.1 kk.2 || y.any (sep2 u a b z kk.1 kk.2) || x.any (cut2 u k a b z kk.1 kk.2) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest =>
  frc (Nat.xor (kOf t.perms).2.2 (Nat.land (kOf t.perms).2.2 (pkr u (kOf t.perms) rest))) fun r => fH u t rest hints fun x y h =>
  (opsOf u).all fun o => frc (nb o a b) fun z =>
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t rest (kOf t.perms) r x y h a b z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ pkOK T t.perms = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : pkOK T t.perms = true := h.2.2.2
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
    (hn : ∀ q ∈ next, ∀ s ∈ q.2, Impossible u (W T) k (s.map W).toFinset)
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
  obtain ⟨x0,hx0⟩ := allZip_ok hz p hp
  simp only [pairOK,frc_eq,fL_eq] at hx0
  obtain ⟨cx,cy,x,hx,hcx,hcy⟩ := fH_ok hx0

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
    rcases hk with (((hk | hk) | hk) | hk) | hk
    rotate_left
    · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
      have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
      have l3 : nb o p.1 p.2.1 < 2^128 := by
        have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
        unfold nb
        cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
          first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
      exact pk_sound b.lt ht.p (fun v hv => lt v ((pm v).mpr (Or.inr (Or.inr hv)))) l1 l2 l3 hk
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2⟩ := hcy q hq
      refine sep_sound (List.all_eq_true.mp ht.s q g1) ?_
      simp only [sepEval,Bool.and_eq_true]
      simp only [sep2,Bool.and_eq_true] at ha
      exact ⟨ha,g2⟩
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2,g3⟩ := hcx q hq
      refine cut_sound (ht.c q.1 g1) (opk ho4) nk ?_
      unfold cut2 at ha
      unfold cutEval
      rw [g2,Bool.true_and,←g3]
      exact ha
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
      cases h1 : Nat.blt i 228
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 233
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 261
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-233]? with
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
          cases hg : t.seps[i-228]? with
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

def bo (a b : Bool) : Bool := Bool.rec b true a
def bn (a b : Bool) : Bool := Bool.rec false b a
def bi {α : Type} (c : Bool) (a b : α) : α := Bool.rec b a c
theorem bo_eq (a b : Bool) : bo a b = (a || b) := by cases a <;> rfl
theorem bn_eq (a b : Bool) : bn a b = (a && b) := by cases a <;> rfl
theorem bi_eq {α : Type} (c : Bool) (a b : α) : bi c a b = bif c then a else b := by cases c <;> rfl
def anyF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec false (fun x _ ih => Bool.rec ih true (p x)) l
def allF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun x _ ih => Bool.rec false ih (p x)) l
theorem anyF_eq {α : Type} (p : α → Bool) (l : List α) : anyF p l = l.any p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (anyF p l) true (p x) : Bool) = _
    rw [ih,List.any_cons]
    cases p x <;> rfl
theorem allF_eq {α : Type} (p : α → Bool) (l : List α) : allF p l = l.all p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec false (allF p l) (p x) : Bool) = _
    rw [ih,List.all_cons]
    cases p x <;> rfl
def tb (v p : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight v p)) 1
theorem tb_eq (v p : Nat) : tb v p = v.testBit p := by
  change Nat.beq (1 &&& (v >>> p)) 1 = (1 &&& (v >>> p) != 0)
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (v >>> p) with h | h <;> rw [h] <;> rfl
def sameF (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bi u (Bool.rec (Bool.rec true false (tb v p.2)) (tb v p.2) (tb v p.1)) (Bool.rec true (tb v p.2) (tb v p.1))
theorem sameF_eq : sameF = same := by
  funext u p v
  simp only [sameF,same,tb_eq,bi_eq]
  cases u <;> cases v.testBit p.1 <;> cases v.testBit p.2 <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  frc (Nat.land v d) fun m => bo (Nat.beq m 0) (bo (Nat.beq m d)
    (anyF (fun x => bo (Nat.beq x m) (bn u (Nat.beq x (Nat.xor d m)))) P))
theorem avF_eq : avF = av := by
  funext u d P v
  simp only [avF,av,frc_eq,bo_eq,bn_eq,anyF_eq,Bool.or_assoc]
def cnF (d v : Nat) : Nat := frc (Nat.land v d) fun m => bi (bo (Nat.beq m 0) (Nat.beq m d)) 1 0
theorem cnF_eq : cnF = cn := by
  funext d v
  simp only [cnF,cn,frc_eq,bo_eq,bi_eq]
def sumcF (d : Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.add (cnF d v) ih) l
theorem sumcF_eq : sumcF = sumc := by
  funext d l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.add (cnF d v) (sumcF d l) = Nat.add (cn d v) (sumc d l)
    rw [ih,cnF_eq]
def pkF (u : Bool) (K : Nat × Nat × Nat) (v : Nat) : Nat :=
  bi u (Nat.land K.2.2 (Nat.xor (Nat.mul v K.1) (Nat.mul v K.2.1)))
    (frc (Nat.mul v K.1) fun m => Nat.land K.2.2 (Nat.xor m (Nat.land m (Nat.mul v K.2.1))))
theorem pkF_eq : pkF = pk := by
  funext u K v
  simp only [pkF,pk,bi_eq,frc_eq]
def pkrF (u : Bool) (K : Nat × Nat × Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.lor (pkF u K v) ih) l
theorem pkrF_eq : pkrF = pkr := by
  funext u K l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.lor (pkF u K v) (pkrF u K l) = Nat.lor (pk u K v) (pkr u K l)
    rw [ih,pkF_eq]
def pkKillF (r pa pb pz : Nat) (ka kb : Bool) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land r (Nat.lor pz (Nat.lor (bi ka pa 0) (bi kb pb 0)))) r)
theorem pkKillF_eq (u : Bool) (K : Nat × Nat × Nat) (r a b z : Nat) (ka kb : Bool) :
    pkKillF r (pk u K a) (pk u K b) (pk u K z) ka kb = pkKill u K r a b z ka kb := by
  simp only [pkKillF,pkKill,bi_eq]
  cases Nat.beq (Nat.land r (Nat.lor (pk u K z) (Nat.lor (bif ka then pk u K a else 0) (bif kb then pk u K b else 0)))) r <;> rfl
def cut2F (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  bn (bi ka (avF u q.1.1 q.1.2.2.2 a) true) (bn (bi kb (avF u q.1.1 q.1.2.2.2 b) true)
  (bi (avF u q.1.1 q.1.2.2.2 z)
    (Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))
    (bn (avF u q.1.1 q.1.2.2.2 a) (bn (avF u q.1.1 q.1.2.2.2 b)
    (Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))))))
theorem cut2F_eq : cut2F = cut2 := by
  funext u k a b z ka kb q
  simp only [cut2F,cut2,keepB,keepC,bn_eq,bi_eq,avF_eq,cnF_eq,Bool.and_assoc]
def sep2F (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  bn (sameF u p z) (bn (bi ka (sameF u p a) true) (bi kb (sameF u p b) true))
theorem sep2F_eq : sep2F = sep2 := by
  funext u a b z ka kb p
  simp only [sep2F,sep2,bn_eq,bi_eq,sameF_eq]
  cases ka <;> cases kb <;> simp [Bool.and_assoc]
def atF {α β : Type} (l : List α) (n : β) (s : α → β) : Nat → β :=
  List.rec (motive := fun _ => Nat → β) (fun _ => n) (fun x _ ih i => Bool.rec (ih (Nat.pred i)) (s x) (Nat.beq i 0)) l
theorem atF_eq {α β : Type} (l : List α) (n : β) (s : α → β) (i : Nat) :
    atF l n s i = match l[i]? with | some c => s c | none => n := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (atF l n s (Nat.pred i)) (s x) (Nat.beq i 0) : β) = _
    cases i with
    | zero => rfl
    | succ i =>
      change atF l n s i = _
      rw [ih,List.getElem?_cons_succ]
def fHF (u : Bool) (t : Tabs) (rest : List Nat) (l : List Nat) :
    (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool) (fun c => c [] [] [])
    (fun i _ ih c => bi (Nat.blt i 228)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 233)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 228))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 228)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 233)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 228))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 228 = i - 228 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-228]? <;> rfl
def withKey (l : List Nat) : Nat × List Nat := (keyOf l,l)
theorem key_any (kd : List Nat) (next : List (List Nat)) :
    (next.map withKey).any (fun q => Nat.beq q.1 (keyOf kd) && beqL kd q.2) = next.any (beqL kd) := by
  induction next with
  | nil => rfl
  | cons l next ih =>
    rw [List.map_cons,List.any_cons,List.any_cons,ih]
    congr 1
    change (Nat.beq (keyOf l) (keyOf kd) && beqL kd l) = beqL kd l
    cases h : beqL kd l
    · simp
    · rw [beqL_ok h,Nat.beq_refl]
      rfl
abbrev NKF := List (Nat × List (Nat × List Nat))
def toF (next : List (Nat × List (List Nat))) : NKF := next.map fun q => (q.1,q.2.map withKey)
def srchF (key : Nat) (kd : List Nat) (l : NKF) : Bool :=
  List.rec false (fun q _ ih => bi (Nat.ble key q.1) (anyF (fun q => bn (Nat.beq q.1 key) (beqL kd q.2)) q.2) ih) l
theorem srchF_eq (kd : List Nat) (next : List (Nat × List (List Nat))) : srchF (keyOf kd) kd (toF next) = srch (keyOf kd) kd next := by
  induction next with
  | nil => rfl
  | cons q next ih =>
    change bi (Nat.ble (keyOf kd) q.1) (anyF (fun q => bn (Nat.beq q.1 (keyOf kd)) (beqL kd q.2)) (q.2.map withKey)) (srchF (keyOf kd) kd (toF next)) = _
    simp only [bi_eq,anyF_eq,bn_eq,key_any,ih]
    rfl
def hintF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bi (Nat.blt i 261) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 261
  · have g : ¬ i < 261 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 228 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 233 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    unfold hintOK
    rw [h1,h2,h]
    simp only [cond_false,fL_eq,frc_eq,srchF_eq]
  · unfold hintOK
    rw [h]
    simp only [cond_true]
def kidF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (rest : List Nat) (rl : Nat) (r pa pb pz : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  bo (Nat.blt k (Nat.add (Nat.add rl (Nat.add (bl kk.1) (bl kk.2))) 0))
  (bo (pkKillF r pa pb pz kk.1 kk.2) (bo (anyF (sep2F u a b z kk.1 kk.2) y) (bo (anyF (cut2F u k a b z kk.1 kk.2) x)
  (anyF (hintF u k nk t rest a b z kk.1 kk.2) hints))))
def pairF (u : Bool) (k : Nat) (nk : NKF) (t : Tabs) (K : Nat × Nat × Nat) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => frc rest.length fun rl =>
  frc (Nat.xor K.2.2 (Nat.land K.2.2 (pkrF u K rest))) fun r => frc (pkF u K a) fun pa => frc (pkF u K b) fun pb => fHF u t rest hints fun x y h =>
  allF (fun o => frc (nb o a b) fun z =>
    bo (anyF (fun x => Nat.beq x z) s) (bo (Nat.beq z 0) (bo (Nat.beq z full)
      (frc (pkF u K z) fun pz => allF (kidF u k nk t rest rl r pa pb pz x y h a b z) keeps)))) (opsOf u)
theorem kidF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (K : Nat × Nat × Nat) (r : Nat)
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat) (a b z : Nat) :
    kidF u k (toF next) t rest rest.length r (pk u K a) (pk u K b) (pk u K z) x y hints a b z = kidOK u k next t rest K r x y hints a b z := by
  funext kk
  have e : hintF u k (toF next) t rest a b z kk.1 kk.2 = hintOK u k next t rest a b z kk.1 kk.2 := by
    funext i
    exact hintF_eq u k next t rest a b z kk.1 kk.2 i
  simp only [kidF,kidOK,bo_eq,anyF_eq,pkKillF_eq,sep2F_eq,cut2F_eq,e,Bool.or_assoc]
theorem pairF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) :
    pairF u k (toF next) t (kOf t.perms) s p hints = pairOK u k next t s p hints := by
  simp only [pairF,pairOK,frc_eq,fL_eq,fHF_eq,allF_eq,anyF_eq,bo_eq,pkF_eq,pkrF_eq,kidF_eq,mem1,Bool.or_assoc]
def fC {α : Type} : List CutV → (List CutV → α) → α
  | [],k => k []
  | c::l,k => frc c.1 fun d => frc c.2.1 fun L => frc c.2.2.1 fun p => fL c.2.2.2 fun P => fC l fun l => k ((d,L,p,P)::l)
theorem fC_eq {α : Type} (l : List CutV) (k : List CutV → α) : fC l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fC,frc_eq,fL_eq,ih]
def fN1 {α : Type} : List (List Nat) → (List (Nat × List Nat) → α) → α
  | [],k => k []
  | l::ls,k => fL l fun l => frc (keyOf l) fun q => fN1 ls fun r => k ((q,l)::r)
theorem fN1_eq {α : Type} (l : List (List Nat)) (k : List (Nat × List Nat) → α) : fN1 l k = k (l.map withKey) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fN1,fL_eq,frc_eq,ih,List.map_cons,withKey]
def fN {α : Type} : List (Nat × List (List Nat)) → (NKF → α) → α
  | [],k => k []
  | q::l,k => frc q.1 fun b => fN1 q.2 fun s => fN l fun r => k ((b,s)::r)
theorem fN_eq {α : Type} (l : List (Nat × List (List Nat))) (k : NKF → α) : fN l k = k (toF l) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    simp only [fN,fN1_eq,frc_eq,ih]
    rfl
def stF (u : Bool) (T : Nat) (t : Tabs) (K : Nat × Nat × Nat) (k : Nat) (nk : NKF) (st : StD) : Bool :=
  fL st.1 fun s => asc s && !(mem1 T s) && allZip (pairF u k nk t K s) (pairs s) st.2
def levelF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (Nat × List (List Nat))) (D : List StD) : Bool :=
  fC t.cuts fun c => fN next fun nk => frc (kOf t.perms).1 fun kr => frc (kOf t.perms).2.1 fun ks => frc t.perms.2 fun km =>
    allF (stF u T (c,t.2) (kr,ks,km) k nk) D
theorem levelF_ok {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (Nat × List (List Nat))} {D : List StD}
    (h : levelF u T t k next D = true) : levelOK u T t k next D = true := by
  have e : ∀ s : List Nat, pairF u k (toF next) t (kOf t.perms) s = pairOK u k next t s := by
    intro s
    funext p hints
    exact pairF_eq u k next t s p hints
  have e2 : stF u T t (kOf t.perms) k (toF next) = stOK u T t k next := by
    funext st
    simp only [stF,stOK,fL_eq,e]
  simp only [levelF,fC_eq,fN_eq,frc_eq,allF_eq] at h
  change D.all (stF u T t (kOf t.perms) k (toF next)) = true at h
  rw [e2] at h
  exact h
theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (mkNK 900 (D'.map Prod.fst)) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro r hr s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (mkNK_mem hr hs)
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (Nat × List (List Nat))} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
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


def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def oA (a b : Nat) : Nat := Nat.land a b
def oO (a b : Nat) : Nat := Nat.lor a b
def oD (a b : Nat) : Nat := Nat.xor a (Nat.land a b)
abbrev lv (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (E D : List StD) (i : Nat) : Prop :=
  levelOK u T t k (mkNK 900 (E.map Prod.fst)) ((D.drop (i*24)).take 24) = true
theorem lF {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {E D : List StD} {i : Nat}
    (h : levelF u T t k (mkNK 900 (E.map Prod.fst)) ((D.drop (i*24)).take 24) = true) : lv u T t k E D i := levelF_ok h
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P d : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P d f y d else frc (nth P (Nat.pred v)) fun h => rdS P d f y (h :: acc)

def c7:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c8:=0xcccccccccccccccccccccccccccccccc
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def a0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def b0:=0xffff0000ffff0000ffff0000ffff0000
def c0:=0xffffffff00000000ffffffff00000000
def c6:=0xffffffffffffffff0000000000000000
def o5:=oA c8 c7
def s7:=oO c8 c7
def y5:=oD c8 c7
def y4:=oD c7 c8
def v5:=oA c5 c7
def e3:=oO c5 c7
def y7:=oD c5 c7
def y6:=oD c7 c5
def C4:=oA c5 c8
def C5:=oO c5 c8
def C7:=oD c5 c8
def C6:=oD c8 c5
def l6:=oA a0 c7
def l4:=oO a0 c7
def n7:=oD a0 c7
def y8:=oD c7 a0
def k2:=oA a0 c8
def r8:=oO a0 c8
def r9:=oD a0 c8
def p5:=oD c8 a0
def G7:=oA a0 c5
def e4:=oO a0 c5
def z0:=oD a0 c5
def y9:=oD c5 a0
def i8:=oA b0 c7
def e0:=oO b0 c7
def m8:=oD b0 c7
def H7:=oD c7 b0
def j5:=oA b0 c8
def s8:=oO b0 c8
def p9:=oD b0 c8
def s0:=oD c8 b0
def C9:=oA b0 c5
def d5:=oO b0 c5
def H9:=oD b0 c5
def H8:=oD c5 b0
def j8:=oA b0 a0
def f5:=oO b0 a0
def v7:=oD b0 a0
def k6:=oD a0 b0
def h8:=oA c0 c7
def j4:=oO c0 c7
def d1:=oA c0 c8
def v8:=oO c0 c8
def h7:=oD c0 c8
def v9:=oD c8 c0
def a2d:=oA c0 c5
def p0:=oO c0 c5
def d8:=oA c0 a0
def n5:=oO c0 a0
def z4:=oD c0 a0
def l7:=oD a0 c0
def d7:=oA c0 b0
def j3:=oO c0 b0
def f7:=oD c0 b0
def D3:=oD b0 c0
def j9:=oA c6 c7
def d4:=oO c6 c7
def m9:=oD c6 c7
def j2:=oA c6 c8
def c9:=oO c6 c8
def f8:=oD c8 c6
def f4:=oO c6 c5
def i6:=oA c6 a0
def i0:=oO c6 a0
def n8:=oD a0 c6
def d3:=oA c6 b0
def d0:=oO c6 b0
def f6:=oD c6 b0
def i4:=oD b0 c6
def e5:=oA c6 c0
def g9:=oO c6 c0
def g5:=oD c0 c6
def D0:=oO o5 c5
def W5:=oD c5 o5
def a2h:=oO o5 b0
def a2i:=oO o5 c6
def D1:=oA s7 b0
def W6:=oD s7 b0
def H5:=oD s7 o5
def U2:=oO y5 c5
def U3:=oD c5 y5
def U0:=oO y4 c5
def U1:=oD c5 y4
def D2:=oO v5 c8
def W7:=oD c8 v5
def X3:=oO v5 o5
def V4:=oO v5 y4
def s9:=oA e3 a0
def W8:=oD e3 a0
def p8:=oA e3 b0
def o0:=oO e3 b0
def u5:=oA e3 c0
def p3:=oA e3 c6
def q6:=oO e3 c6
def X1:=oA e3 s7
def V5:=oD e3 y5
def H6:=oD e3 v5
def U6:=oO y7 c8
def U7:=oD c8 y7
def V3:=oD s7 y7
def X4:=oO y7 y5
def U4:=oO y6 c8
def U5:=oD c8 y6
def V6:=oO y6 o5
def X2:=oO y6 y4
def X5:=oA C5 a0
def X6:=oD C5 a0
def X7:=oA C5 b0
def X8:=oD C5 b0
def U8:=oO l6 c8
def U9:=oD c8 l6
def k4:=oO l6 c5
def V0:=oD c5 l6
def q0:=oO l6 b0
def W9:=oD b0 l6
def M3:=oO l6 c6
def W0:=oO l6 o5
def Y0:=oO l6 y4
def H3:=oO l6 v5
def V1:=oA l4 c8
def V2:=oD l4 c8
def z1:=oA l4 c5
def G8:=oD l4 c5
def M4:=oA l4 b0
def a2j:=oO l4 b0
def B0:=oA l4 c0
def M5:=oA l4 c6
def a2l:=oO l4 c6
def C8:=oA l4 s7
def Y3:=oD l4 y5
def G9:=oA l4 e3
def a07:=oD l4 l6
def D8:=oO n7 b0
def a0V:=oO n7 c6
def D9:=oD c6 n7
def X9:=oD s7 n7
def W2:=oO n7 y5
def H4:=oO n7 y7
def Y4:=oO y8 o5
def V7:=oO y8 y4
def H0:=oO y8 y6
def V8:=oO k2 c5
def V9:=oD c5 k2
def t9:=oO k2 b0
def D4:=oO k2 c0
def a0a:=oD c0 k2
def M8:=oO k2 c6
def h9:=oO k2 C4
def v6:=oA r8 c5
def W3:=oD r8 c5
def a0b:=oD r8 b0
def a0c:=oA r8 c0
def a0d:=oD r8 c0
def H1:=oA r8 C5
def I3:=oD r8 k2
def Y5:=oO r9 b0
def Y6:=oD b0 r9
def W4:=oO r9 C7
def Y1:=oO p5 c5
def Y2:=oD c5 p5
def a0e:=oO p5 b0
def a0f:=oO p5 c0
def a0g:=oD c0 p5
def H2:=oO p5 C6
def Z2:=oO G7 b0
def Z3:=oD b0 G7
def E8:=oA e4 b0
def p4:=oA e4 c0
def q7:=oA e4 c6
def k0:=oO i8 c5
def t0:=oO i8 a0
def X0:=oD a0 i8
def s2:=oO i8 c6
def Z1:=oO i8 o5
def F1:=oO i8 v5
def Z5:=oO i8 y6
def t8:=oO i8 l6
def a2S:=oO i8 e4
def z2:=oA e0 c8
def I0:=oD e0 c8
def E9:=oA e0 a0
def w5:=oA e0 c0
def n0:=oA e0 c6
def l8:=oO e0 c6
def E0:=oD e0 c6
def a0W:=oD c6 e0
def z3:=oA e0 s7
def Z8:=oD e0 y7
def t7:=oA e0 l4
def a2V:=oO e0 k2
def a2X:=oA e0 e4
def a08:=oD e0 i8
def a0U:=oD a0 m8
def o6:=oO m8 c6
def a0X:=oD c6 m8
def I2:=oO m8 y5
def Z4:=oD e3 m8
def a18:=oD l4 m8
def a03:=oO m8 n7
def Y7:=oO H7 y4
def Z9:=oO H7 v5
def a02:=oO H7 y8
def Y8:=oO j5 c5
def I1:=oD c5 j5
def Y9:=oO j5 a0
def Z0:=oD a0 j5
def a0h:=oO j5 c0
def a0i:=oD c0 j5
def a2m:=oO j5 c6
def Z7:=oO j5 C6
def i5:=oO j5 k2
def z8:=oO j5 p5
def a0j:=oA s8 a0
def I4:=oA s8 c0
def a0k:=oD s8 c0
def a0N:=oD s8 k2
def a0y:=oD s8 r9
def a0P:=oD s8 j5
def I6:=oD a0 p9
def a0m:=oO p9 c0
def a0n:=oD c0 p9
def Z6:=oD C5 p9
def w0:=oD r8 p9
def a04:=oO p9 r9
def I5:=oO s0 c0
def a0l:=oD c0 s0
def a0z:=oO s0 k2
def a05:=oO C9 G7
def M9:=oA d5 a0
def u9:=oA d5 c0
def a2o:=oO d5 c0
def l0:=oA d5 c6
def q8:=oO d5 c6
def O4:=oO d5 l6
def i7:=oA d5 e4
def a09:=oD d5 C9
def a00:=oO H9 a0
def a01:=oD a0 H9
def a06:=oO H9 z0
def a0A:=oO H8 G7
def a2s:=oA j8 c0
def a0t:=oO j8 c0
def a0u:=oD c0 j8
def a2t:=oA j8 c6
def q1:=oO j8 c6
def a17:=oD c6 j8
def O0:=oO j8 e3
def g0:=oA f5 c0
def a0v:=oD f5 c0
def v0:=oA f5 c6
def N4:=oO f5 c6
def J4:=oD f5 j8
def a0B:=oO v7 c0
def a0C:=oD c0 v7
def a0w:=oA k6 c0
def I8:=oO k6 c0
def a0x:=oD k6 c0
def I9:=oD c0 k6
def E1:=oO k6 c6
def w3:=oD k6 c6
def J7:=oD c6 k6
def B1:=oO h8 c5
def M6:=oO h8 b0
def u6:=oO h8 c6
def x5:=oO h8 l6
def a3f:=oO h8 j5
def a3a:=oO h8 d5
def a4D:=oA h8 f5
def w6:=oA j4 c8
def g7:=oA j4 a0
def F0:=oA j4 b0
def w7:=oA j4 c6
def w9:=oA j4 s7
def a2e:=oA j4 e3
def B3:=oA j4 l4
def a3j:=oA j4 e4
def w4:=oA j4 e0
def j1:=oD j4 m8
def a3k:=oA j4 d5
def a3m:=oA j4 f5
def z5:=oO d1 a0
def a0o:=oD a0 d1
def D5:=oO d1 b0
def N6:=oA d1 c6
def g6:=oO d1 c6
def s1:=oD d1 c6
def x2:=oO d1 C4
def u2:=oO d1 k2
def p6:=oO d1 j5
def a0R:=oO d1 p9
def a0p:=oA v8 a0
def z6:=oA v8 b0
def I7:=oD v8 b0
def a2f:=oA v8 C5
def z9:=oA v8 r8
def a0O:=oD v8 p5
def a0H:=oA v8 s8
def a0Q:=oD v8 s0
def a0T:=oD v8 d1
def a0r:=oD a0 h7
def a0s:=oO h7 b0
def l9:=oO h7 c6
def u4:=oD h7 c6
def a0D:=oO h7 r9
def J3:=oO h7 p9
def a0q:=oO v9 b0
def J0:=oO v9 p5
def a0I:=oO v9 s0
def a2g:=oO a2d a0
def a0E:=oO a2d G7
def a2p:=oA p0 a0
def N0:=oA p0 b0
def x3:=oA p0 c6
def a2r:=oO p0 c6
def f3:=oA p0 e4
def r0:=oA p0 d5
def j0:=oO d8 b0
def F2:=oA d8 c6
def m5:=oO d8 c6
def J8:=oD c6 d8
def O1:=oO d8 e3
def a32:=oO d8 e0
def G1:=oO d8 d5
def A0:=oO d8 j8
def a0K:=oO d8 k6
def D6:=oA n5 b0
def J1:=oD n5 b0
def F3:=oA n5 c6
def D7:=oA n5 f5
def J5:=oD n5 d8
def a0G:=oO z4 b0
def a0F:=oO l7 b0
def a0L:=oO l7 j8
def J2:=oO l7 k6
def a0J:=oD c5 d7
def v1:=oA d7 c6
def j6:=oO d7 c6
def K3:=oD d7 c6
def a1a:=oD c6 d7
def a2I:=oO d7 e3
def a3L:=oO d7 k2
def B4:=oA j3 c6
def N5:=oO j3 c6
def a4a:=oA j3 e4
def J6:=oD j3 d7
def E2:=oA f7 c6
def A3:=oO f7 c6
def k9:=oD f7 c6
def J9:=oD c6 f7
def w8:=oO j9 c5
def u7:=oO j9 b0
def k3:=oO j9 c0
def a2q:=oO j9 v5
def e8:=oO j9 i8
def a3u:=oO j9 j5
def a3t:=oO j9 d5
def k7:=oO j9 h8
def a2k:=oA d4 c8
def M7:=oA d4 a0
def i9:=oA d4 b0
def A1:=oD d4 b0
def m7:=oA d4 c0
def u8:=oA d4 s7
def u3:=oA d4 l4
def a3v:=oO d4 k2
def a3x:=oA d4 e4
def d6:=oA d4 e0
def A5:=oD d4 m8
def a3w:=oO d4 j5
def P6:=oA d4 d5
def a2A:=oO d4 d5
def a3y:=oO d4 j8
def a3z:=oA d4 f5
def d9:=oA d4 j4
def a3A:=oO d4 d8
def a3D:=oO d4 d7
def a0Y:=oO m9 c8
def a0Z:=oD c8 m9
def w1:=oO m9 b0
def a19:=oD l4 m9
def K1:=oD e0 m9
def f2:=oO m9 m8
def a2n:=oO j2 b0
def a2U:=oO j2 i8
def a2W:=oO j2 e0
def N3:=oO j2 j5
def a3g:=oO j2 h8
def x7:=oO j2 d1
def a3W:=oO j2 d7
def T4:=oA c9 a0
def e9:=oA c9 c0
def F4:=oA c9 r8
def x9:=oA c9 e4
def a2T:=oO c9 i8
def r5:=oA c9 s8
def q3:=oD c9 p9
def F9:=oA c9 f5
def P4:=oA c9 j4
def m6:=oA c9 v8
def P9:=oA c9 p0
def a3Z:=oA c9 d8
def a3X:=oA c9 n5
def a40:=oA c9 d7
def a3Y:=oA c9 j3
def m0:=oD c0 f8
def E3:=oO f8 j5
def A7:=oO f8 v9
def K9:=oD d7 f8
def L2:=oD f7 f8
def N1:=oA f4 a0
def B2:=oA f4 b0
def x4:=oA f4 c0
def O6:=oO f4 l6
def q9:=oA f4 e4
def O9:=oO f4 i8
def a2Y:=oA f4 e0
def d2:=oA f4 d5
def Q2:=oO f4 j8
def a3c:=oO f4 h8
def a3l:=oA f4 j4
def r6:=oA f4 p0
def Q3:=oO f4 d8
def a4r:=oO f4 d7
def a4s:=oA f4 j3
def k8:=oO i6 b0
def a2H:=oO i6 e3
def a33:=oO i6 e0
def a4e:=oO i6 d5
def q2:=oO i6 j8
def a3T:=oO i6 d1
def j7:=oO i6 d8
def R4:=oO i6 d7
def N2:=oA i0 b0
def x6:=oA i0 c0
def a34:=oA i0 e0
def g4:=oA i0 f5
def a3n:=oA i0 j4
def F5:=oA i0 n5
def a4O:=oA i0 j3
def w2:=oO n8 c5
def A2:=oO n8 b0
def E4:=oO n8 j8
def K0:=oO n8 k6
def g8:=oO d3 c0
def n9:=oD c0 d3
def a2w:=oO d3 o5
def F6:=oO d3 e3
def a2M:=oO d3 l6
def a50:=oO d3 l4
def a3M:=oO d3 k2
def a55:=oO d3 e4
def a3h:=oO d3 h8
def a51:=oO d3 j4
def x8:=oO d3 d1
def a1F:=oD d1 d3
def a1j:=oO d3 h7
def a1G:=oD h7 d3
def a56:=oO d3 p0
def E5:=oO d3 d8
def a1H:=oD d8 d3
def i3:=oO d3 d7
def a1l:=oD c9 d3
def a1m:=oO d3 f8
def a1C:=oD i0 d3
def a1B:=oO d3 n8
def l5:=oA d0 c5
def e7:=oD d0 c5
def f9:=oA d0 c0
def a2v:=oO d0 o5
def O2:=oA d0 e3
def a2L:=oO d0 l6
def a1c:=oO d0 n7
def a1g:=oD d0 n7
def a3J:=oO d0 k2
def a4b:=oA d0 e4
def a3e:=oO d0 h8
def a3q:=oA d0 j4
def K6:=oO d0 h7
def a4o:=oA d0 p0
def L4:=oO d0 d8
def a1u:=oD d0 d8
def a4K:=oA d0 n5
def k5:=oA d0 j3
def a1x:=oD d0 i6
def e6:=oD d0 d3
def A6:=oD c0 f6
def a1h:=oO f6 n7
def a1k:=oO f6 h7
def a1w:=oO f6 d8
def a1b:=oD j3 f6
def A4:=oD c0 i4
def K7:=oD i4 h7
def a1v:=oO i4 d8
def K2:=oO i4 D3
def a1y:=oO i4 i6
def a2C:=oA e5 e3
def O3:=oO e5 e3
def a5e:=oO e5 l4
def a3N:=oO e5 k2
def a45:=oA e5 e4
def a36:=oA e5 e0
def P3:=oO e5 e0
def a3R:=oO e5 j5
def a4g:=oA e5 d5
def a4i:=oO e5 d5
def a4C:=oO e5 j8
def R0:=oA e5 f5
def a1M:=oO e5 i4
def a4c:=oA g9 e4
def a4j:=oA g9 d5
def G2:=oA g9 f5
def a2u:=oA a2h c6
def a3i:=oO a2i d1
def a3S:=oA D1 j4
def a2x:=oO s9 b0
def a2y:=oO s9 c6
def N7:=oO p8 c6
def a2J:=oA p8 e4
def s3:=oO p8 d3
def a2z:=oA o0 c0
def N8:=oA o0 c6
def B5:=oA o0 e4
def a4f:=oA o0 j4
def a35:=oA o0 p0
def a2B:=oA o0 j3
def n6:=oA o0 d4
def a38:=oA o0 f4
def a2F:=oA o0 d0
def a2D:=oO u5 c6
def N9:=oO u5 e5
def a2E:=oO p3 c8
def a2G:=oO p3 c0
def O5:=oA p3 e4
def a5h:=oO p3 i8
def O8:=oA p3 d5
def a5i:=oO p3 h8
def a3b:=oA p3 p0
def a3B:=oA q6 e4
def a4t:=oA q6 e0
def v2:=oA q6 d5
def a4u:=oA q6 j4
def a3F:=oA q6 p0
def k1:=oO k4 d8
def a5j:=oO k4 d3
def a5k:=oA k4 d0
def a2K:=oA q0 c6
def n4:=oO q0 d8
def a5l:=oA q0 d4
def a3C:=oO q0 i6
def a2Z:=oO M3 j8
def B6:=oO M3 d8
def a30:=oO V1 j5
def O7:=oO M4 c5
def a2N:=oO M4 c6
def a31:=oA a2j c0
def Q9:=oA a2j j4
def a2O:=oA a2j j3
def a4E:=oA a2j d4
def a2Q:=oA a2j d0
def a2P:=oO B0 c6
def a4P:=oA a2l e0
def a3E:=oA a2l f5
def a4Q:=oA a2l j4
def a1d:=oD a0V b0
def a1e:=oO D9 b0
def a1f:=oD c0 D9
def a1N:=oO D9 m8
def a3H:=oA t9 c0
def a3I:=oA t9 c6
def a0M:=oD D4 b0
def a3K:=oA M8 c0
def G0:=oO M8 C4
def Q8:=oO M8 j5
def a4I:=oO M8 d1
def T2:=oA M8 g9
def a5s:=oO h9 i8
def s4:=oA h9 p0
def a5x:=oO h9 j9
def a5I:=oO h9 d3
def a5J:=oO h9 e5
def a4l:=oO Z2 d8
def a4q:=oO Z2 i6
def a41:=oO E8 c7
def a42:=oO E8 c6
def L3:=oA E8 p0
def a43:=oO p4 c7
def a44:=oO p4 b0
def a46:=oO p4 c6
def Q4:=oA p4 d5
def a5C:=oA p4 c9
def a4N:=oA p4 f4
def a47:=oO q7 c7
def a48:=oO q7 c8
def a49:=oO q7 b0
def Q5:=oA q7 d5
def G3:=oA q7 p0
def a5K:=oO q7 d8
def a68:=oO q7 d3
def a2R:=oA k0 c8
def a3o:=oO k0 d7
def a5q:=oA s2 e0
def a3p:=oO s2 d7
def B8:=oO F1 j9
def a52:=oA F1 f4
def a58:=oO t8 j9
def L5:=oA t8 d0
def a5n:=oA a2S c8
def a5o:=oA a2S c0
def a5p:=oA a2S i0
def a4Y:=oA z2 d4
def a4Z:=oA E9 d4
def a37:=oO w5 c6
def a3O:=oA w5 s7
def R8:=oA w5 d4
def P2:=oO w5 e5
def P0:=oO n0 c8
def P1:=oO n0 c0
def a1i:=oD c0 n0
def a3P:=oA n0 s7
def a5t:=oO n0 h8
def a4S:=oA n0 j4
def a3d:=oA n0 j3
def a39:=oA l8 c5
def K4:=oD l8 c5
def a1J:=oD l8 y7
def a59:=oA l8 j4
def a3G:=oA l8 j3
def a4A:=oA t7 d4
def A8:=oD o6 c5
def a1n:=oD l4 o6
def a1E:=oD j4 o6
def o9:=oD o6 n0
def a1Z:=oD c0 a0X
def a1D:=oA a0X j4
def L8:=oD a18 m9
def L6:=oA a03 d0
def a3Q:=oA a2m c0
def a4V:=oO a2m d1
def a1R:=oO a2m D3
def a4U:=oA i5 n5
def a4G:=oA i5 j3
def a5y:=oO i5 j9
def S1:=oO i5 j2
def a5Q:=oO i5 e5
def a0S:=oD a0 I4
def C2:=oA I4 c9
def a3V:=oA I4 d0
def a1U:=oD I4 f6
def M0:=oD a0n d3
def a4d:=oO M9 c6
def a54:=oA M9 f4
def a4h:=oO u9 c6
def R9:=oA u9 f4
def Q0:=oO u9 e5
def C0:=oA a2o e4
def a4X:=oA a2o f4
def a4p:=oA a2o d0
def y0:=oA a2o g9
def a62:=oA a2o h9
def B7:=oO l0 c8
def y1:=oO l0 a0
def a4T:=oA l0 p0
def a5N:=oO l0 d7
def a6g:=oO l0 p8
def a57:=oA q8 e4
def a5a:=oA q8 p0
def a4v:=oA q8 j3
def a5m:=oA O4 f4
def S9:=oA O4 d0
def Q6:=oA i7 p0
def Q7:=oA i7 f4
def R5:=oO i7 d3
def a4z:=oO a2s c6
def a4B:=oO a2s e5
def a63:=oO a2t k4
def a4W:=oO q1 d8
def a4J:=oO q1 d7
def T5:=oA O0 d4
def R1:=oO g0 c6
def a5z:=oO g0 j9
def T3:=oA g0 c9
def T6:=oO g0 d3
def R3:=oA g0 d0
def S2:=oO g0 e5
def a4F:=oO v0 c8
def a5R:=oO v0 d8
def a4H:=oA v0 j3
def a4R:=oA N4 j3
def a1q:=oO a0w H8
def a1t:=oD d0 a0w
def a1s:=oO a0w f6
def a1p:=oO a0w g5
def a22:=oD E1 f6
def a24:=oD E1 a17
def L9:=oO w3 c5
def a1K:=oO w3 G7
def a1A:=oO w3 H8
def a1o:=oO J7 c7
def a23:=oD q1 J7
def a5S:=oA B1 a2S
def a5Z:=oO x5 d3
def a5T:=oO a4D j9
def a5c:=oA w6 d4
def a5d:=oA g7 d4
def a5u:=oO g7 d3
def a65:=oO g7 a2t
def a5f:=oA F0 d4
def P5:=oO w7 c8
def a3r:=oO w7 c5
def a3s:=oO w7 b0
def P7:=oA w7 s7
def a5g:=oA w9 d4
def R2:=oA B3 d4
def v3:=oA w4 d4
def L7:=oA j1 d4
def p7:=oD j1 m9
def a21:=oA j1 d0
def E7:=oO j1 e5
def a5U:=oA a3m d4
def a5v:=oA a3m i0
def a5w:=oA a3m g9
def P8:=oA D5 c6
def a3U:=oO N6 h8
def F8:=oA g6 c5
def r7:=oA g6 a0
def F7:=oA g6 b0
def a4k:=oO g6 C4
def a5b:=oO p6 j2
def s6:=oA p6 g9
def L0:=oO a0s e5
def K5:=oA l9 b0
def K8:=oD l9 b0
def a4m:=oO a2p c6
def a4x:=oO a2p i6
def a4n:=oO N0 c6
def a4y:=oO N0 d3
def y2:=oO x3 c7
def Q1:=oO x3 c8
def a4w:=oA a2r c7
def S5:=oA a2r e4
def S7:=oA a2r d5
def a6d:=oA a2r h9
def v4:=oA f3 c9
def B9:=oA f3 f4
def a5W:=oO f3 d3
def M1:=oA f3 d0
def a6h:=oA f3 g6
def s5:=oA r0 f4
def a1r:=oD j0 c6
def a5D:=oA j0 c9
def S6:=oO j0 i6
def y3:=oA j0 d0
def a6a:=oO F2 k4
def T9:=oA O1 d4
def C3:=oA O1 h9
def a5X:=oA a32 d4
def T0:=oA a32 i5
def a5Y:=oA G1 f4
def G6:=oA G1 d0
def S4:=oO A0 i6
def a4L:=oO F3 c8
def a4M:=oO F3 b0
def G5:=oA D7 i0
def S8:=oO D7 d3
def a6b:=oO v1 k0
def a6c:=oO v1 t0
def R6:=oA j6 c7
def A9:=oD j6 c7
def G4:=oA j6 c5
def E6:=oD j6 c5
def a61:=oA a2I d4
def C1:=oO B4 c7
def R7:=oO B4 c8
def S3:=oA N5 c7
def a6e:=oA N5 i5
def a1X:=oD j1 E2
def M2:=oO E2 K3
def a26:=oD A3 f6
def a25:=oD A3 a1a
def o8:=oO k9 c5
def a1I:=oO k9 h8
def a1L:=oO k9 a2d
def a1Y:=oD j1 k9
def S0:=oO e8 c8
def q4:=oD e8 d3
def a27:=oO e8 w3
def a5B:=oA a3v j4
def a5E:=oA a3v B3
def a60:=oA d6 n5
def T1:=oO d6 N6
def a5O:=oA d9 o0
def T7:=oA d9 a2j
def a5L:=oA d9 O1
def a5P:=oA e9 N4
def a5r:=oA a2T c0
def a5F:=oO a3Z c5
def a5G:=oO a3Z b0
def L1:=oD b0 m0
def a1S:=oO K9 c5
def a1T:=oO L2 c7
def a53:=oA d2 c8
def q5:=oD d0 d2
def a1O:=oO d2 K9
def T8:=oA r6 G1
def a5V:=oA Q3 c9
def a5H:=oA Q3 e9
def a1z:=oA w2 b0
def a66:=oA F6 s7
def a67:=oA a55 c8
def a64:=oA a51 c8
def a69:=oA a56 c8
def a29:=oD N4 l5
def a2a:=oD N5 l5
def a1V:=oO e7 d8
def a1W:=oO e7 n8
def a28:=oD l8 e7
def a5A:=oO f9 a3Z
def a1P:=oD K6 c7
def a1Q:=oD K6 c5
def a5M:=oA k5 G1
def a6f:=oA a4I i5
def a20:=oO a1E c5
def a2c:=oD L0 K9
def a2b:=oD K6 K5
def a6i:=oO v4 c7
def b0_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,7),(0,6)],0x5e805e805e805e805e805e805e805e8000000000000000000000000000000000be80be80be80be80be80be80be80be80000000000000000000000000000000007e007e007e007e007e007e007e007e00000000000000000000000000000000001680168016801680168016801680168000000000000000000000000000000000048004800480048004800480048004800000000000000000000000000000000002800280028002800280028002800280))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [261]
def b0_P : List Nat := []
noncomputable def b0_D5 : List StD := ([
([c7,c8,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([y8,c7,c8,c5,a0],0x10000000000),
([p5,c7,c8,c5,a0],0x10000000000),
([y9,c7,c8,c5,a0],0x10000000000),
([y6,c7,c8,c5,a0],0x10000000000),
([C6,c7,c8,c5,a0],0x10000000000),
([z0,c7,c8,c5,a0],0x10000000000),
([y4,c7,c8,c5,a0],0x10000000000),
([C7,c7,c8,c5,a0],0x10000000000),
([r9,c7,c8,c5,a0],0x10000000000),
([y5,c7,c8,c5,a0],0x10000000000),
([y7,c7,c8,c5,a0],0x10000000000),
([n7,c7,c8,c5,a0],0x10000000000),
([o5,c7,c8,c5,a0],0x10000000000),
([v5,c7,c8,c5,a0],0x10000000000),
([l6,c7,c8,c5,a0],0x10000000000),
([c7,C4,c8,c5,a0],0x10000000000),
([c7,k2,c8,c5,a0],0x10000000000),
([c7,c8,s7,c5,a0],0x10000000000),
([c7,c8,G7,c5,a0],0x10000000000),
([c7,c8,c5,e3,a0],0x10000000000),
([c7,c8,c5,C5,a0],0x10000000000),
([c7,c8,c5,a0,l4],0x10000000000),
([c7,c8,c5,a0,r8],0x10000000000),
([c7,c8,c5,a0,e4],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([y9,z0,c7,c8],0x1000000),
([p5,r9,c7,c5],0x1000000),
([y8,n7,c8,c5],0x1000000),
([y6,y7,c8,a0],0x1000000),
([G8,c7,c8,a0],0x1000000),
([W3,c7,c8,a0],0x1000000),
([V9,c7,c8,a0],0x1000000),
([V0,c7,c8,a0],0x1000000),
([c7,U3,c8,a0],0x1000000),
([c7,c8,U1,a0],0x1000000),
([c7,c8,z1,a0],0x1000000),
([c7,c8,v6,a0],0x1000000),
([y4,y5,c5,a0],0x1000000),
([H2,c7,c5,a0],0x1000000),
([V2,c7,c5,a0],0x1000000),
([W4,c7,c5,a0],0x1000000),
([U9,c7,c5,a0],0x1000000),
([U7,c7,c5,a0],0x1000000),
([c7,U5,c5,a0],0x1000000),
([c7,V1,c5,a0],0x1000000),
([c7,h9,c5,a0],0x1000000),
([H0,c8,c5,a0],0x1000000),
([V7,c8,c5,a0],0x1000000),
([W2,c8,c5,a0],0x1000000),
([H4,c8,c5,a0],0x1000000),
([V6,c8,c5,a0],0x1000000),
([V4,c8,c5,a0],0x1000000),
([W0,c8,c5,a0],0x1000000),
([H3,c8,c5,a0],0x1000000),
([V3,c8,c5,a0],0x1000000),
([V5,c8,c5,a0],0x1000000),
([c7,U4,c5,a0],0x1000000),
([c7,U6,c5,a0],0x1000000),
([c8,C8,c5,a0],0x1000000),
([c7,U8,c5,a0],0x1000000),
([o5,s7,c5,a0],0x1000000),
([c7,c8,U0,a0],0x1000000),
([c7,c8,U2,a0],0x1000000),
([c8,c5,G9,a0],0x1000000),
([c7,c8,k4,a0],0x1000000),
([v5,c8,e3,a0],0x1000000),
([c7,c5,H1,a0],0x1000000),
([c7,c8,V8,a0],0x1000000),
([c7,C4,C5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([H6,c8,a0],0x1000),
([H5,c5,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D1 : List StD := []
theorem b0_I1 : LevelN true b0_T 1 b0_D1 := by intro s h; cases h
theorem b0_C2x0:lv true b0_T b0_t 1 b0_D1 b0_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := levelStep b0_B b0_W b0_I1 (chunks 24 b0_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C2x0
  ))
theorem b0_C3x0:lv true b0_T b0_t 2 b0_D2 b0_D3 0:=lF (by decide +kernel)
theorem b0_C3x1:lv true b0_T b0_t 2 b0_D2 b0_D3 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  · exact b0_C3x1
  ))
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  ))
theorem b0_C5x0:lv true b0_T b0_t 4 b0_D4 b0_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 24 b0_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  ))
theorem b0_L : LowN true b0_R b0_T 6 := lowSearch b0_B b0_I5 (by decide +kernel)
def b1_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa800003fa800003fa800003fa80000000000000000000000000000000000005728c0005728c0005728c0005728c000000000000000000000000000000000000520c0000520c0000520c0000520c000000000000000000000000000000000000108c0000108c0000108c0000108c0000000000000000000000000000000000000a8400000a8400000a8400000a84000))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := [0]
noncomputable def b1_D6 : List StD := ([
([c7,c8,c5,a0,b0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D5 : List StD := []
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := by intro s h; cases h
theorem b1_C6x0:lv true b1_T b1_t 5 b1_D5 b1_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := levelStep b1_B b1_W b1_I5 (chunks 24 b1_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C6x0
  ))
theorem b1_L : LowN true b1_R b1_T 7 := lowSearch b1_B b1_I6 (by decide +kernel)
def b2_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(14,0),(8,0)],0x1000fc001000fc001000fc00100000000000000000000000000000000000000200073b0200073b0200073b020000000000000000000000000000000000000004ec000004ec000004ec000004ec0000000000000000000000000000000000001004f8001004f8001004f8001004f8000000000000000000000000000000000030207800302078003020780030207800000000000000000000000000000000000c4c18000c4c18000c4c18000c4c18000000000000000000000000000000000004240800042408000424080004240800))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [261]
def b2_P : List Nat := []
noncomputable def b2_D6 : List StD := ([
([c7,c8,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D5 : List StD := ([
([H7,c7,c8,c5,a0,b0],0x1000000000000000),
([s0,c7,c8,c5,a0,b0],0x1000000000000000),
([H8,c7,c8,c5,a0,b0],0x1000000000000000),
([k6,c7,c8,c5,a0,b0],0x1000000000000000),
([y8,c7,c8,c5,a0,b0],0x1000000000000000),
([p5,c7,c8,c5,a0,b0],0x1000000000000000),
([y9,c7,c8,c5,a0,b0],0x1000000000000000),
([v7,c7,c8,c5,a0,b0],0x1000000000000000),
([y6,c7,c8,c5,a0,b0],0x1000000000000000),
([C6,c7,c8,c5,a0,b0],0x1000000000000000),
([z0,c7,c8,c5,a0,b0],0x1000000000000000),
([H9,c7,c8,c5,a0,b0],0x1000000000000000),
([y4,c7,c8,c5,a0,b0],0x1000000000000000),
([C7,c7,c8,c5,a0,b0],0x1000000000000000),
([r9,c7,c8,c5,a0,b0],0x1000000000000000),
([p9,c7,c8,c5,a0,b0],0x1000000000000000),
([y5,c7,c8,c5,a0,b0],0x1000000000000000),
([y7,c7,c8,c5,a0,b0],0x1000000000000000),
([n7,c7,c8,c5,a0,b0],0x1000000000000000),
([m8,c7,c8,c5,a0,b0],0x1000000000000000),
([o5,c7,c8,c5,a0,b0],0x1000000000000000),
([v5,c7,c8,c5,a0,b0],0x1000000000000000),
([l6,c7,c8,c5,a0,b0],0x1000000000000000),
([i8,c7,c8,c5,a0,b0],0x1000000000000000),
([c7,C4,c8,c5,a0,b0],0x1000000000000000),
([c7,k2,c8,c5,a0,b0],0x1000000000000000),
([c7,j5,c8,c5,a0,b0],0x1000000000000000),
([c7,c8,s7,c5,a0,b0],0x1000000000000000),
([c7,c8,G7,c5,a0,b0],0x1000000000000000),
([c7,c8,C9,c5,a0,b0],0x1000000000000000),
([c7,c8,c5,e3,a0,b0],0x1000000000000000),
([c7,c8,c5,C5,a0,b0],0x1000000000000000),
([c7,c8,c5,j8,a0,b0],0x1000000000000000),
([c7,c8,c5,a0,l4,b0],0x1000000000000000),
([c7,c8,c5,a0,r8,b0],0x1000000000000000),
([c7,c8,c5,a0,e4,b0],0x1000000000000000),
([c7,c8,c5,a0,b0,e0],0x1000000000000000),
([c7,c8,c5,a0,b0,s8],0x1000000000000000),
([c7,c8,c5,a0,b0,d5],0x1000000000000000),
([c7,c8,c5,a0,b0,f5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D4 : List StD := ([
([k6,v7,c7,c8,c5],0x10000000000),
([H8,H9,c7,c8,a0],0x10000000000),
([s0,p9,c7,c5,a0],0x10000000000),
([H7,m8,c8,c5,a0],0x10000000000),
([W6,c7,c8,c5,a0],0x10000000000),
([X8,c7,c8,c5,a0],0x10000000000),
([Z3,c7,c8,c5,a0],0x10000000000),
([W9,c7,c8,c5,a0],0x10000000000),
([c7,c8,Y6,c5,a0],0x10000000000),
([c7,c8,D1,c5,a0],0x10000000000),
([c7,c8,c5,X7,a0],0x10000000000),
([y9,z0,c7,c8,b0],0x10000000000),
([p5,r9,c7,c5,b0],0x10000000000),
([y8,n7,c8,c5,b0],0x10000000000),
([W8,c7,c8,c5,b0],0x10000000000),
([X6,c7,c8,c5,b0],0x10000000000),
([Z0,c7,c8,c5,b0],0x10000000000),
([X0,c7,c8,c5,b0],0x10000000000),
([c7,c8,a01,c5,b0],0x10000000000),
([c7,c8,c5,s9,b0],0x10000000000),
([c7,c8,c5,X5,b0],0x10000000000),
([C6,C7,c7,a0,b0],0x10000000000),
([y6,y7,c8,a0,b0],0x10000000000),
([G8,c7,c8,a0,b0],0x10000000000),
([a06,c7,c8,a0,b0],0x10000000000),
([I1,c7,c8,a0,b0],0x10000000000),
([W5,c7,c8,a0,b0],0x10000000000),
([c7,c8,Y2,a0,b0],0x10000000000),
([c7,c8,z1,a0,b0],0x10000000000),
([y4,y5,c5,a0,b0],0x10000000000),
([H2,c7,c5,a0,b0],0x10000000000),
([I0,c7,c5,a0,b0],0x10000000000),
([a04,c7,c5,a0,b0],0x10000000000),
([W7,c7,c5,a0,b0],0x10000000000),
([c7,c8,a05,a0,b0],0x10000000000),
([c7,Z7,c5,a0,b0],0x10000000000),
([c7,z2,c5,a0,b0],0x10000000000),
([a02,c8,c5,a0,b0],0x10000000000),
([H0,c8,c5,a0,b0],0x10000000000),
([Y7,c8,c5,a0,b0],0x10000000000),
([X2,c8,c5,a0,b0],0x10000000000),
([X4,c8,c5,a0,b0],0x10000000000),
([H4,c8,c5,a0,b0],0x10000000000),
([I2,c8,c5,a0,b0],0x10000000000),
([a03,c8,c5,a0,b0],0x10000000000),
([Y4,c8,c5,a0,b0],0x10000000000),
([c7,i5,c5,a0,b0],0x10000000000),
([Z9,c8,c5,a0,b0],0x10000000000),
([X3,c8,c5,a0,b0],0x10000000000),
([Y0,c8,c5,a0,b0],0x10000000000),
([H3,c8,c5,a0,b0],0x10000000000),
([Z5,c8,c5,a0,b0],0x10000000000),
([Z1,c8,c5,a0,b0],0x10000000000),
([t8,c8,c5,a0,b0],0x10000000000),
([Z4,c8,c5,a0,b0],0x10000000000),
([X9,c8,c5,a0,b0],0x10000000000),
([Z8,c8,c5,a0,b0],0x10000000000),
([Y3,c8,c5,a0,b0],0x10000000000),
([c7,Z6,c5,a0,b0],0x10000000000),
([c8,X1,c5,a0,b0],0x10000000000),
([c7,D2,c5,a0,b0],0x10000000000),
([c8,z3,c5,a0,b0],0x10000000000),
([o5,s7,c5,a0,b0],0x10000000000),
([c7,c8,Y1,a0,b0],0x10000000000),
([c7,c8,D0,a0,b0],0x10000000000),
([c8,c5,G9,a0,b0],0x10000000000),
([v5,c8,e3,a0,b0],0x10000000000),
([c7,c5,H1,a0,b0],0x10000000000),
([c7,c8,Y8,a0,b0],0x10000000000),
([c7,c8,c5,a00,b0],0x10000000000),
([c8,c5,a0,t7,b0],0x10000000000),
([c7,c8,c5,t0,b0],0x10000000000),
([l6,c8,c5,l4,b0],0x10000000000),
([c7,c8,c5,Y9,b0],0x10000000000),
([c7,k2,c5,r8,b0],0x10000000000),
([c7,c8,c5,a0,Y5],0x10000000000),
([c7,c8,c5,a0,q0],0x10000000000),
([i8,c8,c5,a0,e0],0x10000000000),
([c7,c8,c5,a0,Z2],0x10000000000),
([c7,c8,C9,a0,d5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D3 : List StD := ([
([a09,c7,c8,a0],0x1000000),
([i8,z2,c5,a0],0x1000000),
([a08,c8,c5,a0],0x1000000),
([o5,D1,c5,a0],0x1000000),
([l6,c8,z1,b0],0x1000000),
([I3,c7,c5,b0],0x1000000),
([a07,c8,c5,b0],0x1000000),
([v5,c8,s9,b0],0x1000000),
([H6,c8,a0,b0],0x1000000),
([H5,c5,a0,b0],0x1000000),
([s7,D0,a0,b0],0x1000000),
([D2,e3,a0,b0],0x1000000),
([c8,c5,l4,q0],0x1000000),
([c8,c5,t0,e0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D2 : List StD := ([
([D1,D0,a0],0x1000),
([z2,c5,t0],0x1000),
([D2,s9,b0],0x1000),
([c8,z1,q0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D1 : List StD := []
theorem b2_I1 : LevelN true b2_T 1 b2_D1 := by intro s h; cases h
theorem b2_C2x0:lv true b2_T b2_t 1 b2_D1 b2_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I2 : LevelN true b2_T 2 b2_D2 := levelStep b2_B b2_W b2_I1 (chunks 24 b2_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C2x0
  ))
theorem b2_C3x0:lv true b2_T b2_t 2 b2_D2 b2_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := levelStep b2_B b2_W b2_I2 (chunks 24 b2_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C3x0
  ))
theorem b2_C4x0:lv true b2_T b2_t 3 b2_D3 b2_D4 0:=lF (by decide +kernel)
theorem b2_C4x1:lv true b2_T b2_t 3 b2_D3 b2_D4 1:=lF (by decide +kernel)
theorem b2_C4x2:lv true b2_T b2_t 3 b2_D3 b2_D4 2:=lF (by decide +kernel)
theorem b2_C4x3:lv true b2_T b2_t 3 b2_D3 b2_D4 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 24 b2_D4 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  · exact b2_C4x1
  · exact b2_C4x2
  · exact b2_C4x3
  ))
theorem b2_C5x0:lv true b2_T b2_t 4 b2_D4 b2_D5 0:=lF (by decide +kernel)
theorem b2_C5x1:lv true b2_T b2_t 4 b2_D4 b2_D5 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 24 b2_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  · exact b2_C5x1
  ))
theorem b2_C6x0:lv true b2_T b2_t 5 b2_D5 b2_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 24 b2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  ))
theorem b2_L : LowN true b2_R b2_T 7 := lowSearch b2_B b2_I6 (by decide +kernel)
def b3_T : Nat := 0xffeef800ffeef800ffeef800ffeef800
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0xf0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0xf0f0f0f,6,[0, 1, 3, 4])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7ee000007ee000007ee000007ee0000000000000000000000000000000000001106f8001106f8001106f8001106f800000000000000000000000000000000000100780001007800010078000100780000000000000000000000000000000000004418000044180000441800004418000000000000000000000000000000000000220800002208000022080000220800))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := [0]
noncomputable def b3_D6 : List StD := ([
([c7,c8,c5,a0,b0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D5 : List StD := []
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := by intro s h; cases h
theorem b3_C6x0:lv true b3_T b3_t 5 b3_D5 b3_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 24 b3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  ))
theorem b3_L : LowN true b3_R b3_T 7 := lowSearch b3_B b3_I6 (by decide +kernel)
def b4_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b4_R : List Nat := [0, 1, 2, 3]
def b4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
def b4_Z : List SliceD := []
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  intro s h; cases h
def b4_C : List (Nat × List (Nat × Nat × Nat)) := []
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := []
noncomputable def b4_D3 : List StD := ([
([c7,c8,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D2 : List StD := []
theorem b4_I2 : LevelN true b4_T 2 b4_D2 := by intro s h; cases h
theorem b4_C3x0:lv true b4_T b4_t 2 b4_D2 b4_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := levelStep b4_B b4_W b4_I2 (chunks 24 b4_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C3x0
  ))
theorem b4_L : LowN true b4_R b4_T 4 := lowSearch b4_B b4_I3 (by decide +kernel)
def b5_T : Nat := 0xfffff0c0ec00a000fffff0c0ec00a000
def b5_R : List Nat := [0, 1, 2, 3, 4, 5]
def b5_E : List (Nat × Nat × Nat) := [(0,12,13),(1,24,26),(2,9,13),(3,5,13),(4,10,26),(5,6,38)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x5555555555555555,7,[2, 1, 3, 4, 5]) := mkSlice (w:=0) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 4, 5, 3]) := mkSlice (w:=1) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0xf0f0f0f0f0f0f0f0,7,[1, 4, 0, 3, 5]) := mkSlice (w:=4) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S3 : SliceN true b5_R b5_T (0x4444444444444444,4,[2, 3, 4, 5]) := mkSlice (w:=2) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S4 : SliceN true b5_R b5_T (0x5500550055005500,4,[1, 2, 5, 4]) := mkSlice (w:=8) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S5 : SliceN true b5_R b5_T (0x3030303030303030,4,[0, 4, 5, 3]) := mkSlice (w:=4) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S6 : SliceN true b5_R b5_T (0x3300330033003300,4,[0, 4, 5, 2]) := mkSlice (w:=8) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S7 : SliceN true b5_R b5_T (0xf0f00000f0f0,4,[0, 1, 5, 3]) := mkSlice (w:=4) b5_B b4_B b4_L (by decide +kernel)
def b5_Z : List SliceD := [(0x5555555555555555,7,[2, 1, 3, 4, 5]),(0xaaaaaaaaaaaaaaaa,7,[1, 2, 4, 5, 3]),(0xf0f0f0f0f0f0f0f0,7,[1, 4, 0, 3, 5]),(0x4444444444444444,4,[2, 3, 4, 5]),(0x5500550055005500,4,[1, 2, 5, 4]),(0x3030303030303030,4,[0, 4, 5, 3]),(0x3300330033003300,4,[0, 4, 5, 2]),(0xf0f00000f0f0,4,[0, 1, 5, 3])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,b5_S3,b5_S4,b5_S5,b5_S6,b5_S7,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[]),(4,[]),(7,[]),(6,[]),(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(1,[(1,0,3)]),(1,[(0,3,4),(1,0,5)]),(1,[(1,2,4)]),(0,[(0,1,2)]),(1,[(0,0,4)]),(1,[(1,0,4)]),(2,[(1,0,3)]),(1,[(2,0,4)]),(1,[(3,0,4)]),(0,[(0,1,3)]),(1,[(0,0,2)]),(2,[(1,0,1)]),(0,[(2,1,3)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(0,[(0,1,4)]),(1,[(0,0,3)]),(2,[(1,0,4)]),(0,[(2,1,4)]),(1,[(2,0,3)]),(2,[(3,0,4)]),(1,[(3,0,3)]),(0,[(0,2,3)]),(1,[(0,2,4)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(0,[(2,2,3)]),(1,[(3,2,4)]),(1,[(2,2,4)]),(2,[(0,3,4)]),(0,[(0,2,4)]),(1,[(0,3,4)]),(1,[(1,3,4)]),(2,[(1,3,4)]),(0,[(2,2,4)]),(1,[(3,3,4)]),(2,[(2,3,4)]),(2,[(3,3,4)]),(1,[(2,3,4)]),(0,[(0,3,4)]),(1,[(0,2,3)]),(2,[(1,1,4)]),(0,[(1,3,4)]),(1,[(1,2,3)]),(0,[(2,3,4)]),(1,[(2,2,3)]),(0,[(3,3,4)]),(1,[(3,2,3)]),(2,[(3,1,4)]),(1,[(0,0,4),(1,3,5)]),(1,[(0,0,4),(2,3,5)]),(1,[(0,0,4),(1,0,4)]),(1,[(1,0,4),(0,1,5)]),(1,[(2,0,4),(3,0,4)]),(0,[(0,1,3),(2,0,5)]),(1,[(0,0,2),(2,1,5)]),(1,[(1,0,2),(0,3,5)]),(1,[(1,0,2),(3,3,5)]),(1,[(2,0,2),(3,0,2)]),(1,[(0,0,3),(1,4,5)]),(0,[(0,1,4),(2,2,5)]),(1,[(0,0,3),(2,4,5)]),(1,[(1,0,3),(0,2,5)]),(1,[(1,0,3),(3,2,5)]),(1,[(2,0,3),(3,0,3)]),(1,[(0,2,4),(1,2,4)]),(1,[(3,2,4),(1,0,5)]),(0,[(2,2,3),(2,1,5)]),(1,[(3,2,4),(2,0,5)]),(1,[(3,2,4),(1,3,5)]),(1,[(3,2,4),(2,3,5)]),(1,[(3,2,4),(2,2,4)]),(1,[(2,2,4),(1,0,5)]),(1,[(2,2,4),(2,0,5)]),(1,[(2,2,4),(2,1,5)]),(0,[(0,2,4),(2,1,5)]),(1,[(0,3,4),(2,0,5)]),(1,[(1,3,4),(0,0,5)]),(1,[(1,3,4),(3,0,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(0,2,5)]),(1,[(1,3,4),(3,2,5)]),(1,[(3,3,4),(2,3,4)]),(1,[(0,2,3),(1,0,5)]),(0,[(0,3,4),(2,1,5)]),(1,[(0,2,3),(2,0,5)]),(0,[(0,3,4),(2,0,5)]),(1,[(0,2,3),(2,1,5)]),(1,[(0,2,3),(1,4,5)]),(0,[(0,3,4),(2,2,5)]),(1,[(0,2,3),(2,4,5)]),(0,[(1,3,4),(0,1,5)]),(1,[(1,2,3),(0,0,5)]),(1,[(1,2,3),(3,0,5)]),(0,[(1,3,4),(0,2,5)]),(0,[(2,3,4),(3,3,4)]),(1,[(2,2,3),(3,2,3)]),(1,[(0,0,4),(1,3,5),(1,0,4)]),(1,[(0,0,4),(1,0,4),(3,5,6)]),(1,[(0,0,4),(1,0,4),(0,1,6)]),(1,[(0,2,4),(1,2,4),(3,5,6)]),(1,[(0,0,4),(1,3,5),(1,0,4),(0,1,7)])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(24,0),(0,30),(0,15),(10,0)],0x330028003ff000003300280000000000000000000000000000000000000079f80c0ac008000079f80c0ac00800000000000000000000000000000000000c4ffd0c0c0000000c4ffd0c0c0000000000000000000000000000000000000000000002000ff5ff000000020000000000000000000000000000000000000000013ff50c00000000013ff50c000000000000000000000000000000000000000000f3f10c04c0000000f3f10c04c00000000000000000000000000000000000000000f3000ec00a000000f3000ec00a000000000000000000000000000000000000000f0c02c00a0000000f0c02c00a00000000000000000000000000000000000000030c04c002000000030c04c00200000000000000000000000000000000000000010402400a000000010402400a000))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,261]
def b5_P : List Nat := [72,75,91,98,99,102,104,105,39,40,43,44,45,55,56,108,61,71,84,85,87,88,90,92,95,96,14,17,23,26,29,30,31,32,34,35,36,38,41,42,46,48,49,50,51,52,53,54,57,110,106,107,109,58,59,60,62,63,64,65,66,67,68,69,70,73,74,76,77,78,79,80,81,82,83,86,89,93,94,97,100,101,103,12,13,15,16,18,19,20,21,22,24,25,27,28,33,37,47]
noncomputable def b5_D8 : List StD := ([
([c7,c8,c5,a0,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D7 : List StD := ([
([v9,c7,c8,c5,a0,b0,c0],0x1000000000001bf1c80000000000),
([l7,c7,c8,c5,a0,b0,c0],0x10000001d000001b1c001b1c01d000001d001b1c),
([D3,c7,c8,c5,a0,b0,c0],0x1000000000005f68005f6800000000),
([s0,c7,c8,c5,a0,b0,c0],0x1000000000001bb1bc0000000000),
([k6,c7,c8,c5,a0,b0,c0],0x1000000000004c4d004c4d04b000004b00),
([f7,c7,c8,c5,a0,b0,c0],0x1000000000001e1f001e1f0690000069001e1f),
([p5,c7,c8,c5,a0,b0,c0],0x1000000000001af0000000000),
([v7,c7,c8,c5,a0,b0,c0],0x1000000000001ca0000000000),
([z4,c7,c8,c5,a0,b0,c0],0x1000000000001cb00059000005900),
([r9,c7,c8,c5,a0,b0,c0],0x1000000000003c0003c0000000),
([p9,c7,c8,c5,a0,b0,c0],0x1000000000003d003d00000000),
([h7,c7,c8,c5,a0,b0,c0],0x10000000000048004803f000003f00),
([c7,k2,c8,c5,a0,b0,c0],0x100000000000000001ac1ad00000),
([c7,j5,c8,c5,a0,b0,c0],0x100000000000000001b81b900000),
([c7,d1,c8,c5,a0,b0,c0],0x100000000000000001bd1be00000),
([c7,c8,c5,j8,a0,b0,c0],0x10000000000000000494a00494a000),
([c7,c8,c5,d8,a0,b0,c0],0x100000000004e000000191a00191a0191a04e0),
([c7,c8,c5,a0,r8,b0,c0],0x10000000001ae00000003b00003b0),
([c7,c8,c5,a0,d7,b0,c0],0x100000000000000005a5b0005a5b00),
([c7,c8,c5,a0,b0,s8,c0],0x1000000001ba0000000000000),
([c7,c8,c5,a0,b0,f5,c0],0x1000000001c90000000000000),
([c7,c8,c5,a0,b0,c0,v8],0x100000003e000000003e000000),
([c7,c8,c5,a0,b0,c0,n5],0x10000000580005800000004f0004f0),
([c7,c8,c5,a0,b0,c0,j3],0x100000005c00000000005d5e005d5e05c0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D6 : List StD := ([
([D3,f7,c7,c8,c5,a0],0x1000071800000071800000),
([l7,z4,c7,c8,c5,b0],0x100000300000000030),
([v9,h7,c7,c5,a0,b0],0x1000000000000000),
([k6,v7,c7,c8,c5,c0],0x1000019800000000000),
([s0,p9,c7,c5,a0,c0],0x100007e00000000000),
([I7,c7,c8,c5,a0,c0],0x1000000010101000000),
([J1,c7,c8,c5,a0,c0],0x100000002f002f000000),
([p5,r9,c7,c5,b0,c0],0x100007900000000000),
([J2,c7,c8,c5,b0,c0],0x10000000450000000045),
([a0o,c7,c8,c5,b0,c0],0x1000000018818900000000),
([c7,c8,c5,a0,z6,c0],0x1000000000002a002a00),
([c7,c8,c5,a0,D6,c0],0x10000000000019d0000),
([a0J,c7,c8,a0,b0,c0],0x10000000393a00393a000000),
([I1,c7,c8,a0,b0,c0],0x100000007a7b00000000),
([c7,c8,a0A,a0,b0,c0],0x10000000000019b0000),
([c7,c8,v6,a0,b0,c0],0x10000000000029000290),
([a0I,c7,c5,a0,b0,c0],0x1000000019e19f00000000),
([J0,c7,c5,a0,b0,c0],0x100000002b2c00000000),
([a0D,c7,c5,a0,b0,c0],0x100000002d0002d00000),
([J3,c7,c5,a0,b0,c0],0x1000000060060600000),
([c7,a0z,c5,a0,b0,c0],0x10000000000019a0000),
([c7,z8,c5,a0,b0,c0],0x10000000000018c18d0000),
([c7,c8,a0E,a0,b0,c0],0x1000000000002e0002e0),
([c7,u2,c5,a0,b0,c0],0x10000000000019c0000),
([c7,p6,c5,a0,b0,c0],0x1000000000001a91aa0000),
([c7,w0,c5,a0,b0,c0],0x1000000000002002020),
([c7,a0y,c5,a0,b0,c0],0x1000000000001990000),
([c7,c8,c5,z5,b0,c0],0x1000000000007f0000),
([c7,k2,c5,r8,b0,c0],0x100000000000780000),
([c7,c5,a0,z9,b0,c0],0x1000000000000000),
([c7,j5,c5,a0,s8,c0],0x1000000000000000),
([c7,c5,a0,b0,a0H,c0],0x10000000000038000380),
([c7,c8,c5,j8,f5,c0],0x10000000000018b0000),
([c7,c8,c5,b0,D7,c0],0x1000000000001a80000),
([D3,f7,c7,c8,c5,a0,c0],0x1000000071800000000000000),
([s0,f7,c7,c8,c5,a0,c0],0x1000000000000000000000),
([k6,f7,c7,c8,c5,a0,c0],0x1000000000000000000000),
([f7,c7,j5,c8,c5,a0,c0],0x1000000000000000000000),
([f7,c7,c8,c5,j8,a0,c0],0x1000000000000000000000),
([l7,k6,c7,c8,c5,b0,c0],0x1000000000000000000000),
([l7,z4,c7,c8,c5,b0,c0],0x10000000300000000000000),
([l7,r9,c7,c8,c5,b0,c0],0x1000000000000000000000),
([s0,c7,c8,c5,a0,d7,c0],0x1000000000000000000000),
([k6,c7,c8,c5,a0,d7,c0],0x1000000000000000000000),
([l7,c7,c8,c5,d8,b0,c0],0x1000000000000000000000),
([p5,p9,c7,c5,a0,b0,c0],0x1000000000000000000000),
([v9,h7,c7,c5,a0,b0,c0],0x1000000018a00000000000000),
([h7,c7,k2,c5,a0,b0,c0],0x1000000000000000000000),
([h7,c7,j5,c5,a0,b0,c0],0x1000000000000000000000),
([k6,c7,z8,c5,a0,b0,c0],0x1000000000000000000000),
([p9,c7,d1,c5,a0,b0,c0],0x1000000000000000000000),
([a0x,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([l7,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([a0d,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([a0k,c7,c8,c5,a0,b0,c0],0x1000000000007d0000000000),
([a0v,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([a0w,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([k6,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([J2,c7,c8,c5,a0,b0,c0],0x100000000000004500000000),
([a0b,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([f7,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([I7,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([J1,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([a0u,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([a0i,c7,c8,c5,a0,b0,c0],0x1000000000000000000000),
([a0a,c7,c8,c5,a0,b0,c0],0x1000000000006f0000000000),
([c7,a0r,c8,c5,a0,b0,c0],0x1000000000000000000000),
([c7,I6,c8,c5,a0,b0,c0],0x1000000000000000000000),
([k6,c7,w0,c5,a0,b0,c0],0x1000000000000000000000),
([c7,c8,a0n,c5,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0L,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0j,a0,b0,c0],0x1000000000000000000000),
([J0,c7,c5,d8,a0,b0,c0],0x1000000000000002b2c0000000),
([c7,c8,c5,d8,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0K,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0p,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c5,A0,a0,b0,c0],0x10000000000000000001ab000),
([c7,c8,c5,a0,a0C,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0,a0g,b0,c0],0x1000000000000000000000),
([l7,c7,c8,c5,r8,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0,a0c,b0,c0],0x1000000000000000000000),
([c7,c5,d8,a0,z9,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,a0q,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,a0F,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,a0e,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,I9,c0],0x1000000000000000018f00000),
([c7,c8,c5,a0,b0,a0G,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,a0l,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,a0s,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,t9,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,I4,c0],0x100000000000000007c00000),
([c7,c8,c5,a0,b0,D5,c0],0x1000000000000000000000),
([v9,c7,c5,a0,b0,s8,c0],0x1000000000000000000000),
([c7,k2,c5,a0,b0,s8,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,g0,c0],0x1000000000000000000000),
([l7,c7,c8,c5,b0,f5,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,j0,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,I5],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,I8],0x10000000000000000018e0000),
([c7,c8,c5,a0,b0,c0,a0f],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,a0B],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,a0m],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,D4],0x1000000000000000006e0000),
([c7,c8,c5,a0,b0,c0,a0h],0x1000000000000000000000),
([s0,c7,c5,a0,b0,c0,v8],0x1000000000000000000000),
([p5,c7,c5,a0,b0,c0,v8],0x1000000000000000000000),
([c7,d1,c5,a0,b0,c0,v8],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,a0t],0x1000000000000000000000),
([k6,c7,c8,c5,b0,c0,n5],0x1000000000000000000000),
([c7,c8,c5,d8,b0,c0,n5],0x1000000000000000000000),
([f7,c7,c8,c5,a0,c0,j3],0x1000000000000000000000),
([c7,c8,c5,a0,d7,c0,j3],0x1000000000000000000000),
([J3,c7,c5,a0,b0,c0,j3],0x1000000000000000000000),
([c7,p6,c5,a0,b0,c0,j3],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,j3],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D5 : List StD := ([
([J4,c7,c8,c5,c0],0x100006d000000),
([a0P,c7,c5,a0,c0],0x10000000000),
([c7,k2,v6,b0,c0],0x100000002800280),
([I3,c7,c5,b0,c0],0x100006c000000),
([f7,J6,c7,c8,c5,a0],0x1000000000000000),
([l7,J5,c7,c8,c5,b0],0x1000000000000000),
([l7,c7,c8,c5,b0,I9],0x1000000000000000),
([k6,J4,c7,c8,c5,c0],0x1000000000000000),
([k6,v7,c7,w0,c5,c0],0x1000000000000000),
([f7,c7,z8,c5,a0,c0],0x1000000000000000),
([f7,c7,p6,c5,a0,c0],0x1000000000000000),
([a0M,c7,c8,c5,a0,c0],0x1000000000000000),
([J6,c7,c8,c5,a0,c0],0x1000000000000000),
([f7,c7,c8,c5,a0,I5],0x1000000000000000),
([f7,c7,c8,c5,a0,I8],0x1000000000000000),
([l7,c7,c8,v6,b0,c0],0x1000000000000000),
([a0S,c7,c8,c5,b0,c0],0x1000000000000000),
([J5,c7,c8,c5,b0,c0],0x1000000000000000),
([l7,c7,w0,c5,b0,c0],0x1000000000000000),
([c7,z8,c5,a0,d7,c0],0x1000000000000000),
([c7,p6,c5,a0,d7,c0],0x1000000000000000),
([p5,c7,c5,a0,z6,c0],0x1000000000000000),
([c7,d1,c5,a0,z6,c0],0x1000000000000000),
([a0T,c7,c5,a0,b0,c0],0x1000000000000000),
([a0N,c7,c5,a0,b0,c0],0x1000000000000000),
([c7,c5,a0,a0O,b0,c0],0x1000000000000000),
([l7,c7,c5,z9,b0,c0],0x1000000000000000),
([p9,c7,c5,z5,b0,c0],0x1000000000000000),
([c7,c5,a0,b0,a0Q,c0],0x1000000000000000),
([c7,j5,c5,a0,I4,c0],0x1000000000000000),
([c7,c5,a0,b0,a0R,c0],0x1000000000000000),
([c7,c5,r8,b0,c0,D4],0x10000000000006b000),
([c7,c5,z5,b0,c0,v8],0x1000000000000000),
([c7,w0,c5,b0,c0,n5],0x1000000000000000),
([c7,c5,z9,b0,c0,n5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([c7,c5,z5,z6,c0],0x10000000000),
([c7,v6,b0,c0,D4],0x1000000006a00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
theorem b5_C4x0:lv true b5_T b5_t 3 b5_D3 b5_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 24 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
theorem b5_C5x0:lv true b5_T b5_t 4 b5_D4 b5_D5 0:=lF (by decide +kernel)
theorem b5_C5x1:lv true b5_T b5_t 4 b5_D4 b5_D5 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 24 b5_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  · exact b5_C5x1
  ))
theorem b5_C6x0:lv true b5_T b5_t 5 b5_D5 b5_D6 0:=lF (by decide +kernel)
theorem b5_C6x1:lv true b5_T b5_t 5 b5_D5 b5_D6 1:=lF (by decide +kernel)
theorem b5_C6x2:lv true b5_T b5_t 5 b5_D5 b5_D6 2:=lF (by decide +kernel)
theorem b5_C6x3:lv true b5_T b5_t 5 b5_D5 b5_D6 3:=lF (by decide +kernel)
theorem b5_C6x4:lv true b5_T b5_t 5 b5_D5 b5_D6 4:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 24 b5_D6 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  · exact b5_C6x1
  · exact b5_C6x2
  · exact b5_C6x3
  · exact b5_C6x4
  ))
theorem b5_C7x0:lv true b5_T b5_t 6 b5_D6 b5_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I7 : LevelN true b5_T 7 b5_D7 := levelStep b5_B b5_W b5_I6 (chunks 24 b5_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C7x0
  ))
theorem b5_C8x0:lv true b5_T b5_t 7 b5_D7 b5_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I8 : LevelN true b5_T 8 b5_D8 := levelStep b5_B b5_W b5_I7 (chunks 24 b5_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C8x0
  ))
theorem b5_L : LowN true b5_R b5_T 9 := lowSearch b5_B b5_I8 (by decide +kernel)
def b6_T : Nat := 0xfffaff00c0c00000fffaff00c0c00000
def b6_R : List Nat := [0, 1, 2, 3, 4, 5]
def b6_E : List (Nat × Nat × Nat) := [(0,48,49),(1,20,22),(2,18,22),(3,32,40),(4,6,22),(5,8,40)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0x5050505050505050,4,[1, 3, 5, 4]) := mkSlice (w:=4) b6_B b4_B b4_L (by decide +kernel)
theorem b6_S1 : SliceN true b6_R b6_T (0x8888888888888888,4,[2, 3, 5, 4]) := mkSlice (w:=3) b6_B b4_B b4_L (by decide +kernel)
theorem b6_S2 : SliceN true b6_R b6_T (0x5555000055550000,4,[1, 3, 5, 2]) := mkSlice (w:=16) b6_B b4_B b4_L (by decide +kernel)
theorem b6_S3 : SliceN true b6_R b6_T (0xff000000ff0000,4,[0, 1, 2, 5]) := mkSlice (w:=16) b6_B b4_B b4_L (by decide +kernel)
def b6_Z : List SliceD := [(0x5050505050505050,4,[1, 3, 5, 4]),(0x8888888888888888,4,[2, 3, 5, 4]),(0x5555000055550000,4,[1, 3, 5, 2]),(0xff000000ff0000,4,[0, 1, 2, 5])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,b6_S1,b6_S2,b6_S3,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x3f3aff00000000003f3aff00000000000000000000000000000000000000000000fa3f00c0c0000000fa3f00c0c00000000000000000000000000000000000000500ff0000c000000500ff0000c000000000000000000000000000000000000000500f00c0c0000000500f00c0c000000000000000000000000000000000000000100300c0c0000000100300c0c0000000000000000000000000000000000000000a010040400000000a010040400000))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := [0,1,2,3,261]
def b6_P : List Nat := []
noncomputable def b6_D6 : List StD := ([
([c7,c8,c5,a0,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D5 : List StD := ([
([z4,c7,c8,c5,b0,c0],0x1000000000000000),
([v9,c7,c5,a0,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D4 : List StD := []
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := by intro s h; cases h
theorem b6_C5x0:lv true b6_T b6_t 4 b6_D4 b6_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I5 : LevelN true b6_T 5 b6_D5 := levelStep b6_B b6_W b6_I4 (chunks 24 b6_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C5x0
  ))
theorem b6_C6x0:lv true b6_T b6_t 5 b6_D5 b6_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I6 : LevelN true b6_T 6 b6_D6 := levelStep b6_B b6_W b6_I5 (chunks 24 b6_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C6x0
  ))
theorem b6_L : LowN true b6_R b6_T 7 := lowSearch b6_B b6_I6 (by decide +kernel)
def b7_T : Nat := 0xfff08800fff08800fff08800fff08800
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaaaaaaaa,4,[1, 2, 4, 3]) := mkSlice (w:=1) b7_B b4_B b4_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 4, 3])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x77f0000077f0000077f0000077f00000000000000000000000000000000000000f7088000f7088000f7088000f7088000000000000000000000000000000000000f0080000f0080000f0080000f0080000000000000000000000000000000000003088000030880000308800003088000000000000000000000000000000000000108800001088000010880000108800))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := [0]
noncomputable def b7_D4 : List StD := ([
([c7,c8,c5,a0,b0],0x100000000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D3 : List StD := []
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := by intro s h; cases h
theorem b7_C4x0:lv true b7_T b7_t 3 b7_D3 b7_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 24 b7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  ))
theorem b7_L : LowN true b7_R b7_T 5 := lowSearch b7_B b7_I4 (by decide +kernel)
def b8_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b8_R : List Nat := [0, 1, 2]
def b8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
def b8_Z : List SliceD := []
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  intro s h; cases h
def b8_C : List (Nat × List (Nat × Nat × Nat)) := []
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := []
noncomputable def b8_D3 : List StD := ([
([c7,c8,c5],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D2 : List StD := []
theorem b8_I2 : LevelN true b8_T 2 b8_D2 := by intro s h; cases h
theorem b8_C3x0:lv true b8_T b8_t 2 b8_D2 b8_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := levelStep b8_B b8_W b8_I2 (chunks 24 b8_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C3x0
  ))
theorem b8_L : LowN true b8_R b8_T 4 := lowSearch b8_B b8_I3 (by decide +kernel)
def b9_T : Nat := 0xfefef800fefef800fefef800fefef800
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0x55555555,4,[1, 3, 2, 4]) := mkSlice (w:=0) b9_B b4_B b4_L (by decide +kernel)
theorem b9_S1 : SliceN true b9_R b9_T (0x33333333,4,[0, 3, 2, 4]) := mkSlice (w:=0) b9_B b4_B b4_L (by decide +kernel)
theorem b9_S2 : SliceN true b9_R b9_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b9_B b8_B b8_L (by decide +kernel)
def b9_Z : List SliceD := [(0x55555555,4,[1, 3, 2, 4]),(0x33333333,4,[0, 3, 2, 4]),(0xf000f00,4,[0, 1, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,b9_S1,b9_S2,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x6fe000006fe000006fe000006fe0000000000000000000000000000000000000006f8000006f8000006f8000006f800000000000000000000000000000000001010780010107800101078001010780000000000000000000000000000000000040418000404180004041800040418000000000000000000000000000000000002020800020208000202080002020800))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := [0,1,2,261]
def b9_P : List Nat := []
noncomputable def b9_D6 : List StD := ([
([c7,c8,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D5 : List StD := ([
([k6,c7,c8,c5,b0],0x10000000000),
([p9,c7,c8,c5,a0,b0],0x1000000000000000),
([m8,c7,c8,c5,a0,b0],0x1000000000000000),
([c7,c8,s7,c5,a0,b0],0x1000000000000000),
([c7,c8,c5,a0,b0,e0],0x1000000000000000),
([c7,c8,c5,a0,b0,s8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D4 : List StD := ([
([a0U,c7,c8,c5,b0],0x10000000000),
([c7,I6,c8,c5,b0],0x10000000000),
([I0,c7,c5,a0,b0],0x10000000000),
([I2,c8,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D3 : List StD := []
theorem b9_I3 : LevelN true b9_T 3 b9_D3 := by intro s h; cases h
theorem b9_C4x0:lv true b9_T b9_t 3 b9_D3 b9_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := levelStep b9_B b9_W b9_I3 (chunks 24 b9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C4x0
  ))
theorem b9_C5x0:lv true b9_T b9_t 4 b9_D4 b9_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := levelStep b9_B b9_W b9_I4 (chunks 24 b9_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C5x0
  ))
theorem b9_C6x0:lv true b9_T b9_t 5 b9_D5 b9_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN true b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 24 b9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  ))
theorem b9_L : LowN true b9_R b9_T 7 := lowSearch b9_B b9_I6 (by decide +kernel)
def b10_T : Nat := 0xfffec000fffec000fffec000fffec000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0x55555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) b10_B b0_B b0_L (by decide +kernel)
def b10_Z : List SliceD := [(0x55555555,6,[1, 2, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ffe00003ffe00003ffe00003ffe000000000000000000000000000000000000013ec000013ec000013ec000013ec000000000000000000000000000000000000012c0000012c0000012c0000012c000000000000000000000000000000000000004c0000004c0000004c0000004c0000000000000000000000000000000000000024000000240000002400000024000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D6 : List StD := ([
([c7,c8,c5,a0,b0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D5 : List StD := []
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := by intro s h; cases h
theorem b10_C6x0:lv true b10_T b10_t 5 b10_D5 b10_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN true b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 24 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
theorem b10_L : LowN true b10_R b10_T 7 := lowSearch b10_B b10_I6 (by decide +kernel)
def b11_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b11_R : List Nat := [0, 1, 2, 3]
def b11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b11_B b8_B b8_L (by decide +kernel)
def b11_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := [0]
noncomputable def b11_D4 : List StD := ([
([c7,c8,c5,a0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D3 : List StD := []
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := by intro s h; cases h
theorem b11_C4x0:lv true b11_T b11_t 3 b11_D3 b11_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 24 b11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  ))
theorem b11_L : LowN true b11_R b11_T 5 := lowSearch b11_B b11_I4 (by decide +kernel)
def b12_T : Nat := 0xfff0c800fff0c800fff0c800fff0c800
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,4,20)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b12_B b11_B b11_L (by decide +kernel)
def b12_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37f0000037f0000037f0000037f00000000000000000000000000000000000000f30c8000f30c8000f30c8000f30c8000000000000000000000000000000000000f0480000f0480000f0480000f04800000000000000000000000000000000000030c8000030c8000030c8000030c8000000000000000000000000000000000000104800001048000010480000104800))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0]
noncomputable def b12_D5 : List StD := ([
([c7,c8,c5,a0,b0],0x10000101001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D4 : List StD := []
theorem b12_I4 : LevelN true b12_T 4 b12_D4 := by intro s h; cases h
theorem b12_C5x0:lv true b12_T b12_t 4 b12_D4 b12_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN true b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 24 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
theorem b12_L : LowN true b12_R b12_T 6 := lowSearch b12_B b12_I5 (by decide +kernel)
def b13_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
def b13_Z : List SliceD := []
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  intro s h; cases h
def b13_C : List (Nat × List (Nat × Nat × Nat)) := []
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xecc00000ecc00000ecc00000ecc000000000000000000000000000000000000320cf000320cf000320cf000320cf000000000000000000000000000000000001200f0001200f0001200f0001200f0000000000000000000000000000000000004cc300004cc300004cc300004cc30000000000000000000000000000000000002441000024410000244100002441000))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := []
noncomputable def b13_D4 : List StD := ([
([c7,c8,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D3 : List StD := []
theorem b13_I3 : LevelN true b13_T 3 b13_D3 := by intro s h; cases h
theorem b13_C4x0:lv true b13_T b13_t 3 b13_D3 b13_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 24 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
theorem b13_L : LowN true b13_R b13_T 5 := lowSearch b13_B b13_I4 (by decide +kernel)
def b14_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b14_R : List Nat := [0, 1, 2, 3]
def b14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b14_B b8_B b8_L (by decide +kernel)
def b14_Z : List SliceD := [(0xff,4,[0, 1, 2])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x17001700170017001700170017001700000000000000000000000000000000000160016001600160016001600160016000000000000000000000000000000000004800480048004800480048004800480000000000000000000000000000000000280028002800280028002800280028))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D4 : List StD := ([
([c7,c8,c5,a0],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D3 : List StD := []
theorem b14_I3 : LevelN true b14_T 3 b14_D3 := by intro s h; cases h
theorem b14_C4x0:lv true b14_T b14_t 3 b14_D3 b14_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := levelStep b14_B b14_W b14_I3 (chunks 24 b14_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C4x0
  ))
theorem b14_L : LowN true b14_R b14_T 5 := lowSearch b14_B b14_I4 (by decide +kernel)
def b15_T : Nat := 0xfffffec0fffffec0fffffec0fffffec0
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b15_B b14_B b14_L (by decide +kernel)
def b15_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x13f0000013f0000013f0000013f00000000000000000000000000000000000000013e0000013e0000013e0000013e0000000000000000000000000000000000000012c0000012c0000012c0000012c000000000000000000000000000000000000004c0000004c0000004c0000004c00000000000000000000000000000000000000240000002400000024000000240))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D5 : List StD := ([
([c7,c8,c5,a0,b0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D4 : List StD := []
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := by intro s h; cases h
theorem b15_C5x0:lv true b15_T b15_t 4 b15_D4 b15_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 24 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
theorem b15_L : LowN true b15_R b15_T 6 := lowSearch b15_B b15_I5 (by decide +kernel)
def b16_T : Nat := 0xfac00000fac00000fac00000fac00000
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
def b16_Z : List SliceD := []
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  intro s h; cases h
def b16_C : List (Nat × List (Nat × Nat × Nat)) := []
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfac00000fac00000fac00000fac00000000000000000000000000000000000003ac000003ac000003ac000003ac000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a400000))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := []
noncomputable def b16_D4 : List StD := ([
([c7,c8,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D3 : List StD := []
theorem b16_I3 : LevelN true b16_T 3 b16_D3 := by intro s h; cases h
theorem b16_C4x0:lv true b16_T b16_t 3 b16_D3 b16_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I4 : LevelN true b16_T 4 b16_D4 := levelStep b16_B b16_W b16_I3 (chunks 24 b16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C4x0
  ))
theorem b16_L : LowN true b16_R b16_T 5 := lowSearch b16_B b16_I4 (by decide +kernel)
def b17_T : Nat := 0xffecf000ffecf000ffecf000ffecf000
def b17_R : List Nat := [0, 1, 2, 3, 4]
def b17_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0x33333333,5,[0, 2, 4, 3]) := mkSlice (w:=0) b17_B b11_B b11_L (by decide +kernel)
def b17_Z : List SliceD := [(0x33333333,5,[0, 2, 4, 3])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfec00000fec00000fec00000fec000000000000000000000000000000000000130cf000130cf000130cf000130cf000000000000000000000000000000000000120f0000120f0000120f0000120f00000000000000000000000000000000000004c3000004c3000004c3000004c30000000000000000000000000000000000000241000002410000024100000241000))
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := [0]
noncomputable def b17_D5 : List StD := ([
([c7,c8,c5,a0,b0],0x10000101001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D4 : List StD := []
theorem b17_I4 : LevelN true b17_T 4 b17_D4 := by intro s h; cases h
theorem b17_C5x0:lv true b17_T b17_t 4 b17_D4 b17_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I5 : LevelN true b17_T 5 b17_D5 := levelStep b17_B b17_W b17_I4 (chunks 24 b17_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C5x0
  ))
theorem b17_L : LowN true b17_R b17_T 6 := lowSearch b17_B b17_I5 (by decide +kernel)
def b18_T : Nat := 0xfffffff0fffffaf0eeeacc0000000000
def b18_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b18_E : List (Nat × Nat × Nat) := [(0,48,49),(1,40,42),(2,50,54),(3,34,42),(4,33,49),(5,10,42),(6,4,68)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[1, 0, 3, 5, 4, 6]) := mkSlice (w:=0) b18_B b5_B b5_L (by decide +kernel)
theorem b18_S1 : SliceN true b18_R b18_T (0xffff0000ffff0000ffff0000ffff,7,[0, 1, 5, 2, 3, 6]) := mkSlice (w:=0) b18_B b6_B b6_L (by decide +kernel)
theorem b18_S2 : SliceN true b18_R b18_T (0x220022002200220022002200220022,4,[2, 5, 4, 6]) := mkSlice (w:=1) b18_B b4_B b4_L (by decide +kernel)
theorem b18_S3 : SliceN true b18_R b18_T (0xaaaa0000aaaa0000aaaa0000aaaa,5,[1, 5, 2, 3, 6]) := mkSlice (w:=1) b18_B b7_B b7_L (by decide +kernel)
theorem b18_S4 : SliceN true b18_R b18_T (0x55555555000000005555555500000000,7,[2, 4, 3, 1, 6]) := mkSlice (w:=32) b18_B b9_B b9_L (by decide +kernel)
theorem b18_S5 : SliceN true b18_R b18_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[0, 3, 4, 6, 5]) := mkSlice (w:=2) b18_B b2_B b2_L (by decide +kernel)
theorem b18_S6 : SliceN true b18_R b18_T (0x33003300330033003300330033003300,7,[2, 0, 4, 5, 6]) := mkSlice (w:=8) b18_B b10_B b10_L (by decide +kernel)
theorem b18_S7 : SliceN true b18_R b18_T (0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 5, 2, 4, 6]) := mkSlice (w:=2) b18_B b12_B b12_L (by decide +kernel)
theorem b18_S8 : SliceN true b18_R b18_T (0xcccc0000cccc0000cccc0000cccc,5,[0, 2, 5, 3, 6]) := mkSlice (w:=2) b18_B b13_B b13_L (by decide +kernel)
theorem b18_S9 : SliceN true b18_R b18_T (0xcccccccc00000000cccccccc00000000,6,[0, 2, 6, 4, 3]) := mkSlice (w:=34) b18_B b15_B b15_L (by decide +kernel)
theorem b18_S10 : SliceN true b18_R b18_T (0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 5, 6, 3]) := mkSlice (w:=0) b18_B b16_B b16_L (by decide +kernel)
theorem b18_S11 : SliceN true b18_R b18_T (0xf0f0f0f0f0f0f0f0,5,[0, 3, 1, 4, 5]) := mkSlice (w:=4) b18_B b16_B b16_L (by decide +kernel)
theorem b18_S12 : SliceN true b18_R b18_T (0xff00ff0000000000ff00ff00000000,6,[1, 0, 2, 6, 4]) := mkSlice (w:=32) b18_B b17_B b17_L (by decide +kernel)
theorem b18_S13 : SliceN true b18_R b18_T (0x5555000000000000555500000000,4,[1, 2, 6, 3]) := mkSlice (w:=32) b18_B b4_B b4_L (by decide +kernel)
theorem b18_S14 : SliceN true b18_R b18_T (0xffffffff00000000,5,[2, 0, 3, 1, 4]) := mkSlice (w:=32) b18_B b13_B b13_L (by decide +kernel)
def b18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[1, 0, 3, 5, 4, 6]),(0xffff0000ffff0000ffff0000ffff,7,[0, 1, 5, 2, 3, 6]),(0x220022002200220022002200220022,4,[2, 5, 4, 6]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[1, 5, 2, 3, 6]),(0x55555555000000005555555500000000,7,[2, 4, 3, 1, 6]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[0, 3, 4, 6, 5]),(0x33003300330033003300330033003300,7,[2, 0, 4, 5, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 5, 2, 4, 6]),(0xcccc0000cccc0000cccc0000cccc,5,[0, 2, 5, 3, 6]),(0xcccccccc00000000cccccccc00000000,6,[0, 2, 6, 4, 3]),(0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 5, 6, 3]),(0xf0f0f0f0f0f0f0f0,5,[0, 3, 1, 4, 5]),(0xff00ff0000000000ff00ff00000000,6,[1, 0, 2, 6, 4]),(0x5555000000000000555500000000,4,[1, 2, 6, 3]),(0xffffffff00000000,5,[2, 0, 3, 1, 4])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,b18_S1,b18_S2,b18_S3,b18_S4,b18_S5,b18_S6,b18_S7,b18_S8,b18_S9,b18_S10,b18_S11,b18_S12,b18_S13,b18_S14,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(11,[]),(4,[]),(1,[]),(13,[]),(14,[]),(6,[]),(3,[]),(8,[]),(7,[]),(4,[(1,3,4)]),(4,[(2,3,4)]),(5,[]),(0,[]),(0,[(3,1,2)]),(0,[(1,1,4)]),(5,[(1,0,2)]),(6,[(1,1,2)]),(0,[(3,1,4)]),(6,[(3,1,2)]),(0,[(1,1,5)]),(5,[(1,0,3)]),(6,[(1,1,4)]),(0,[(3,1,5)]),(5,[(3,0,3)]),(6,[(3,1,4)]),(0,[(0,0,3)]),(0,[(2,0,5)]),(0,[(0,2,4)]),(12,[]),(0,[(2,2,4)]),(4,[(3,1,2)]),(0,[(0,2,3)]),(0,[(0,2,5)]),(4,[(0,2,4)]),(0,[(2,2,5)]),(4,[(2,2,4)]),(0,[(0,3,4)]),(6,[(0,2,3)]),(9,[]),(6,[(3,2,3)]),(0,[(2,3,4)]),(10,[]),(6,[(0,2,4)]),(0,[(0,4,5)]),(4,[(1,1,4)]),(5,[(1,2,3)]),(6,[(1,2,4)]),(0,[(1,4,5)]),(0,[(2,4,5)]),(6,[(2,2,4)]),(4,[(3,1,4)]),(5,[(3,2,3)]),(6,[(3,2,4)]),(0,[(3,4,5)]),(0,[(0,3,5)]),(6,[(0,3,4)]),(6,[(2,3,4)]),(0,[(2,3,5)]),(4,[(1,1,2)]),(6,[(2,1,2)]),(0,[(3,1,2),(1,4,6)]),(6,[(2,1,4)]),(4,[(3,2,4)]),(0,[(3,1,2),(3,1,4)]),(7,[(3,0,3)]),(7,[(1,0,4)]),(0,[(3,1,4),(1,5,6)]),(0,[(3,1,4),(3,1,5)]),(5,[(3,0,2)]),(1,[(2,1,5)]),(0,[(1,1,5),(3,4,6)]),(6,[(1,1,4),(3,2,5)]),(0,[(0,0,3),(1,5,6)]),(0,[(0,0,3),(0,4,5)]),(0,[(0,0,3),(1,4,5)]),(0,[(0,0,3),(2,4,5)]),(0,[(0,0,3),(3,4,5)]),(6,[(1,3,4)]),(5,[(0,2,3)]),(5,[(2,2,3)]),(5,[(0,2,4)]),(7,[(0,1,3)]),(5,[(3,2,4)]),(7,[(2,1,4)]),(0,[(2,0,5),(2,3,6)]),(0,[(2,0,5),(0,3,4)]),(0,[(2,0,5),(2,3,4)]),(0,[(2,0,5),(1,4,5)]),(6,[(1,0,2)]),(4,[(1,0,2)]),(6,[(1,0,3)]),(6,[(1,2,3)]),(1,[(0,2,4)]),(0,[(0,2,3),(0,3,4)]),(4,[(2,2,4),(1,0,5)]),(6,[(3,0,4)]),(4,[(2,2,4),(1,1,5)]),(0,[(0,3,4),(1,5,6)]),(0,[(0,3,4),(3,4,5)]),(9,[(3,0,3)]),(0,[(2,3,4),(1,1,6)]),(6,[(3,2,3),(1,1,5)]),(0,[(2,3,4),(1,5,6)]),(0,[(2,3,4),(3,5,6)]),(0,[(2,3,4),(0,4,5)]),(0,[(2,3,4),(3,4,5)]),(0,[(2,3,4),(2,3,5)]),(6,[(0,2,4),(1,1,5)]),(6,[(0,2,4),(1,0,5)]),(6,[(0,2,4),(2,3,5)]),(6,[(0,2,4),(1,2,4)]),(0,[(0,4,5),(1,4,5)]),(5,[(1,2,3),(0,0,5)]),(6,[(1,2,4),(0,1,5)]),(0,[(1,4,5),(0,1,6)]),(0,[(1,4,5),(1,1,6)]),(0,[(1,4,5),(3,1,6)]),(5,[(1,2,3),(3,0,5)]),(6,[(1,2,4),(3,1,5)]),(4,[(1,1,4),(3,0,5)]),(6,[(1,2,4),(3,0,5)]),(1,[(3,3,5)]),(0,[(1,4,5),(0,2,6)]),(0,[(1,4,5),(2,2,6)]),(0,[(1,4,5),(3,4,5)]),(0,[(1,4,5),(0,3,6)]),(6,[(1,2,4),(0,3,5)]),(0,[(1,4,5),(2,3,6)]),(0,[(2,4,5),(2,3,6)]),(0,[(2,4,5),(1,5,6)]),(6,[(2,2,4),(3,2,4)]),(4,[(3,1,4),(1,3,5)]),(4,[(3,1,4),(2,3,5)]),(9,[(1,0,2)]),(6,[(0,3,4),(1,1,5)]),(0,[(0,3,5),(1,1,6)]),(6,[(0,3,4),(1,2,5)]),(0,[(2,3,5),(0,0,6)]),(5,[(3,3,4)]),(0,[(3,1,4),(1,5,6),(3,1,5)]),(0,[(3,1,4),(1,5,6),(3,1,7)]),(0,[(0,0,3),(0,4,5),(1,4,5)]),(0,[(0,0,3),(1,4,5),(3,1,7)]),(0,[(0,0,3),(1,4,5),(0,3,7)]),(5,[(0,2,3),(1,2,3)]),(12,[(2,0,3)]),(0,[(2,0,5),(1,4,5),(0,1,7)]),(0,[(2,0,5),(1,4,5),(3,1,7)]),(6,[(1,0,3),(3,2,5)]),(6,[(1,0,3),(2,3,4)]),(6,[(1,2,3),(0,2,3)]),(6,[(3,0,4),(1,2,5)]),(0,[(0,3,4),(1,5,6),(3,1,7)]),(0,[(2,3,4),(3,5,6),(1,1,7)]),(0,[(0,4,5),(1,4,5),(0,1,7)]),(0,[(0,4,5),(1,4,5),(3,6,7)]),(6,[(0,2,4),(1,2,4),(3,5,6)]),(0,[(0,4,5),(1,4,5),(3,1,7)]),(0,[(1,4,5),(0,1,6),(2,6,7)]),(0,[(1,4,5),(0,1,6),(3,4,5)]),(0,[(1,4,5),(2,2,6),(1,1,7)]),(0,[(1,4,5),(2,3,6),(1,1,7)]),(0,[(2,4,5),(1,5,6),(0,1,7)]),(6,[(2,2,4),(3,2,4),(1,5,6)]),(0,[(2,4,5),(3,4,5),(1,6,7)]),(0,[(0,0,3),(0,4,5),(1,4,5),(3,7,8)]),(5,[(0,2,3),(1,2,3),(3,5,6)]),(5,[(0,2,3),(1,2,3),(0,0,6)]),(0,[(0,4,5),(1,4,5),(0,1,7),(3,6,7)]),(0,[(0,4,5),(1,4,5),(3,1,7),(3,6,7)]),(0,[(0,4,5),(1,4,5),(3,6,7),(0,1,8)]),(0,[(0,4,5),(1,4,5),(3,6,7),(3,1,8)]),(5,[(2,2,3),(3,2,3),(1,5,6)])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(50,0),(0,44)],0x50f110533ffaf0eeeac00000000000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000111533f0fffffaf000000000000000000000000000000000000000000000000000000500111532f0eeeacc000000000000000000000000000000000000000000000f0000050f101022eacc00000000000000000000000000000000000000000000000f0000050a100422cc000000000000000000000000000000000000000000000000f0000050f000420c00000000000000000000000000000000000000000000000030000010304440cc0000000000000000000000000000000000000000000000001000000a10222a440000000000))
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,261]
def b18_P : List Nat := [45,12,13,29,46,120,47,39,70,42,57,52,27,93,50,51,56,53,156,121,48,118,157,122,84,117,40,59,90,101,54,82,112,111,38,36,78,100,35,83,31,49,110,58,131,26,32,20,41,134,95,16,15,21,43,30,109,65,85,96,44,24,23,34,33,55,37,167,127,91,115,14,92,119,135,18,155,73,113,151,114,136,138,102,28,166,169,170,171,172,71,144,145,81,150,97,164,132,133,62,66,67,75,76,80,98,104,108,126,139,17,22,25,168,173,140,141,142,143,146,147,148,149,152,153,154,158,159,160,161,162,163,165,60,61,63,64,68,69,72,74,77,79,86,87,88,89,94,99,103,105,106,107,116,123,124,125,128,129,130,137,19]
noncomputable def b18_D10 : List StD := ([
([c7,c8,c5,a0,b0,c0,c6],0x10000000303030302020200300000302)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D9 : List StD := ([
([f8,c7,c5,a0,b0,c0,c6],0x100000001d01d01d00000021d0200000),
([h7,c7,c5,a0,b0,c0,c6],0x100000002002000000020020020),
([c7,d1,c5,a0,b0,c0,c6],0x100000005e0025e000000000000),
([c7,c5,a0,b0,c0,c6,c9],0x1002002000200002020202002000002),
([n8,c7,c8,c5,a0,b0,c0,c6],0x10400400004f04f04f00000004c04c04c004f000400034f00),
([i4,c7,c8,c5,a0,b0,c0,c6],0x100001f01f005a05a05a05a01f01f001f05a0000000000035a00),
([g5,c7,c8,c5,a0,b0,c0,c6],0x100001b4001b405c05c05c05c01b18001b1801b05c00000000001b405c02181b0),
([k6,c7,c8,c5,a0,b0,c0,c6],0x1040040000780780780000000590590590078000400037800),
([f7,c7,c8,c5,a0,b0,c0,c6],0x100003b4003b4069006906903b18003b1803b06900000000003b40690183b0),
([f6,c7,c8,c5,a0,b0,c0,c6],0x100002a02a02a003f03f03f01c2a01c2a01c2a02a03f0280280280282a03f0281c2a00002a033f021c2a028),
([n7,c7,c8,c5,a0,b0,c0,c6],0x100000001980019800000000000000000319800),
([m8,c7,c8,c5,a0,b0,c0,c6],0x100002ca00019c00019c000000000019c000000319c00),
([m9,c7,c8,c5,a0,b0,c0,c6],0x100001e9001e90007f07f07e007e007f0000000000037f020),
([c7,c8,c5,j8,a0,b0,c0,c6],0x104000000040001ad01ad00031ad0000000000000),
([c7,c8,c5,d8,a0,b0,c0,c6],0x1000000000005f005f0035f0000000000000),
([c7,c8,c5,i6,a0,b0,c0,c6],0x10004000004000018901890018900000200188018801880001890),
([c7,c8,c5,a0,d7,b0,c0,c6],0x100000004b4000018b0018b018b018b04b000044b018b0000000),
([c7,c8,c5,a0,d3,b0,c0,c6],0x100000006f06f00007d0037d01a06f06f00206f01a0000000),
([c7,c8,c5,a0,b0,e0,c0,c6],0x100000001df0001df06d006d06d06d06c0006c006d0000000),
([c7,c8,c5,a0,b0,e5,c0,c6],0x1000000029400294029400018a018a018a0291800229180291801842901818a0000000),
([c7,c8,c5,a0,b0,c0,c6,d4],0x1000000001e8001e80680680068068006e006e0068000000680),
([c7,c8,c5,a0,b0,c0,c6,d0],0x100101000107070170702d02d02d02d02d05705701570570702d010101010170152d0157)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D8 : List StD := ([
([i4,f6,c7,c8,c5,a0,c0],0x105d01a01a05d05d05d0000005d005d0000000),
([n9,c7,c8,c5,a0,b0,c6],0x1005b00001a05b005b05b000000005b01a05b0),
([K0,c7,c8,c5,b0,c0,c6],0x1000001a00040000000000000),
([e7,c7,c8,a0,b0,c0,c6],0x10602d38038602c062c0382c052c0652c03852c02c06060386062c0652c00602d02c052c06),
([f2,c8,c5,a0,b0,c0,c6],0x101001019a019a019a03a03a03a03a02e02e02e003a01010003a0),
([c7,c8,w2,a0,b0,c0,c6],0x1040040007c0040007c07c0007c06b06b06b006b0),
([j1,c8,c5,a0,b0,c0,c6],0x100001ac001ac03e003e03e04e004e003e000003e0),
([c7,c8,a0,i7,b0,c0,c6],0x10400001a0000002ab04000000000),
([c7,c8,a0,f3,b0,c0,c6],0x103d003d005f000018e0018e03d0018e003d03d03d03d00),
([c7,c8,c5,a0,d3,c0,d0],0x100004a04a0049049004904a04a004a049000000),
([c8,c5,a0,b0,d6,c0,c6],0x100000001dc01dc00001a0001a000000),
([c7,c8,a0,b0,d2,c0,c6],0x10001a00007907901a00790790790079000000),
([c7,c5,a0,b0,m0,c0,c6],0x100180000000007b007b07b0000000),
([c7,c5,a0,b0,e9,c0,c6],0x100290000180290029029020020202000000),
([c8,c5,a0,b0,c0,d9,c6],0x1000000019b00019b001aa001aa019b06a0006a006a),
([c7,c5,a0,b0,c0,c6,l9],0x100000004d04d004d020200202000000),
([c7,c5,a0,b0,c0,c6,g6],0x100001800018000018019e0019e0000000),
([g5,f7,c7,c8,c5,a0,b0,c6],0x1000002b90000000000000390000000000),
([g5,c7,c8,c5,d8,a0,b0,c6],0x10001b3903903900001b3903901b390000000000001e00001b390),
([c7,c8,c5,d8,a0,d7,b0,c6],0x101e01e004b4801e01e001e4801e0001e2ac004b4804804b48000000000000),
([i4,f6,c7,c8,c5,a0,c0,c6],0x1005d000005d000000000000000000000),
([f7,f6,c7,c8,c5,a0,c0,c6],0x100000000000000000002b800000000280),
([f6,c7,c8,c5,a0,d7,c0,c6],0x1000000000000000000000000002ad00),
([g5,c7,c8,c5,a0,b0,e5,c6],0x100000400000000000000000000000),
([f8,i4,c7,c5,a0,b0,c0,c6],0x1001900000000000000190190001d0001f01f00002),
([u4,g5,c7,c5,a0,b0,c0,c6],0x100000390001de000000000001b021de00180180018018001b),
([s1,g5,c7,c5,a0,b0,c0,c6],0x1000001b0001ab0000000000001ab001b01b000001b),
([f8,g5,c7,c5,a0,b0,c0,c6],0x1000001b000000000000019001d001b01b00000),
([f8,f7,c7,c5,a0,b0,c0,c6],0x1000190000002a900000000190001d0058003b00003b),
([f8,f6,c7,c5,a0,b0,c0,c6],0x10019000000000000000000001c0000002a),
([i4,h7,c7,c5,a0,b0,c0,c6],0x10000000001d90000000000000000021d900),
([f6,h7,c7,c5,a0,b0,c0,c6],0x1000000000000000001c0000000001c02801c),
([f8,m8,c7,c5,a0,b0,c0,c6],0x1000000000000000000001d00000000),
([f8,m9,c7,c5,a0,b0,c0,c6],0x1000000000000000000190000000000),
([m9,a0Z,c7,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f7,c7,c8,c5,a0,d3,c0,c6],0x10000000002af0000000000000000000),
([f6,c7,E3,c5,a0,b0,c0,c6],0x1001900000000000000000000000001c01cb),
([n7,m8,c8,c5,a0,b0,c0,c6],0x1000000000007a00000000000000029900),
([m8,m9,c8,c5,a0,b0,c0,c6],0x10000000000000000000029a00000000),
([i4,c7,d1,c5,a0,b0,c0,c6],0x10000000001d8001f0000000000000005e1d801f0),
([f6,c7,d1,c5,a0,b0,c0,c6],0x10000000000001c000000000000005e29e0180),
([k9,c7,c8,c5,a0,b0,c0,c6],0x10000000001db000100000000000100031db001),
([E0,c7,c8,c5,a0,b0,c0,c6],0x100000000000000000000000000300),
([a0W,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([E2,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([n9,c7,c8,c5,a0,b0,c0,c6],0x1000005b0001a00005b00000000000000300),
([f6,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([A1,c7,c8,c5,a0,b0,c0,c6],0x10002800029c0001bb000280000000000028000300),
([a1a,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([J8,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([a17,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f2,c7,c8,c5,a0,b0,c0,c6],0x1000000000000100001010003a0001000300),
([c7,a19,c8,c5,a0,b0,c0,c6],0x1000000000000000004c0003004c04c00000),
([c7,K1,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f7,j1,c8,c5,a0,b0,c0,c6],0x10000000003e00000000000000001ac03e04e0),
([c7,a18,c8,c5,a0,b0,c0,c6],0x10000000000000000059000300590590005900),
([c7,a0X,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([c7,A5,c8,c5,a0,b0,c0,c6],0x1000000000000280000028000300000000),
([c7,D9,c8,c5,a0,b0,c0,c6],0x10000000000000000000000002980000),
([f6,c7,q3,c5,a0,b0,c0,c6],0x1000000000000001c01c00000000002a001c01ca),
([m9,c7,a0Y,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,t7,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,u3,b0,c0,c6],0x100000188000000000300000000000000),
([f8,c7,c5,a0,d7,b0,c0,c6],0x1000190190190004b00000192a801d00000000004b04b000),
([c7,c8,c5,a0,A6,b0,c0,c6],0x10000000000000030000000002800000),
([f8,c7,c5,a0,d3,b0,c0,c6],0x10019000019000000001d000000000006f000),
([h7,c7,c5,a0,d3,b0,c0,c6],0x100000000000000229f00000000000000),
([c7,d1,c5,a0,d3,b0,c0,c6],0x10000000000400005e29d0000018000000000),
([c7,c8,c5,a0,b0,A2,c0,c6],0x10004004000000003002a02a02a02a00000001c8000),
([c7,c8,c5,a0,b0,a1b,c0,c6],0x100000000000003000000000000000),
([c7,c8,c5,a0,b0,J9,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,J7,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,D8,c0,c6],0x10003c003c000000003028f0028e03c000003c0400000),
([c7,c8,c5,a0,b0,w1,c0,c6],0x1000100000000003000010000010100000),
([c7,c8,c5,a0,b0,n0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([f8,c7,c5,a0,b0,e0,c0,c6],0x100000000000001d000000000000000),
([c7,c8,c5,a0,b0,j0,c0,c6],0x103c001e199003c1e00000000300199019903c019900000003c000),
([c7,c8,c5,a0,b0,k8,c0,c6],0x10004000070700000300070700000000000),
([f8,c7,c5,a0,b0,e5,c0,c6],0x10000001900000000000000002900290000),
([A7,c7,c5,a0,b0,e5,c0,c6],0x1000000000000000000000000290000),
([c7,c8,c5,a0,b0,A4,c0,c6],0x10000000000000302bf00000000000000),
([c7,c8,c5,a0,b0,f9,c0,c6],0x10100001000100000301dd000118d00000000000),
([c8,c5,a0,b0,e5,c0,d9,c6],0x10000000000000019b000000000006a000),
([c7,c5,a0,b0,e5,c0,m6,c6],0x100000290000000002900000000000000),
([c7,c8,c5,a0,b0,c0,k5,c6],0x10010000100002c900300000010000000000),
([c7,c8,c5,a0,b0,c0,c6,E1],0x1004000000000300001f001f01f0000000000),
([c7,c8,c5,a0,b0,c0,c6,A3],0x10000000000030002ae00000000000000),
([c7,c8,c5,a0,b0,c0,c6,a0V],0x1004000000001cc030000001cc040000000000),
([c7,c8,c5,a0,b0,c0,c6,o6],0x10010000000001ce00000001000010101001011ce0),
([f8,c7,c5,a0,b0,c0,c6,d4],0x100001900000001d00000000000000000),
([n7,c8,c5,a0,b0,c0,c6,d4],0x1000000000000000001cd00000000000),
([m9,c8,c5,a0,b0,c0,c6,d4],0x10000000000000000000000000000),
([c8,c5,a0,b0,e0,c0,c6,d4],0x10000000000000000000000000000),
([i4,c7,c5,a0,b0,c0,c6,c9],0x101f0000000000000000000000000020),
([g5,c7,c5,a0,b0,c0,c6,c9],0x101b018000001800390018000000000000000020),
([f7,c7,c5,a0,b0,c0,c6,c9],0x105800058000580000580005800000000180000020),
([f6,c7,c5,a0,b0,c0,c6,c9],0x101c0000001c00001c000000000001c000000),
([m8,c7,c5,a0,b0,c0,c6,c9],0x1000000000000000000007a029b00000020),
([m9,c7,c5,a0,b0,c0,c6,c9],0x100000007e00007e000000000007e000000),
([c7,c5,a0,d7,b0,c0,c6,c9],0x10000000000000480000001be0200000000),
([c7,c5,a0,d3,b0,c0,c6,c9],0x100000000000000000000200000000),
([c7,c5,a0,b0,e0,c0,c6,c9],0x100006c00000006c000006c0002000000000),
([c7,c5,a0,b0,e5,c0,c6,c9],0x1029000180000000180000018000000000000),
([c7,c5,a0,b0,c0,c6,d4,c9],0x1000000000006e000006e02000006e000001cd0),
([f6,c7,c8,c5,a0,c0,c6,d0],0x100000002bd000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,q1],0x100400000000030000007070000000000),
([c7,c8,c5,a0,b0,c0,c6,m5],0x1000400000004d0300004d004d04d0000000000),
([c7,c8,c5,a0,b0,c0,c6,j6],0x1001010000001001da0001da0000100001000000),
([e7,c7,c8,a0,b0,c0,c6,d0],0x10380600038002c000052c0000060000002d000000),
([f8,c7,c5,a0,b0,c0,c6,d0],0x10190000190000001d2aa000000000002050707000),
([h7,c7,c5,a0,b0,c0,c6,d0],0x100100000000050005001000000505050000),
([c7,c8,c5,a0,d3,c0,c6,d0],0x1000000004a000490000004a00000000000),
([f2,c8,c5,a0,b0,c0,c6,d0],0x10010000019a00003a0003a002e0000001000000),
([c7,d1,c5,a0,b0,c0,c6,d0],0x10010000000001cf0001cf007070500001000000),
([e8,c8,c5,a0,b0,c0,c6,d0],0x1001000001a9000018f00018f0019f1a9001000010000001),
([c7,c8,c5,a0,b0,c0,c6,d0],0x10000000000032c800000000000000000),
([c7,c8,c5,a0,b0,c0,c6,l8],0x10010000000003000000010000000000),
([c7,c5,a0,b0,c0,c6,c9,d0],0x10007005000500005000050500000000000),
([n8,i4,c7,c8,c5,a0,b0,c0,c6],0x100001f000000000000000000000000000005a000),
([k9,g5,c7,c8,c5,a0,b0,c0,c6],0x101000000000000000000000000000000005c000),
([K3,g5,c7,c8,c5,a0,b0,c0,c6],0x1000000000000000000000000000000000000),
([i4,g5,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000001f000000000),
([k9,f7,c7,c8,c5,a0,b0,c0,c6],0x10001000000000000000000000000010000069000),
([n8,f6,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000000003f000),
([k6,f6,c7,c8,c5,a0,b0,c0,c6],0x1000000000000000000000000000000000000),
([E2,f7,c7,c8,c5,a0,b0,c0,c6],0x1000000000000000000000000000028000000583b00),
([f7,f6,c7,c8,c5,a0,b0,c0,c6],0x1000000000000000000000000000583b00000000280),
([f6,n7,c7,c8,c5,a0,b0,c0,c6],0x100000000000000000002800000000000000000),
([f6,c7,A5,c8,c5,a0,b0,c0,c6],0x1000000000000000000000000000000000000),
([f6,c7,c8,c5,E4,a0,b0,c0,c6],0x10000000000000003f000000000000000000000),
([i4,c7,c8,c5,d8,a0,b0,c0,c6],0x10000000000000005a0000000000000001e000000),
([f6,c7,c8,c5,d8,a0,b0,c0,c6],0x10000000000000003f000000000000000000000),
([i4,c7,c8,c5,i6,a0,b0,c0,c6],0x100001f00000000000000001f0000000000000000),
([n8,c7,c8,c5,a0,d3,b0,c0,c6],0x1000004c0000000004f000000000004c0000000007d00),
([c7,c8,c5,d8,a0,d3,b0,c0,c6],0x10001e00000000000000005f007d000000000000000),
([f6,c7,c8,c5,a0,b0,e0,c0,c6],0x1000000000000000000000000000000000006c0),
([i4,c7,c8,c5,a0,b0,e5,c0,c6],0x10000000000000000001f000000000000000000),
([K2,c7,c8,c5,a0,b0,e5,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,b0,e5,c0,k5,c6],0x100100000000000000000000000000000010000),
([f6,c7,c8,c5,a0,b0,c0,c6,d4],0x1000000000000000000000000000000000006e0),
([w3,c7,c8,c5,a0,b0,c0,c6,d0],0x10000000700002bc000000000000000000000002d001),
([k9,c7,c8,c5,a0,b0,c0,c6,d0],0x10010000000002be0000000000010000000000002d001),
([n8,c7,c8,c5,a0,b0,c0,c6,d0],0x10000000070004f000000000004c0000000000002d00),
([g5,c7,c8,c5,a0,b0,c0,c6,d0],0x10001000000005c000000000000000000000000570),
([k6,c7,c8,c5,a0,b0,c0,c6,d0],0x10000000000078000000000005900000000000000),
([f7,c7,c8,c5,a0,b0,c0,c6,d0],0x1000000000006900000000000000000000000001),
([f6,c7,c8,c5,a0,b0,c0,c6,d0],0x1000000000003f000000000000000000000000570),
([n7,c7,c8,c5,a0,b0,c0,c6,d0],0x10000000000019800000000000000010000000000),
([m9,c7,c8,c5,a0,b0,c0,c6,d0],0x1000000000007f0000000000001000000000000570),
([f2,c7,c8,c5,a0,b0,c0,c6,d0],0x1000000000003a00000000000100000000000000),
([c7,c8,c5,d8,a0,b0,c0,c6,d0],0x1000000000100000005f000002d000000000000000),
([c7,c8,c5,i6,a0,b0,c0,c6,d0],0x1000000007000000001890000000000057001880000000),
([c7,c8,c5,q2,a0,b0,c0,c6,d0],0x1000000070000000002bb00000000000000000000),
([c7,c8,c5,a0,b0,e0,c0,c6,d0],0x100000000000000006d00000000000000000000),
([c7,c8,c5,a0,b0,e5,c0,c6,d0],0x10001000000000000018a00000000057000000010000),
([c7,c8,c5,a0,b0,f9,c0,c6,d0],0x1001000000000000001dd000000000000010000000),
([c7,c8,c5,a0,b0,c0,c6,d4,d0],0x1000000000000000068000000000000000100000),
([c7,c8,c5,a0,b0,c0,c6,d0,l8],0x100000000000000002d02ba00000000000001000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D7 : List StD := ([
([e6,c7,c8,c5,a0,c0],0x102f02b02b02f02f02b0000002f02b02f0),
([g5,J8,c7,c8,c5,a0,b0],0x1000000000000000000000),
([g5,c7,c8,c5,a0,b0,J9],0x1000000000000000000000),
([f8,i4,f6,c7,c5,a0,c0],0x100000000000000019000000),
([i4,f6,h7,c7,c5,a0,c0],0x1000000000000000000000),
([i4,f6,c7,E3,c5,a0,c0],0x100000000000000000000019),
([i4,f6,c7,d1,c5,a0,c0],0x1000000000000000000000),
([f6,e6,c7,c8,c5,a0,c0],0x1000000000000028d00001c9001c900),
([i4,f6,c7,q3,c5,a0,c0],0x1000000000000000000000),
([f8,n9,c7,c5,a0,b0,c6],0x1000000000000000000000),
([a1G,n9,c7,c5,a0,b0,c6],0x1000000000000000000000),
([a1F,n9,c7,c5,a0,b0,c6],0x1000000000000000000000),
([n9,h7,c7,c5,a0,b0,c6],0x1000000000000000000000),
([n9,c7,d1,c5,a0,b0,c6],0x1000000000000000000000),
([a1i,c7,c8,c5,a0,b0,c6],0x1000000000000000000000),
([a1p,c7,c8,c5,a0,b0,c6],0x1000000000000000000000),
([a1f,c7,c8,c5,a0,b0,c6],0x1000000000000000000000),
([g5,j1,c8,c5,a0,b0,c6],0x1000000000000000000000),
([g5,c7,c8,a0,f3,b0,c6],0x1000001bf39000000000003d0000391bf0),
([c7,c8,c5,a0,d7,j0,c6],0x1001e0400000001a84801a8480481a8000000000),
([e6,c7,c8,c5,a0,c0,c6],0x1002f000002f0000000000002b00),
([f6,c7,c8,c5,a0,c0,A3],0x1000000000000000000000),
([i4,f6,c7,c5,a0,c0,c9],0x1000000000000000000000),
([e6,c7,c8,c5,a0,c0,d0],0x1002f002b0002f0000000000002b00),
([f8,K0,c7,c5,b0,c0,c6],0x1000000000000000000000),
([f8,e7,c7,a0,b0,c0,c6],0x10000000000000000502c0000),
([e7,h7,c7,a0,b0,c0,c6],0x100000000000505000000000),
([e7,f2,c8,a0,b0,c0,c6],0x1000000000000000000000),
([e7,c7,d1,a0,b0,c0,c6],0x100000002c050000000000000),
([e7,e8,c8,a0,b0,c0,c6],0x100000000600000006000000),
([A8,c7,c8,a0,b0,c0,c6],0x10000000060000000000000),
([E6,c7,c8,a0,b0,c0,c6],0x10000000060000000000000),
([e7,c7,c8,a0,b0,c0,c6],0x1000000000000000000000),
([K4,c7,c8,a0,b0,c0,c6],0x10000000060000000000000),
([g5,c7,c5,a0,b0,m0,c6],0x1000000000000000000000),
([g5,c7,c5,a0,b0,e9,c6],0x1000000000000000000000),
([c7,d1,c5,a0,b0,f9,c6],0x10000000001bc0018d0000000000),
([f8,f2,c5,a0,b0,c0,c6],0x1000000000000000000000),
([h7,f2,c5,a0,b0,c0,c6],0x100000000000000002e00000),
([a1l,c7,c5,a0,b0,c0,c6],0x1000000000000000000000),
([a1k,c7,c5,a0,b0,c0,c6],0x1000000000000000000000),
([f8,j1,c5,a0,b0,c0,c6],0x1000000000000000000000),
([f2,d1,c5,a0,b0,c0,c6],0x10000000000001000000000),
([L6,c8,c5,a0,b0,c0,c6],0x1000000000007a07a000000000),
([A9,c8,c5,a0,b0,c0,c6],0x10000000000001000000000),
([f2,c8,c5,a0,b0,c0,c6],0x10000000000001000000000),
([p7,c8,c5,a0,b0,c0,c6],0x10000000000001000000000),
([c7,c8,o8,a0,b0,c0,c6],0x10000000000006000000000),
([L7,c8,c5,a0,b0,c0,c6],0x1000000000000000000000),
([c7,c5,a0,d7,b0,e9,c6],0x10001800000000001be00000000),
([c7,c5,a0,a1m,b0,c0,c6],0x1000000000000000000000),
([m9,c8,c5,a0,b0,c0,o6],0x100000001ec000001000000000),
([D9,c8,c5,a0,b0,c0,d4],0x1000000000000000000000),
([e7,c7,c8,a0,d3,c0,d0],0x100000000000000004900000),
([h7,c7,c5,a0,d3,c0,d0],0x100000001bd00000000000000),
([f2,c8,c5,a0,d3,c0,d0],0x100000001ff00000000000000),
([c7,d1,c5,a0,d3,c0,d0],0x100000001ee00000000000000),
([e8,c8,c5,a0,d3,c0,d0],0x1000000019d00000000000000),
([c7,c5,a0,b0,a1j,c0,c6],0x1000000000000000000000),
([m8,c8,c5,a0,D8,c0,c6],0x1000000000007a03c000000000),
([m8,c8,c5,a0,w1,c0,c6],0x10000000000001000000000),
([f8,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([h7,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([d1,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,a1o,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,n0,c0,d4],0x1000000000000000000000),
([f7,c7,c8,a0,d2,c0,c6],0x1000000000000000000000),
([f8,c7,a0,b0,d2,c0,c6],0x1000000000000000000000),
([h7,c7,a0,b0,d2,c0,c6],0x1000000000000000000000),
([c7,d1,a0,b0,d2,c0,c6],0x1000000000000000000000),
([g5,c8,c5,a0,b0,d9,c6],0x1000000000000000000000),
([f8,c5,a0,b0,c0,d9,c6],0x1000000000000000000000),
([A7,c5,a0,b0,c0,d9,c6],0x1000000000000000000000),
([c8,c5,a0,b0,c0,E7,c6],0x1000000000000000000000),
([c5,a0,b0,c0,d9,m6,c6],0x1000000000000000000000),
([n9,c7,c5,a0,b0,c6,c9],0x1000000000000000000000),
([e7,c7,a0,b0,c0,c6,c9],0x10505000005000000000500000),
([f2,c5,a0,b0,c0,c6,c9],0x1002e000002e00002e0000000000),
([j1,c5,a0,b0,c0,c6,c9],0x100000004e00004e0000000000),
([c5,a0,b0,d6,c0,c6,c9],0x1000000000000000000000),
([c7,a0,b0,d2,c0,c6,c9],0x1000000000000000000000),
([c5,a0,b0,c0,d9,c6,c9],0x1000000000006a000006a00000),
([c7,c5,a0,d3,c0,c9,d0],0x1000000000001bd0000000000),
([c7,c8,a0,d2,c0,c6,d0],0x100004900000000000000000),
([n8,i4,f6,c7,c8,c5,a0,c0],0x10000000000000000000000001a0000),
([i4,f6,c7,c8,c5,E4,a0,c0],0x10000001a0000000000000000000000),
([i4,f6,c7,c8,c5,d8,a0,c0],0x10000001a0000000000000000000000),
([f6,c7,c8,c5,d8,a0,d7,c6],0x10000000000000000000000000000),
([u4,g5,f7,c7,c5,a0,b0,c6],0x10000000000000000000000000000),
([s1,g5,f7,c7,c5,a0,b0,c6],0x10000000000000000000000000000),
([f8,g5,f7,c7,c5,a0,b0,c6],0x10000000000000000000000000000),
([n8,n9,c7,c8,c5,a0,b0,c6],0x100000000000000000000000001a000),
([a1H,n9,c7,c8,c5,a0,b0,c6],0x100000000000000000000000001a000),
([g5,f7,j1,c8,c5,a0,b0,c6],0x10000000000000000000000000000),
([n9,c7,c8,c5,d8,a0,b0,c6],0x100000000001a000000000000000000),
([f7,c7,c8,c5,a0,A6,b0,c6],0x10000000000000000000000000000),
([c7,c8,c5,d8,a0,A6,b0,c6],0x10000000000000000000000000000),
([g5,c7,c8,c5,a0,b0,j0,c6],0x10000000000000000000000001e0000),
([f7,f6,j1,c8,c5,a0,c0,c6],0x10000000000000000000000000000),
([w3,e7,c7,c8,a0,b0,c0,c6],0x100000000000000000000000000060),
([k9,e7,c7,c8,a0,b0,c0,c6],0x100000000000000000000000000060),
([n8,e7,c7,c8,a0,b0,c0,c6],0x10000000000000000000000000000),
([g5,e7,c7,c8,a0,b0,c0,c6],0x10000000000000000000000000052c00),
([k6,e7,c7,c8,a0,b0,c0,c6],0x1000000380000000000000000000000),
([f7,e7,c7,c8,a0,b0,c0,c6],0x10003800000000000000000000000060),
([e7,n7,c7,c8,a0,b0,c0,c6],0x100000000000000600000000000000),
([e7,f2,c7,c8,a0,b0,c0,c6],0x10000000000000000000000000000),
([e7,c7,a1J,c8,a0,b0,c0,c6],0x10000000000000000000000000000),
([g5,c7,c8,c5,a0,b0,A4,c6],0x10000000000000000000000000000),
([e7,c7,c8,a1K,a0,b0,c0,c6],0x10000000000000000000000000000),
([k9,c7,c8,c5,a0,b0,f9,c6],0x10000000000000000000000000000),
([g5,c7,c8,c5,a0,b0,f9,c6],0x100000000000000000000000000018d0),
([f7,c7,c8,c5,a0,b0,f9,c6],0x10000000000000000000000000000),
([k9,u4,c7,c5,a0,b0,c0,c6],0x100000000000000000000000000200),
([k9,s1,c7,c5,a0,b0,c0,c6],0x1000000000000000000000000001ab00),
([k9,f8,c7,c5,a0,b0,c0,c6],0x1000000000000000000000000001d00),
([s1,K3,c7,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f8,E0,c7,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([A7,K2,c7,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f8,A1,c7,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f8,f7,j1,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([e7,c7,c8,a1L,a0,b0,c0,c6],0x10000000000000000000000000000),
([k9,f2,c8,c5,a0,b0,c0,c6],0x1000000000000000000000000003a00),
([g5,f2,c8,c5,a0,b0,c0,c6],0x101000000000000000000000000002e0),
([f7,f2,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f6,f2,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000002e0),
([w3,e8,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000018f00),
([k9,c7,c8,c5,a0,b0,c0,c6],0x100000000000000000000000000300),
([a1n,c7,c8,c5,a0,b0,c0,c6],0x100000000000000000000000000300),
([a1r,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([k9,p7,c8,c5,a0,b0,c0,c6],0x1000000000000000000000000001fe00),
([g5,p7,c8,c5,a0,b0,c0,c6],0x101000000000000000000000000000),
([k9,c7,c8,o8,a0,b0,c0,c6],0x1000000000000000000000000003006),
([g5,c7,c8,o8,a0,b0,c0,c6],0x10000000000000000000000000000),
([f7,p7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f6,e8,c8,c5,a0,b0,c0,c6],0x100000000000000000000000000019f1a90),
([a1d,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([a1s,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([a1C,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f7,c7,c8,o8,a0,b0,c0,c6],0x1000600000000000000000000000006),
([i4,c7,c8,w2,a0,b0,c0,c6],0x100000000000000000000000007c000),
([a1A,c7,c8,w2,a0,b0,c0,c6],0x10000000000000001fc00000000000006b),
([a1x,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([a1u,c7,c8,c5,a0,b0,c0,c6],0x100000000000000000000000000300),
([a1h,c7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([f2,a1I,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([k9,j1,c8,c5,a0,b0,c0,c6],0x1000000000000000000000000003e00),
([a1E,j1,c8,c5,a0,b0,c0,c6],0x1000000000000000000000000003e00),
([f7,L7,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([E2,j1,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000004e0),
([f6,j1,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000004e0),
([a1D,j1,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000004e0),
([m8,D9,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([c7,a1g,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([i4,c7,c8,c5,a0,A2,c0,c6],0x10000000000000000000000000000),
([c7,A5,q3,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a1z,w2,a0,b0,c0,c6],0x1000000000000004f00000000000000),
([c7,c8,c5,d8,a0,b0,f9,c6],0x10000000000000000000000000000),
([e7,c7,c8,d8,a0,b0,c0,c6],0x100000600000000000000000000000),
([e7,c7,c8,q2,a0,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a1v,a0,b0,c0,c6],0x10000000000000000000000000000),
([e8,c8,c5,q2,a0,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a1y,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a1w,b0,c0,c6],0x10000000000000000000000000000),
([f6,c7,c8,c5,a0,b0,c0,E1],0x10000000000000000000000000000),
([i4,c7,c8,a0,f3,b0,c0,c6],0x10000000000000000000000000018e00),
([a1q,c7,c8,a0,f3,b0,c0,c6],0x1000000000000001fb000000000000003d),
([c7,c8,a0,L3,f3,b0,c0,c6],0x10000000000000005f0000000000000),
([c7,c8,c5,a0,a1B,b0,c0,c6],0x100000000000000300000000000000),
([g5,c7,c8,c5,a0,b0,c0,j6],0x10000000000000000000000000000),
([w3,c7,c8,c5,a0,d3,c0,d0],0x100004a00000000000000000000004900),
([k9,c7,c8,c5,a0,d3,c0,d0],0x1000000000000000000000000004900),
([n8,c7,c8,c5,a0,d3,c0,d0],0x10000000000000000000000000000),
([c7,c8,c5,d8,a0,d3,c0,d0],0x10000000000000000000000000000),
([c7,c8,c5,q2,a0,d3,c0,d0],0x100004a000000000000000000000000),
([c7,c8,c5,a0,b0,a1t,c0,c6],0x100000000000003000000000000000),
([c7,c8,c5,a0,b0,J7,c0,d0],0x10000000000000000000000000000),
([f6,c7,c8,c5,a0,D8,c0,c6],0x10000000000000000000000000000),
([f8,c7,c5,a0,b0,w1,c0,c6],0x10000000000000000000000000000),
([e7,c7,c8,a0,b0,e0,c0,c6],0x1000000000000000000038000000000),
([c7,c8,c5,a0,b0,a1e,c0,c6],0x10000000000000000000000000000),
([n8,c7,c8,a0,b0,d2,c0,c6],0x10000000000000000000000007d0000),
([c7,c8,d8,a0,b0,d2,c0,c6],0x1000001e000000001a000000000000000),
([i4,c7,c8,c5,a0,j0,c0,c6],0x1000000000000000000000001e00000),
([c7,c8,c5,a0,b0,E5,c0,c6],0x1000001e000000003000000000000000),
([L6,c8,c5,a0,b0,k8,c0,c6],0x10000000000000000000000000000),
([L5,c8,c5,a0,b0,k8,c0,c6],0x10000000000000000000000000000),
([e7,c7,c8,a0,b0,f9,c0,c6],0x10000000000000000000000000000),
([f2,c8,c5,a0,b0,e5,c0,c6],0x101000000000000000002e00000010000),
([f8,c7,c5,a0,b0,A4,c0,c6],0x10000000000000000000000000000),
([i4,c7,c5,a0,b0,m0,c0,c6],0x10000000000000000000000000000),
([L1,c7,c5,a0,b0,m0,c0,c6],0x10000000000000000000000000000),
([L2,c7,c5,a0,b0,m0,c0,c6],0x10000000000000000000000000000),
([i4,c7,c5,a0,b0,e9,c0,c6],0x10000000000000000000000000000),
([f8,c7,c5,a0,b0,f9,c0,c6],0x10000000000000000000000018d00000),
([f2,c8,c5,a0,b0,f9,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,f9,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a1M,c0,c6],0x10000000000000000000000000000),
([c7,c5,a0,K9,b0,m0,c0,c6],0x10000000000000001f8000007b00000000),
([c7,c8,c5,a0,d3,f9,c0,d0],0x10000000000000000000000000000),
([g5,c7,c8,c5,a0,b0,k5,c6],0x10000000000000000000000000000),
([g5,f7,c7,c5,a0,b0,c6,c9],0x10000000000000000000000000000),
([c7,c8,c5,d8,a0,b0,c6,j6],0x10001e0000000000000000000000000),
([f7,c7,c8,c5,a0,c0,k5,c6],0x10000000000000000000000000000),
([f8,c7,c5,a0,b0,c0,k5,c6],0x10000000000000000000000000000),
([A7,c7,c5,a0,b0,c0,k5,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,k5,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,m0,c0,L0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,c0,d9,k5,c6],0x100001000000000000000000000000),
([c7,c5,a0,b0,c0,m6,k5,c6],0x10000000000000000000000000000),
([f8,c7,c5,a0,b0,c0,c6,A3],0x10000000000000000000000000000),
([K7,c7,c5,a0,b0,c0,c6,l9],0x10000000000000000000000000000),
([i4,c7,c5,a0,b0,c0,c6,l9],0x10000000000000000000000000000),
([K8,c7,c5,a0,b0,c0,c6,l9],0x10000000000000000000000000000),
([c7,c5,a0,K5,b0,c0,c6,l9],0x10000000000000004d00000200000000),
([A8,c7,c8,a0,b0,c0,c6,o6],0x100000000000000000000003000000),
([f8,c7,c5,a0,b0,c0,c6,o6],0x1000000000001d00000000000000000),
([n7,c8,c5,a0,b0,c0,c6,o6],0x10000000000000000000000000000),
([m9,c8,c5,a0,b0,c0,c6,o6],0x10000000000000000000000000000),
([f2,c8,c5,a0,b0,c0,c6,o6],0x1000000000001ed00000000000000000),
([e7,c7,c8,a0,b0,c0,c6,d4],0x10000000000000000000000000000),
([i4,c7,c5,a0,b0,c0,c6,g6],0x10000000000000000000000000000),
([m8,m9,c5,a0,b0,c0,c6,c9],0x10000000000000000000000000000),
([k9,c7,c5,a0,b0,c0,c6,c9],0x100000000000000000000000000020),
([E0,c7,c5,a0,b0,c0,c6,c9],0x10000000000000000000000000000),
([A1,c7,c5,a0,b0,c0,c6,c9],0x10000000000000000000000000000),
([f2,c7,c5,a0,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,K1,c5,a0,b0,c0,c6,c9],0x10000000000000000000000000000),
([f7,j1,c5,a0,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,A5,c5,a0,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,w1,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,d6,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,A4,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,f9,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,k5,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,c6,A3,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,c6,o6,c9],0x100000000000000000200000000000),
([c5,a0,b0,e0,c0,c6,d4,c9],0x10000000000000000000000000000),
([f6,f2,c8,c5,a0,c0,c6,d0],0x10000000000000000000000000000),
([f6,e8,c8,c5,a0,c0,c6,d0],0x10000000289000000000000000000000),
([A1,c7,c8,c5,a0,c0,c6,d0],0x100000001bb000000000000000000000),
([e6,c7,c8,c5,a0,c0,c6,d0],0x100000002b000000000000000000000),
([E6,c7,c8,a0,b0,c0,c6,j6],0x10000380380000000000060000003000000),
([f8,c7,c5,a0,b0,c0,c6,j6],0x1000000000001d00000000000000000),
([A9,c8,c5,a0,b0,c0,c6,j6],0x1000000000001fd00000000000000000),
([f8,e7,c7,a0,b0,c0,c6,d0],0x100000000000000001d000000000000),
([e7,h7,c7,a0,b0,c0,c6,d0],0x1000000000006000000000002000000),
([e7,f2,c8,a0,b0,c0,c6,d0],0x1000000000000000060000003a000000),
([e7,c7,d1,a0,b0,c0,c6,d0],0x10060000000000000060000005e000000),
([e7,e8,c8,a0,b0,c0,c6,d0],0x1000000000000000000000018f000000),
([e7,c7,c8,a0,b0,c0,c6,d0],0x100000000000000000000003000000),
([K4,c7,c8,a0,b0,c0,c6,d0],0x1000000000000000060000003000000),
([c7,d1,c5,a0,b0,f9,c6,d0],0x1000000000001bc000000000001000000),
([f8,f2,c5,a0,b0,c0,c6,d0],0x1000000000001fa00000000000000000),
([h7,f2,c5,a0,b0,c0,c6,d0],0x1000000000002e00000000000000000),
([f8,e8,c5,a0,b0,c0,c6,d0],0x1000000000001f900000000000000000),
([f8,c7,c5,a0,b0,c0,c6,d0],0x1000000000001d00000000000000000),
([h7,c7,c5,a0,b0,c0,c6,d0],0x100000000000200000000000000000),
([f2,c8,c5,a0,d3,c0,c6,d0],0x10000000000000000000000000000),
([e8,c8,c5,a0,d3,c0,c6,d0],0x10000000000019d00000000000000000),
([c7,E3,c5,a0,b0,c0,c6,d0],0x1000000000001c000000000001cb000000),
([f2,d1,c5,a0,b0,c0,c6,d0],0x10010000000001ef00000000000000000),
([f2,c8,c5,a0,b0,c0,c6,d0],0x10000000000028800000000000000000),
([c7,d1,c5,a0,b0,c0,c6,d0],0x1000000000005e00000000000000000),
([e8,c8,c5,a0,b0,c0,c6,d0],0x10000000000028c00000000000000000),
([L8,c8,c5,a0,b0,c0,c6,d0],0x10000000000028a00000000000000000),
([p7,c8,c5,a0,b0,c0,c6,d0],0x10000000000028b00000000000000000),
([c7,c8,L9,a0,b0,c0,c6,d0],0x100000000000300000000000000000),
([c7,c8,o8,a0,b0,c0,c6,d0],0x1000000000003000000000006000000),
([c7,c8,w2,a0,b0,c0,c6,d0],0x1000000000001a000000000006b000000),
([j1,c8,c5,a0,b0,c0,c6,d0],0x1000000000003e00000000000000000),
([c7,c8,c5,a0,A2,c0,c6,d0],0x100000000000000000000001c8000000),
([c7,q3,c5,a0,b0,c0,c6,d0],0x1000000000002000000000001ca000000),
([c7,c8,c5,a0,b0,c0,E1,d0],0x10000000000000000000000000000),
([c7,c8,a0,f3,b0,c0,c6,d0],0x100000000000000000000003d000000),
([c7,c8,c5,a0,b0,c0,c6,a1c],0x100000000000300000000000000000),
([e7,c7,c8,a0,b0,c0,c6,l8],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,L4],0x100000000000300000000000000000),
([c7,c8,c5,a0,j0,c0,c6,d0],0x100000000000000000000003c000000),
([c7,c5,a0,b0,m0,c0,c6,d0],0x100000000000000007b000000000000),
([c7,c5,a0,b0,e9,c0,c6,d0],0x100000000000000002000000000000),
([c8,c5,a0,b0,c0,d9,c6,d0],0x1000001000000000001aa000000000000),
([c7,c5,a0,b0,c0,c6,l9,d0],0x100000000000000002000000000000),
([c7,c5,a0,b0,c0,c6,c9,j6],0x100000000000000002000000000000),
([c7,c5,a0,b0,c0,c6,g6,d0],0x1000000000000000019e000000000000),
([e7,c7,a0,b0,c0,c6,c9,d0],0x100000000000000000000002000000),
([f2,c5,a0,b0,c0,c6,c9,d0],0x100000000000000002e000000000000),
([e8,c5,a0,b0,c0,c6,c9,d0],0x1000000000000000019f000000000000),
([c7,c5,a0,b0,c0,c6,c9,d0],0x100000000000000002000000000000),
([c7,c5,a0,b0,c0,c6,l9,K6],0x100000000000000002000000000000),
([c7,c5,a0,b0,c0,c6,c9,l8],0x100000000000000002000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D6 : List StD := ([
([q5,e6,c7,c8,a0,c0],0x10000000000000002b),
([e6,e7,c7,c8,a0,c0],0x10000000000000002b),
([e6,h7,c7,c5,a0,c0],0x1000000000000018c00),
([o9,e6,c8,c5,a0,c0],0x10000000001ba000000),
([q4,e6,c8,c5,a0,c0],0x10000000001b9000000),
([e6,f2,c8,c5,a0,c0],0x100000000000001b800),
([e6,c7,d1,c5,a0,c0],0x100000000000001ae00),
([e6,e8,c8,c5,a0,c0],0x100000000000001af00),
([e6,c7,q3,c5,a0,c0],0x100000000000001eb00),
([e6,c7,c5,a0,c0,c9],0x10000000000000018c0),
([o9,f6,e6,c8,c5,a0,c0],0x1000000000000000000000),
([q4,f6,e6,c8,c5,a0,c0],0x1000000000000000000000),
([w3,e6,c7,c8,c5,a0,c0],0x10000000000000000002b000),
([k9,e6,c7,c8,c5,a0,c0],0x10000000000000000002b000),
([n8,e6,c7,c8,c5,a0,c0],0x1000000000000000000000),
([a23,e6,c7,c8,c5,a0,c0],0x10000000000002f000000000),
([M2,e6,c7,c8,c5,a0,c0],0x1000000000000000000000),
([e6,c7,c8,c5,a24,a0,c0],0x10000002b000000000002f0000),
([e6,c7,c8,c5,E4,a0,c0],0x1000000000000000000000),
([e6,c7,c8,c5,d8,a0,c0],0x1000000000000000000000),
([e6,c7,c8,c5,q2,a0,c0],0x1000000000000000000000),
([e6,c7,c8,c5,a0,a25,c0],0x1000002b0000000000000000),
([e6,c7,c8,c5,a0,f9,c0],0x1000000000000000000000),
([u4,g5,j1,c5,a0,b0,c6],0x1000000000000000000000),
([s1,g5,j1,c5,a0,b0,c6],0x1000000000000000000000),
([f8,g5,j1,c5,a0,b0,c6],0x1000000000000000000000),
([a1Z,j1,c8,c5,a0,b0,c6],0x1000000000000000000000),
([j1,c8,c5,a0,A6,b0,c6],0x1000000000000000000000),
([q5,e6,c7,c8,a0,c0,d0],0x100000000000000002b00000),
([e6,e7,c7,c8,a0,c0,d0],0x1000000000002b0000000000),
([L1,L2,c7,c5,a0,c0,c6],0x1000000000000000000000),
([K7,K8,c7,c5,a0,c0,c6],0x1000000000000000000000),
([o9,e6,c8,c5,a0,c0,c6],0x1000000000000000000000),
([q4,e6,c8,c5,a0,c0,c6],0x1000000000000000000000),
([e6,f2,c8,c5,a0,c0,c6],0x1000000000000000000000),
([e6,e8,c8,c5,a0,c0,c6],0x1000000000000000000000),
([e6,h7,c7,c5,a0,c0,d0],0x1000018c00000000000000000),
([o9,e6,c8,c5,a0,c0,d0],0x100001ba00000000000000000),
([q4,e6,c8,c5,a0,c0,d0],0x100001b900000000000000000),
([e6,f2,c8,c5,a0,c0,d0],0x100001b800000000000000000),
([e6,c7,d1,c5,a0,c0,d0],0x100001ae00000000000000000),
([e6,e8,c8,c5,a0,c0,d0],0x100001af00000000000000000),
([f8,e7,f2,a0,b0,c0,c6],0x1000000000000000000000),
([e7,h7,f2,a0,b0,c0,c6],0x1000000000000000000000),
([f8,e7,e8,a0,b0,c0,c6],0x1000000000000000000000),
([e7,h7,c7,a0,b0,c0,c6],0x1000000000000000000000),
([e7,c7,d1,a0,b0,f9,c6],0x1000000000000000000000),
([e7,f2,d1,a0,b0,c0,c6],0x1000000000000000000000),
([A8,f2,c8,a0,b0,c0,c6],0x1000000000000000000000),
([E6,A9,c8,a0,b0,c0,c6],0x1000000000000000000000),
([e7,f2,c8,a0,b0,c0,c6],0x1000000000000000000000),
([e7,c7,d1,a0,b0,c0,c6],0x1000000000000000000000),
([e7,e8,c8,a0,b0,c0,c6],0x1000000000000000000000),
([a29,c7,c8,a0,b0,c0,c6],0x1000000000000000000000),
([a2a,c7,c8,a0,b0,c0,c6],0x1000000000000000000000),
([a1W,c7,c8,a0,b0,c0,c6],0x1000000000000000000000),
([e7,L8,c8,a0,b0,c0,c6],0x1000000000000000000000),
([e7,p7,c8,a0,b0,c0,c6],0x1000000000000000000000),
([e7,j1,c8,a0,b0,c0,c6],0x1000000000000000000000),
([M0,c7,c5,a0,b0,m0,c6],0x1000000000000000000000),
([s1,c7,c5,a0,b0,f9,c6],0x1000000000000000000000),
([f2,d1,c5,a0,b0,f9,c6],0x1000000000000000000000),
([c7,d1,c5,a0,b0,f9,c6],0x1000000000000000000000),
([h7,f2,c5,a0,b0,c0,c6],0x1000000000000000000000),
([u4,p7,c5,a0,b0,c0,c6],0x1000000000000000000000),
([u4,c7,o8,a0,b0,c0,c6],0x1000000000000000000000),
([s1,c7,o8,a0,b0,c0,c6],0x1000000000000000000000),
([f2,c8,o8,a0,b0,c0,c6],0x1000000000000000000000),
([a1X,c8,c5,a0,b0,c0,c6],0x1000000000000000000000),
([c7,c8,a28,a0,b0,c0,c6],0x1000000000000000000000),
([a27,c8,c5,a0,b0,c0,c6],0x1000000000000000000000),
([e8,c8,L9,a0,b0,c0,c6],0x1000000000000000000000),
([p7,c8,o8,a0,b0,c0,c6],0x1000000000000000000000),
([a21,c8,c5,a0,b0,c0,c6],0x1000000000000000000000),
([a1Y,c8,c5,a0,b0,c0,c6],0x1000000000000000000000),
([j1,c8,o8,a0,b0,c0,c6],0x1000000000000000000000),
([j1,c8,a20,a0,b0,c0,c6],0x1000000000000000000000),
([e8,c8,c5,a0,A2,c0,c6],0x1000000000000000000000),
([f2,q3,c5,a0,b0,c0,c6],0x1000000000000000000000),
([c7,c8,a0,a1V,b0,c0,c6],0x1000000000000000000000),
([c7,c8,a0,M1,b0,c0,c6],0x1000000000000000000000),
([c7,c5,a0,a1U,b0,m0,c6],0x1000000000000000000000),
([A8,m9,c8,a0,b0,c0,o6],0x1000000000000000000000),
([e7,h7,c7,a0,d3,c0,d0],0x1000000000000000000000),
([e7,f2,c8,a0,d3,c0,d0],0x1000000000000000000000),
([e7,c7,d1,a0,d3,c0,d0],0x1000000000000000000000),
([e7,e8,c8,a0,d3,c0,d0],0x1000000000000000000000),
([c7,d1,c5,a0,d3,f9,d0],0x1000000000000000000000),
([h7,f2,c5,a0,d3,c0,d0],0x1000000000000000000000),
([f2,d1,c5,a0,d3,c0,d0],0x1000000000000000000000),
([c7,c8,c5,a0,a22,c0,d0],0x100002f00000000000000000),
([c7,c8,c5,a0,a26,c0,d0],0x1000000000000000000000),
([c8,c5,a0,b0,a1N,c0,c6],0x1000000000000000000000),
([c7,c8,c5,a0,j0,f9,c6],0x1000000000000000000000),
([c7,c5,a0,b0,e9,f9,c6],0x1000000000000000000000),
([e7,c7,a0,b0,m0,c0,c6],0x1000000000000000000000),
([e7,c7,a0,b0,e9,c0,c6],0x1000000000000000000000),
([f2,c5,a0,b0,m0,c0,c6],0x1000000000000000000000),
([a1T,c5,a0,b0,m0,c0,c6],0x1000000000000000000000),
([f2,c5,a0,b0,e9,c0,c6],0x1000000000000000000000),
([c7,a0,b0,a1S,m0,c0,c6],0x1000000000000000000000),
([g5,c8,c5,a0,b0,E7,c6],0x1000000000000000000000),
([M0,c7,c5,a0,b0,c6,l9],0x1000000000000000000000),
([g5,j1,c5,a0,b0,c6,c9],0x1000000000000000000000),
([c7,c8,c5,a0,j0,c6,j6],0x1000000000000000000000),
([c7,c5,a0,K9,c0,L0,c6],0x1000000000000000000000),
([e7,c7,a0,b0,c0,c6,l9],0x1000000000000000000000),
([a1Q,c7,a0,b0,c0,c6,l9],0x1000000000000000000000),
([f2,c5,a0,b0,c0,c6,l9],0x1000000000000000000000),
([a1P,c5,a0,b0,c0,c6,l9],0x1000000000000000000000),
([c7,a0,b0,a1O,c0,c6,l9],0x1000000000000000000000),
([c7,c5,a0,b0,c0,l9,a1R],0x1000000000000000000000),
([e7,c7,a0,b0,c0,c6,g6],0x1000000000000000000000),
([c7,c5,a0,b0,f9,c6,g6],0x1000000000000000000000),
([f2,c5,a0,b0,c0,c6,g6],0x1000000000000000000000),
([e7,f2,a0,b0,c0,c6,c9],0x1000000000000000000000),
([e7,e8,a0,b0,c0,c6,c9],0x1000000000000000000000),
([A9,c5,a0,b0,c0,c6,c9],0x1000000000000000000000),
([f2,c5,a0,b0,c0,c6,c9],0x1000000000000000000000),
([p7,c5,a0,b0,c0,c6,c9],0x1000000000000000000000),
([m9,c5,a0,b0,c0,o6,c9],0x1000000000000000000000),
([m8,c5,a0,w1,c0,c6,c9],0x1000000000000000000000),
([c5,a0,b0,c0,E7,c6,c9],0x1000000000000000000000),
([e6,c7,c5,a0,c0,c9,d0],0x1000000018c00000000000000),
([c7,c5,a0,b0,e9,c6,j6],0x1000000000000000000000),
([f2,c5,a0,d3,c0,c9,d0],0x1000000000000000000000),
([e8,c5,a0,d3,c0,c9,d0],0x1000000000001ea0000000000),
([c7,c5,a0,K5,c0,c6,K6],0x1000000000000000000000),
([f2,c8,a0,d2,c0,c6,d0],0x1000000000000000000000),
([e8,c8,a0,d2,c0,c6,d0],0x1000019d00000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D5 : List StD := ([
([M2,e6,c7,d1,c5,a0],0x1000000000000000),
([q5,e6,h7,c7,a0,c0],0x1000000000000000),
([e6,e7,h7,c7,a0,c0],0x1000000000000000),
([q5,o9,e6,c8,a0,c0],0x1000000000000000),
([q5,q4,e6,c8,a0,c0],0x1000000000000000),
([o9,e6,e7,c8,a0,c0],0x1000000000000000),
([q4,e6,e7,c8,a0,c0],0x1000000000000000),
([q5,e6,f2,c8,a0,c0],0x1000000000000000),
([e6,e7,f2,c8,a0,c0],0x1000000000000000),
([q5,e6,c7,d1,a0,c0],0x1000000000000000),
([e6,e7,c7,d1,a0,c0],0x1000000000000000),
([q5,e6,e8,c8,a0,c0],0x1000000000000000),
([e6,e7,e8,c8,a0,c0],0x1000000000000000),
([o9,e6,h7,c5,a0,c0],0x1000000000000000),
([e6,h7,f2,c5,a0,c0],0x1000000000000000),
([e6,c7,d1,c5,a0,f9],0x1000000000000000),
([o9,e6,d1,c5,a0,c0],0x1000000000000000),
([e6,f2,d1,c5,a0,c0],0x1000000000000000),
([o9,e6,q3,c5,a0,c0],0x1000000000000000),
([q4,e6,q3,c5,a0,c0],0x1000000000000000),
([a2b,c7,c5,a0,c0,c6],0x1000000000000000),
([a2c,c7,c5,a0,c0,c6],0x1000000000000000),
([o9,e6,c5,a0,c0,c9],0x1000000000000000),
([q4,e6,c5,a0,c0,c9],0x1000000000000000),
([e6,f2,c5,a0,c0,c9],0x1000000000000000),
([e6,e8,c5,a0,c0,c9],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D4 : List StD := []
theorem b18_I4 : LevelN true b18_T 4 b18_D4 := by intro s h; cases h
theorem b18_C5x0:lv true b18_T b18_t 4 b18_D4 b18_D5 0:=lF (by decide +kernel)
theorem b18_C5x1:lv true b18_T b18_t 4 b18_D4 b18_D5 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I5 : LevelN true b18_T 5 b18_D5 := levelStep b18_B b18_W b18_I4 (chunks 24 b18_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C5x0
  · exact b18_C5x1
  ))
theorem b18_C6x0:lv true b18_T b18_t 5 b18_D5 b18_D6 0:=lF (by decide +kernel)
theorem b18_C6x1:lv true b18_T b18_t 5 b18_D5 b18_D6 1:=lF (by decide +kernel)
theorem b18_C6x2:lv true b18_T b18_t 5 b18_D5 b18_D6 2:=lF (by decide +kernel)
theorem b18_C6x3:lv true b18_T b18_t 5 b18_D5 b18_D6 3:=lF (by decide +kernel)
theorem b18_C6x4:lv true b18_T b18_t 5 b18_D5 b18_D6 4:=lF (by decide +kernel)
theorem b18_C6x5:lv true b18_T b18_t 5 b18_D5 b18_D6 5:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I6 : LevelN true b18_T 6 b18_D6 := levelStep b18_B b18_W b18_I5 (chunks 24 b18_D6 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C6x0
  · exact b18_C6x1
  · exact b18_C6x2
  · exact b18_C6x3
  · exact b18_C6x4
  · exact b18_C6x5
  ))
theorem b18_C7x0:lv true b18_T b18_t 6 b18_D6 b18_D7 0:=lF (by decide +kernel)
theorem b18_C7x1:lv true b18_T b18_t 6 b18_D6 b18_D7 1:=lF (by decide +kernel)
theorem b18_C7x2:lv true b18_T b18_t 6 b18_D6 b18_D7 2:=lF (by decide +kernel)
theorem b18_C7x3:lv true b18_T b18_t 6 b18_D6 b18_D7 3:=lF (by decide +kernel)
theorem b18_C7x4:lv true b18_T b18_t 6 b18_D6 b18_D7 4:=lF (by decide +kernel)
theorem b18_C7x5:lv true b18_T b18_t 6 b18_D6 b18_D7 5:=lF (by decide +kernel)
theorem b18_C7x6:lv true b18_T b18_t 6 b18_D6 b18_D7 6:=lF (by decide +kernel)
theorem b18_C7x7:lv true b18_T b18_t 6 b18_D6 b18_D7 7:=lF (by decide +kernel)
theorem b18_C7x8:lv true b18_T b18_t 6 b18_D6 b18_D7 8:=lF (by decide +kernel)
theorem b18_C7x9:lv true b18_T b18_t 6 b18_D6 b18_D7 9:=lF (by decide +kernel)
theorem b18_C7x10:lv true b18_T b18_t 6 b18_D6 b18_D7 10:=lF (by decide +kernel)
theorem b18_C7x11:lv true b18_T b18_t 6 b18_D6 b18_D7 11:=lF (by decide +kernel)
theorem b18_C7x12:lv true b18_T b18_t 6 b18_D6 b18_D7 12:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I7 : LevelN true b18_T 7 b18_D7 := levelStep b18_B b18_W b18_I6 (chunks 24 b18_D7 13 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C7x0
  · exact b18_C7x1
  · exact b18_C7x2
  · exact b18_C7x3
  · exact b18_C7x4
  · exact b18_C7x5
  · exact b18_C7x6
  · exact b18_C7x7
  · exact b18_C7x8
  · exact b18_C7x9
  · exact b18_C7x10
  · exact b18_C7x11
  · exact b18_C7x12
  ))
theorem b18_C8x0:lv true b18_T b18_t 7 b18_D7 b18_D8 0:=lF (by decide +kernel)
theorem b18_C8x1:lv true b18_T b18_t 7 b18_D7 b18_D8 1:=lF (by decide +kernel)
theorem b18_C8x2:lv true b18_T b18_t 7 b18_D7 b18_D8 2:=lF (by decide +kernel)
theorem b18_C8x3:lv true b18_T b18_t 7 b18_D7 b18_D8 3:=lF (by decide +kernel)
theorem b18_C8x4:lv true b18_T b18_t 7 b18_D7 b18_D8 4:=lF (by decide +kernel)
theorem b18_C8x5:lv true b18_T b18_t 7 b18_D7 b18_D8 5:=lF (by decide +kernel)
theorem b18_C8x6:lv true b18_T b18_t 7 b18_D7 b18_D8 6:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I8 : LevelN true b18_T 8 b18_D8 := levelStep b18_B b18_W b18_I7 (chunks 24 b18_D8 7 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C8x0
  · exact b18_C8x1
  · exact b18_C8x2
  · exact b18_C8x3
  · exact b18_C8x4
  · exact b18_C8x5
  · exact b18_C8x6
  ))
theorem b18_C9x0:lv true b18_T b18_t 8 b18_D8 b18_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I9 : LevelN true b18_T 9 b18_D9 := levelStep b18_B b18_W b18_I8 (chunks 24 b18_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C9x0
  ))
theorem b18_C10x0:lv true b18_T b18_t 9 b18_D9 b18_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I10 : LevelN true b18_T 10 b18_D10 := levelStep b18_B b18_W b18_I9 (chunks 24 b18_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C10x0
  ))
theorem b18_L : LowN true b18_R b18_T 11 := lowSearch b18_B b18_I10 (by decide +kernel)
def b19_T : Nat := 0xfffcfefcffe00000fffcfefcffe00000
def b19_R : List Nat := [0, 1, 2, 3, 4, 5]
def b19_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,17,21),(3,16,24),(4,5,21),(5,2,34)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN false b19_R b19_T (0x3333333333333333,7,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b19_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b19_S1 : SliceN false b19_R b19_T (0xff00ff00ff00ff,6,[0, 4, 1, 2, 5]) := mkSlice (w:=0) b19_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b19_S2 : SliceN false b19_R b19_T (0xffff0000ffff0000,6,[0, 1, 5, 2, 3]) := mkSlice (w:=16) b19_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b19_S3 : SliceN false b19_R b19_T (0xa0a0a0a0a0a0a0a,4,[1, 4, 3, 5]) := mkSlice (w:=1) b19_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b19_S4 : SliceN false b19_R b19_T (0x55005500550055,5,[4, 1, 2, 5]) := mkSlice (w:=0) b19_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b19_S5 : SliceN false b19_R b19_T (0x5555000055550000,5,[1, 2, 5, 3]) := mkSlice (w:=16) b19_B b14_B (lower_down b14_L) (by decide +kernel)
def b19_Z : List SliceD := [(0x3333333333333333,7,[0, 2, 3, 4, 5]),(0xff00ff00ff00ff,6,[0, 4, 1, 2, 5]),(0xffff0000ffff0000,6,[0, 1, 5, 2, 3]),(0xa0a0a0a0a0a0a0a,4,[1, 4, 3, 5]),(0x55005500550055,5,[4, 1, 2, 5]),(0x5555000055550000,5,[1, 2, 5, 3])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN false b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,b19_S1,b19_S2,b19_S3,b19_S4,b19_S5,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(0,[]),(2,[]),(0,[(1,1,2)]),(5,[]),(0,[(1,1,4)]),(0,[(1,2,4)]),(0,[(1,1,2),(0,3,5)]),(1,[(0,1,3)])]
def b19_t : Tabs := (b19_C.map (mkCut false b19_Z),[],[(22,49,20,34,19,21),(21,40,20,41,15,24),(41,20,40,21,49,24)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(28,0)],0x20000001fcfef000200000000000000000000000000000000000000000000001cfefc00000000001cfefc00000000000000000000000000000000000000000100001cffe000000100001cffe0000000000000000000000000000000000000030002001fe00000030002001fe00000000000000000000000000000000000000030103001e000000030103001e0000000000000000000000000000000000000000c040c00600000000c040c006000000000000000000000000000000000000000040204002000000004020400200000))
theorem b19_W : TabsP false b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_d : List Nat := [0,1,233,234,2,3,4,5,235,6,7,8,261]
def b19_P : List Nat := [9]
noncomputable def b19_D8 : List StD := ([
([c7,c8,c5,a0,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D7 : List StD := ([
([c7,c8,C9,c5,a0,b0,c0],0x10001000000000000000000),
([c7,c8,a2d,c5,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c5,e3,a0,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0,e4,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0,d7,b0,c0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,j4],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,p0],0x1000000000000000000000),
([c7,c8,c5,a0,b0,c0,n5],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D6 : List StD := ([
([c7,c8,c5,a0,E8,c0],0x1000000000000000),
([c8,c5,a2e,a0,b0,c0],0x1000000000000000),
([c7,c5,a2f,a0,b0,c0],0x1000000000000000),
([c7,c8,c5,a2g,b0,c0],0x1000000000000000),
([c8,c5,a0,b0,w4,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
def b19_D5 : List StD := []
theorem b19_I5 : LevelN false b19_T 5 b19_D5 := by intro s h; cases h
theorem b19_C6x0:lv false b19_T b19_t 5 b19_D5 b19_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I6 : LevelN false b19_T 6 b19_D6 := levelStep b19_B b19_W b19_I5 (chunks 24 b19_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C6x0
  ))
theorem b19_C7x0:lv false b19_T b19_t 6 b19_D6 b19_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I7 : LevelN false b19_T 7 b19_D7 := levelStep b19_B b19_W b19_I6 (chunks 24 b19_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C7x0
  ))
theorem b19_C8x0:lv false b19_T b19_t 7 b19_D7 b19_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I8 : LevelN false b19_T 8 b19_D8 := levelStep b19_B b19_W b19_I7 (chunks 24 b19_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C8x0
  ))
theorem b19_L : LowN false b19_R b19_T 9 := lowSearch b19_B b19_I8 (by decide +kernel)
def b20_T : Nat := 0xfff08000fff08000fff08000fff08000
def b20_R : List Nat := [0, 1, 2, 3, 4]
def b20_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,4,20)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN true b20_R b20_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b20_B b11_B b11_L (by decide +kernel)
def b20_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN true b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b20_t : Tabs := (b20_C.map (mkCut true b20_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7ff000007ff000007ff000007ff00000000000000000000000000000000000000f7080000f7080000f7080000f7080000000000000000000000000000000000000f0800000f0800000f0800000f0800000000000000000000000000000000000003080000030800000308000003080000000000000000000000000000000000000108000001080000010800000108000))
theorem b20_W : TabsP true b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b20_d : List Nat := []
def b20_P : List Nat := [0]
noncomputable def b20_D5 : List StD := ([
([c7,c8,c5,a0,b0],0x100001010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
def b20_D4 : List StD := []
theorem b20_I4 : LevelN true b20_T 4 b20_D4 := by intro s h; cases h
theorem b20_C5x0:lv true b20_T b20_t 4 b20_D4 b20_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I5 : LevelN true b20_T 5 b20_D5 := levelStep b20_B b20_W b20_I4 (chunks 24 b20_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C5x0
  ))
theorem b20_L : LowN true b20_R b20_T 6 := lowSearch b20_B b20_I5 (by decide +kernel)
def b21_T : Nat := 0xfffffff0fffffaf0eeeacc0000000000
def b21_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b21_E : List (Nat × Nat × Nat) := [(0,48,49),(1,40,42),(2,50,54),(3,34,42),(4,33,49),(5,10,42),(6,4,68)]
theorem b21_B : baseOK b21_T b21_R b21_E = true := by decide +kernel
theorem b21_S0 : SliceN false b21_R b21_T (0xcccccccccccccccccccccccccccccccc,9,[0, 2, 4, 3, 5, 6]) := mkSlice (w:=2) b21_B b19_B b19_L (by decide +kernel)
theorem b21_S1 : SliceN false b21_R b21_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[1, 0, 3, 5, 4, 6]) := mkSlice (w:=0) b21_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b21_S2 : SliceN false b21_R b21_T (0xffff0000ffff0000ffff0000ffff,7,[0, 1, 5, 2, 3, 6]) := mkSlice (w:=0) b21_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b21_S3 : SliceN false b21_R b21_T (0x550055005500550055005500550055,6,[1, 5, 2, 4, 6]) := mkSlice (w:=0) b21_B b20_B (lower_down b20_L) (by decide +kernel)
theorem b21_S4 : SliceN false b21_R b21_T (0x220022002200220022002200220022,4,[2, 5, 4, 6]) := mkSlice (w:=1) b21_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b21_S5 : SliceN false b21_R b21_T (0xaaaa0000aaaa0000aaaa0000aaaa,5,[1, 5, 2, 3, 6]) := mkSlice (w:=1) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S6 : SliceN false b21_R b21_T (0x55555555000000005555555500000000,7,[2, 4, 3, 1, 6]) := mkSlice (w:=32) b21_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b21_S7 : SliceN false b21_R b21_T (0x3030303030303030303030303030303,7,[3, 0, 5, 4, 6]) := mkSlice (w:=0) b21_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b21_S8 : SliceN false b21_R b21_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[0, 3, 4, 6, 5]) := mkSlice (w:=2) b21_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b21_S9 : SliceN false b21_R b21_T (0x33003300330033003300330033003300,7,[2, 0, 4, 5, 6]) := mkSlice (w:=8) b21_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b21_S10 : SliceN false b21_R b21_T (0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 5, 2, 4, 6]) := mkSlice (w:=2) b21_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b21_S11 : SliceN false b21_R b21_T (0xcccc0000cccc0000cccc0000cccc,5,[0, 2, 5, 3, 6]) := mkSlice (w:=2) b21_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b21_S12 : SliceN false b21_R b21_T (0xcccccccc00000000cccccccc00000000,6,[0, 2, 6, 4, 3]) := mkSlice (w:=34) b21_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b21_S13 : SliceN false b21_R b21_T (0xf000f000f000f000f000f000f000f00,7,[0, 4, 1, 5, 6]) := mkSlice (w:=8) b21_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b21_S14 : SliceN false b21_R b21_T (0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 5, 6, 3]) := mkSlice (w:=0) b21_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b21_S15 : SliceN false b21_R b21_T (0xf0f0f0f0f0f0f0f0,5,[0, 3, 1, 4, 5]) := mkSlice (w:=4) b21_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b21_S16 : SliceN false b21_R b21_T (0xff00ff0000000000ff00ff00000000,6,[1, 0, 2, 6, 4]) := mkSlice (w:=32) b21_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b21_S17 : SliceN false b21_R b21_T (0x5555000000000000555500000000,4,[1, 2, 6, 3]) := mkSlice (w:=32) b21_B b4_B (lower_down b4_L) (by decide +kernel)
def b21_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,9,[0, 2, 4, 3, 5, 6]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[1, 0, 3, 5, 4, 6]),(0xffff0000ffff0000ffff0000ffff,7,[0, 1, 5, 2, 3, 6]),(0x550055005500550055005500550055,6,[1, 5, 2, 4, 6]),(0x220022002200220022002200220022,4,[2, 5, 4, 6]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[1, 5, 2, 3, 6]),(0x55555555000000005555555500000000,7,[2, 4, 3, 1, 6]),(0x3030303030303030303030303030303,7,[3, 0, 5, 4, 6]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[0, 3, 4, 6, 5]),(0x33003300330033003300330033003300,7,[2, 0, 4, 5, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 5, 2, 4, 6]),(0xcccc0000cccc0000cccc0000cccc,5,[0, 2, 5, 3, 6]),(0xcccccccc00000000cccccccc00000000,6,[0, 2, 6, 4, 3]),(0xf000f000f000f000f000f000f000f00,7,[0, 4, 1, 5, 6]),(0xf0f00000f0f00000f0f00000f0f,5,[0, 1, 5, 6, 3]),(0xf0f0f0f0f0f0f0f0,5,[0, 3, 1, 4, 5]),(0xff00ff0000000000ff00ff00000000,6,[1, 0, 2, 6, 4]),(0x5555000000000000555500000000,4,[1, 2, 6, 3])]
theorem b21_Y : ∀ s ∈ b21_Z, SliceN false b21_R b21_T s := by
  unfold b21_Z
  simp only [List.forall_mem_cons]
  exact ⟨b21_S0,b21_S1,b21_S2,b21_S3,b21_S4,b21_S5,b21_S6,b21_S7,b21_S8,b21_S9,b21_S10,b21_S11,b21_S12,b21_S13,b21_S14,b21_S15,b21_S16,b21_S17,by simp⟩
def b21_C : List (Nat × List (Nat × Nat × Nat)) := [(15,[]),(3,[]),(4,[]),(6,[]),(17,[]),(2,[]),(9,[]),(6,[(1,3,4)]),(5,[]),(10,[]),(0,[]),(1,[]),(7,[]),(8,[]),(13,[]),(0,[(0,0,2)]),(1,[(0,1,4)]),(0,[(1,0,2)]),(1,[(1,1,4)]),(0,[(0,0,4)]),(1,[(0,1,3)]),(12,[]),(1,[(1,1,3)]),(16,[]),(0,[(0,0,5)]),(1,[(0,1,5)]),(0,[(1,0,5)]),(1,[(1,1,5)]),(0,[(0,2,4)]),(1,[(0,3,4)]),(1,[(1,3,4)]),(0,[(0,2,5)]),(1,[(0,4,5)]),(0,[(1,2,5)]),(1,[(1,4,5)]),(0,[(0,4,5)]),(1,[(0,3,5)]),(1,[(1,3,5)]),(9,[(1,2,4)]),(7,[(0,1,3)]),(8,[(0,0,2)]),(13,[(0,0,1)]),(7,[(0,1,2)]),(8,[(0,0,4)]),(13,[(0,0,3)]),(8,[(1,0,3)]),(13,[(1,0,4)]),(9,[(1,0,1)]),(13,[(1,2,4)]),(8,[(1,0,2)]),(13,[(1,0,1)]),(8,[(0,0,3)]),(7,[(0,1,4)]),(6,[(0,0,4)]),(13,[(0,0,4)]),(9,[(1,1,2)]),(10,[(1,0,4)]),(6,[(1,0,1)]),(6,[(1,0,4)]),(6,[(1,1,4)]),(0,[(1,0,3)]),(7,[(0,2,3)]),(3,[(0,1,3)]),(7,[(0,3,4)]),(13,[(1,1,4)]),(7,[(0,2,4)]),(9,[(0,3,4)]),(0,[(0,0,2),(1,1,6)]),(0,[(0,0,2),(1,5,6)]),(1,[(0,1,4),(1,5,6)]),(11,[]),(14,[]),(6,[(0,3,4)]),(6,[(1,0,2)]),(0,[(1,2,3)]),(6,[(1,1,2)]),(0,[(1,3,5)]),(6,[(1,2,4)]),(1,[(1,1,4),(0,1,3)]),(0,[(1,0,2),(0,0,4)]),(0,[(1,0,2),(1,0,5)]),(0,[(1,0,2),(0,5,6)]),(1,[(1,1,4),(0,5,6)]),(1,[(0,1,3),(1,5,6)]),(0,[(0,0,4),(1,5,6)]),(12,[(1,0,2)]),(8,[(1,0,4)]),(9,[(1,1,3)]),(13,[(1,0,3)]),(1,[(1,1,3),(0,2,6)]),(1,[(1,1,3),(0,5,6)]),(0,[(0,0,5),(1,2,6)]),(1,[(0,1,5),(1,4,6)]),(1,[(0,1,5),(1,3,6)]),(1,[(0,1,5),(1,1,5)]),(0,[(0,0,5),(1,0,5)]),(7,[(1,1,4)]),(9,[(1,1,4)]),(0,[(1,0,5),(0,4,6)]),(1,[(1,1,5),(0,3,6)]),(7,[(0,0,4)]),(9,[(0,2,3)]),(9,[(0,2,4)]),(7,[(1,3,4)]),(9,[(1,2,3)]),(9,[(1,3,4)]),(9,[(1,0,2)]),(9,[(1,0,4)]),(7,[(0,0,2)]),(3,[(0,0,1)]),(3,[(1,0,4)]),(13,[(0,1,3)]),(13,[(0,1,4)]),(13,[(0,3,4)]),(9,[(1,0,3)]),(13,[(1,3,4)]),(10,[(0,1,3)]),(2,[(0,2,4)]),(0,[(0,2,4),(1,0,6)]),(13,[(1,1,3)]),(0,[(0,2,5),(1,0,6)]),(1,[(0,4,5),(1,1,6)]),(0,[(0,2,5),(1,1,6)]),(0,[(0,2,5),(1,3,6)]),(1,[(0,4,5),(1,3,6)]),(0,[(1,2,5),(0,0,6)]),(1,[(1,4,5),(0,1,6)]),(0,[(0,4,5),(1,0,6)]),(1,[(0,3,5),(1,1,6)]),(1,[(1,3,5),(0,1,6)]),(1,[(1,3,5),(0,2,6)]),(1,[(1,3,5),(0,4,6)]),(13,[(0,0,1),(1,0,1)]),(13,[(1,0,4),(0,1,5)]),(12,[(1,0,1)]),(8,[(1,0,2),(0,3,5)]),(13,[(0,0,4),(1,1,5)]),(1,[(1,1,5),(0,4,6)]),(9,[(1,0,1),(1,2,5)]),(9,[(1,0,1),(0,4,5)]),(0,[(1,0,3),(0,4,6)]),(12,[(1,0,4)]),(0,[(0,0,2),(1,3,6)]),(3,[(0,0,2)]),(6,[(1,0,2),(0,3,5)]),(2,[(0,1,4)]),(6,[(1,1,2),(0,3,5)]),(0,[(1,2,3),(0,4,6)]),(9,[(0,1,2)]),(0,[(1,0,2),(1,2,3)]),(0,[(0,0,4),(1,0,2)]),(3,[(1,0,4),(0,1,5)]),(9,[(0,1,3)]),(1,[(1,1,3),(1,1,5)]),(8,[(1,0,4),(0,1,5)]),(1,[(0,1,5),(1,3,6),(1,1,5)]),(9,[(0,1,4),(1,3,5)]),(8,[(0,0,3),(1,4,5)]),(9,[(0,1,4)]),(0,[(1,0,5),(1,0,2)]),(9,[(1,1,4),(0,2,5)]),(7,[(1,1,4),(0,2,5)]),(9,[(1,1,4),(0,3,5)]),(0,[(1,3,5),(0,4,6)]),(7,[(0,0,4),(1,3,5)]),(7,[(0,3,4),(1,1,5)]),(9,[(0,2,4),(1,1,5)]),(9,[(0,2,4),(1,0,5)]),(7,[(0,2,4),(1,1,5)]),(9,[(0,3,4),(1,1,5)]),(0,[(0,4,5),(1,3,6)]),(9,[(1,2,4),(0,1,5)]),(9,[(1,3,4),(0,1,5)]),(7,[(1,3,4),(0,2,5)]),(9,[(0,0,4)]),(6,[(1,3,4),(0,0,5)]),(16,[(1,0,3)]),(6,[(1,3,4),(0,2,5)]),(6,[(1,3,4),(0,1,5)]),(6,[(1,1,4),(0,0,5)]),(9,[(1,2,4),(0,3,5)]),(9,[(0,3,4),(1,2,5)]),(8,[(0,1,4)]),(8,[(0,1,3)]),(13,[(1,2,4),(0,3,5)]),(0,[(1,2,3),(0,0,6)]),(0,[(1,2,3),(0,5,6)]),(12,[(1,3,4)]),(8,[(0,1,4),(1,3,5)]),(12,[(1,2,4)]),(7,[(0,3,4),(1,2,5)]),(9,[(0,2,4),(1,3,5)]),(7,[(1,2,4),(0,3,5)]),(9,[(1,3,4),(0,2,5)]),(7,[(0,0,4),(0,3,4)]),(13,[(1,1,4),(0,0,5)]),(13,[(0,1,4),(1,0,5)]),(13,[(0,3,4),(1,0,5)]),(13,[(0,3,4),(1,1,5)]),(9,[(1,0,3),(1,2,5)]),(9,[(1,0,3),(0,4,5)]),(9,[(1,0,3),(0,2,3)]),(9,[(1,0,3),(1,3,4)]),(10,[(1,1,4)]),(10,[(0,0,3)]),(16,[(0,1,4)]),(7,[(1,3,4),(0,1,5)]),(7,[(1,3,4),(0,0,5)]),(6,[(0,0,4),(1,1,5)]),(9,[(1,0,1),(0,4,5),(1,2,6)]),(9,[(0,1,2),(1,0,5)]),(1,[(1,1,3),(1,1,5),(0,2,6)]),(9,[(1,1,3),(1,0,5)]),(7,[(1,1,2),(0,0,5)]),(5,[(0,0,1)]),(16,[(1,0,3),(0,2,5)]),(6,[(1,3,4),(0,0,5),(0,2,5)]),(12,[(1,1,4)]),(6,[(1,3,4),(0,2,5),(0,1,5)]),(3,[(1,0,4),(0,2,5)]),(3,[(1,0,4),(0,3,5)]),(9,[(1,2,3),(1,0,5)]),(9,[(0,1,3),(1,0,5)]),(9,[(1,0,3),(0,4,5),(1,2,6)]),(3,[(0,0,3)]),(16,[(0,0,4)]),(10,[(1,0,2)]),(6,[(1,1,2),(1,0,2)])]
def b21_t : Tabs := (b21_C.map (mkCut false b21_Z),[(49,39),(68,74),(104,45),(104,60),(80,60)],[(73,50,74,49,99,42),(54,45,60,42,39,49),(104,50,99,42,45,80),(73,50,99,42,31,80),(49,74,99,80,31,42),(104,31,74,42,45,68),(73,60,74,49,31,68),(49,74,60,73,31,42),(104,31,74,42,60,68),(104,50,99,42,60,80),(68,50,74,54,31,80),(49,74,60,73,99,80),(54,74,50,68,31,42),(54,74,39,80,31,42),(54,99,50,68,39,49),(80,45,74,49,31,68),(73,39,99,42,31,68),(49,74,99,80,31,104),(73,50,74,49,31,80),(49,74,50,73,45,80),(68,50,74,54,60,80),(73,60,74,49,45,68),(73,50,74,54,99,42),(54,99,50,68,39,80),(104,31,74,42,45,80),(80,60,74,49,31,68),(68,50,74,54,39,80),(54,74,50,68,39,73)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(50,0),(0,37),(32,0),(0,11),(19,0),(8,0),(57,0),(0,29),(0,42),(31,0),(0,15),(0,3),(11,0),(0,18),(0,49),(26,0)],0xb000001000000000000000000000000000000000000000000000000000a1e222067fffaf0eeea00000000000000000000000000000000000000000000003c0000143c4050ceeacc0000000000000000000000000000000000000000000000000f00000507100000000000000000000000000000000000000000000000000000700000287088a88c000000000000000000000000000000000000000000000780000287888088eacc000000000000000000000000000000000000000000000000080000040000000000000000000000000000000000000000000000000000143c4054cffaf0eeeacc000000000000000000000000000000000000000000e00000a0e222a270eeeacc00000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000f0000000e0004000000000000000000000000000000000000000000000000000f000005060000000000000000000000000000000000000000000000000000780000287880a88acc00000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000a1e022a67af0eeeacc0000000000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000111533f0fffffaf000000000000000000000000000000000000000000000000000000500111532f0eeeacc000000000000000000000000000000000000000000000f0000050f101022eacc00000000000000000000000000000000000000000000000f0000050a100422cc000000000000000000000000000000000000000000000000f0000050f000420c00000000000000000000000000000000000000000000000030000010304440cc0000000000000000000000000000000000000000000000001000000a10222a440000000000))
theorem b21_W : TabsP false b21_R b21_T b21_t := ⟨cutsGood b21_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b21_d : List Nat := [0,1,2,233,234,3,4,5,6,7,8,9,261]
def b21_P : List Nat := [239,237,236,238,12,21,23,14,59,243,11,13,235,75,245,10,101,240,244,38,62,73,70,114,105,249,41,39,228,63,66,117,100,106,248,65,146,87,48,47,16,55,103,34,58,61,17,26,247,57,33,111,42,104,156,193,44,72,127,32,126,97,102,171,120,64,52,71,116,40,167,143,246,43,54,241,27,31,29,35,179,110,145,122,28,252,85,74,20,166,169,67,160,115,51,18,25,56,109,46,123,15,76,202,172,53,108,36,89,191,253,68,19,212,251,45,98,24,91,181,125,121,254,147,77,242,128,22,200,136,88,189,112,50,93,163,60,151,144,174,69,132,49,137,79,81,164,118,113,229,37,133,258,259,182,221,80,84,250,170,195,124,30,224,176,201,203,230,92,152,86,95,96,173,175,180,185,119,129,130,131,223,135,148,158,217,199,255,142,183,190,107,225,227,134,208,141,210,260,213,214,216,232,184,206,196,197,222,256,257,155,157,165,168,177,186,192,83,90,94,99,226,209,211,215,218,219,220,231,138,139,140,149,150,153,154,159,161,162,178,187,188,194,198,204,205,207,78,82]
noncomputable def b21_D11 : List StD := ([
([c7,c8,c5,a0,b0,c0,c6],0x100000001b01b01b01b0280280280280281b000001b028)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D10 : List StD := ([
([c7,d1,c5,a0,b0,c0,c6],0x100000005050505000005000000),
([c7,c5,a0,b0,c0,c6,c9],0x1002800280002800002801c01c01c01c028000001c),
([o5,c7,c8,c5,a0,b0,c0,c6],0x100000005005002800000000002800000500),
([l6,c7,c8,c5,a0,b0,c0,c6],0x10000000180018000000000000000000280),
([i8,c7,c8,c5,a0,b0,c0,c6],0x100000005900001ce001ce01ce01ce59000000000000280),
([h8,c7,c8,c5,a0,b0,c0,c6],0x100000001b9001b9001e9001e901e901e91b9000000000000280),
([j9,c7,c8,c5,a0,b0,c0,c6],0x100000001c9001c9001ee001ee01ee01ee1c9000000000000280),
([c7,k2,c8,c5,a0,b0,c0,c6],0x10700700005050500280000000005000700050280),
([c7,j5,c8,c5,a0,b0,c0,c6],0x10000000505050028002800000005000000500),
([c7,d1,c8,c5,a0,b0,c0,c6],0x100000005050500280028002800000500000050280),
([c7,j2,c8,c5,a0,b0,c0,c6],0x100000005050500280000000005000000500),
([c7,c8,c5,e3,a0,b0,c0,c6],0x1000018001800001801b01b01b01b0051c05051c051c01c501b0000180001c),
([c7,c8,c5,j8,a0,b0,c0,c6],0x1070070000070001801870001b0000028000700000),
([c7,c8,c5,d8,a0,b0,c0,c6],0x10000000000018018018001b000002800000000),
([c7,c8,c5,i6,a0,b0,c0,c6],0x107007000007000180187018001b0000028000700000),
([c7,c8,c5,a0,l4,b0,c0,c6],0x1000000000001801801801b0000000000000180),
([c7,c8,c5,a0,e4,b0,c0,c6],0x1000000000001b01b01b000000000000001b0),
([c7,c8,c5,a0,d7,b0,c0,c6],0x10000000000019f019f001b019f01ad001ad01ad01ad01ad19f00000001ad),
([c7,c8,c5,a0,d3,b0,c0,c6],0x1000000000007c07c001b07c019e019e019e02819e019e019e7c0000007c019e),
([c7,c8,c5,a0,b0,e0,c0,c6],0x1000000000001c801c801c801c801c805f005f05f05f05f1c800000005f),
([c7,c8,c5,a0,b0,d5,c0,c6],0x100000001801801801801b01b001b01b051c051c01c5051c051c01b000001801b051c),
([c7,c8,c5,a0,b0,f5,c0,c6],0x1000000000001801801b0180000000000000180),
([c7,c8,c5,a0,b0,e5,c0,c6],0x1000000000001dc01dc01dc01dc01dc01a800281a801a801a801a81dc00000001a8),
([c7,c8,c5,a0,b0,c0,j4,c6],0x1000000070007028801b002880288060006067062880000000),
([c7,c8,c5,a0,b0,c0,p0,c6],0x1000000018700018701b0001b01b051c00051c051c01b0000000),
([c7,c8,c5,a0,b0,c0,n5,c6],0x1000000000001801b001800000000000000),
([c7,c8,c5,a0,b0,c0,j3,c6],0x100000007000702cb01b002cb02cb060006067062cb0000000),
([c7,c8,c5,a0,b0,c0,c6,d4],0x10000000000019d019d019d019d019d068068006806806819d000000068),
([c7,c8,c5,a0,b0,c0,c6,f4],0x1000000018018018018001b01b01b01b01c5051c051c051c051c01b000001801b051c),
([c7,c8,c5,a0,b0,c0,c6,i0],0x1000000000001b0180180180000000000000180),
([c7,c8,c5,a0,b0,c0,c6,d0],0x1000000000001b5c05c05c05c05c06b06b06b06b06b06b5c0000005c06b),
([c7,c8,c5,a0,b0,c0,c6,g9],0x100000000700701b02af002af02af006006067062af0000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D9 : List StD := ([
([c7,c8,c5,a0,b0,g0,c6],0x100000001801801800000000000180),
([c7,c8,c5,g7,b0,c0,c6],0x100000001dd001dd0000001dd000000),
([c7,h9,c5,a0,b0,c0,c6],0x10000000505050000000000050),
([c7,i5,c5,a0,b0,c0,c6],0x10000000505050000000000050),
([c7,w6,c5,a0,b0,c0,c6],0x100000005005000000000000),
([c7,c8,c5,a0,i3,c0,c6],0x1000070002ed0002ed06006067062ed000000),
([c7,x2,c5,a0,b0,c0,c6],0x100000005005000000000000),
([c7,u2,c5,a0,b0,c0,c6],0x100000005005000000000000),
([t8,c8,c5,a0,b0,c0,c6],0x10000000180018000000000000),
([c7,p6,c5,a0,b0,c0,c6],0x100000005005000000000000),
([c7,c8,c5,j7,b0,c0,c6],0x100000002ec002ec0000002ec000000),
([x5,c8,c5,a0,b0,c0,c6],0x10000000180018000000000000),
([c7,x7,c5,a0,b0,c0,c6],0x100000005005000000000000),
([e8,c8,c5,a0,b0,c0,c6],0x100000007d007d001f9001f901f901f97d000000),
([k7,c8,c5,a0,b0,c0,c6],0x100000002eb002eb00600606062eb000000),
([c7,c8,k4,a0,b0,c0,c6],0x1000058005800005805800580058000000),
([c7,c8,k0,a0,b0,c0,c6],0x1000000000001bc001bc01bc01bc000000),
([c7,c8,c5,t0,b0,c0,c6],0x10000000180018000000000000),
([c7,c8,a0,i7,b0,c0,c6],0x107007007004a04a04a04a04a04a004a00070000),
([c7,c8,a0,f3,b0,c0,c6],0x102e002e002e003802e0380380380380380380002e0000),
([c8,c5,a0,b0,d6,c0,c6],0x1000000000001fa01fa01fa001fa0189018901890189018901891fa),
([c7,c8,a0,b0,d2,c0,c6],0x1000000000001ac01ac01ac01ac01ac0000001ac),
([c7,c8,c5,b0,g4,c0,c6],0x100000001801800180000000000180),
([c7,c5,a0,b0,e9,c0,c6],0x1006000060006001c01c01c601c01c0006000),
([c7,c8,c5,a0,b0,k3,c6],0x1000000028f0028f006006060628f000000),
([c8,c5,a0,b0,c0,d9,c6],0x1000000000001ff01ff01ff01ff01ff07b07b007b07b07b1ff),
([c7,c8,c5,a0,b0,g8,c6],0x1000070002ca0002ca06006067062ca000000),
([c7,c5,a0,b0,c0,c6,g6],0x100286006000000056050505050600000),
([c7,c8,c5,d8,a0,d7,b0,c6],0x10101df002d2902d2902d2901fb0101006c4040406c0102918d02918d02918d029018d02918d04040402d02d04018d),
([c7,k2,c8,c5,i6,b0,c0,c6],0x10702a0700004904904904900000000028000000000),
([c7,c8,C8,c5,a0,b0,c0,c6],0x100200000000000005029900000007000500),
([c7,c8,z3,c5,a0,b0,c0,c6],0x103030000050505000000505f005f00000000500),
([c7,d1,w9,c5,a0,b0,c0,c6],0x1006930000050050060060050600600000000500),
([c7,c8,w9,c5,a0,b0,c0,c6],0x10030000050050060060050600600000000500),
([c7,c8,u8,c5,a0,b0,c0,c6],0x100300000000028000050680000000000500),
([c7,c8,c5,s9,a0,b0,c0,c6],0x1002070000000000180000700000000000),
([c7,c8,c5,k4,a0,b0,c0,c6],0x10020000580001d0018001805800005800580580000000),
([c7,c8,c5,p8,a0,b0,c0,c6],0x1030003b2a0100000059059059059003c18e03c003c18e0059000001b00),
([c7,c8,c5,k0,a0,b0,c0,c6],0x100300003b0001b0059000001bc001bc003c0591bc0000000),
([c7,c8,c5,u5,a0,b0,c0,c6],0x10030000790001d001b9001b900019a006d19a06d06d01b90000000),
([c7,c8,c5,B1,a0,b0,c0,c6],0x10030000790001d001b9001b900019a006d19a006d01b90000000),
([c7,c8,c5,p3,a0,b0,c0,c6],0x100201d00019b0001d00001c9001b01bf018b018b1bf018b0281bf01c90001da001c9001bf),
([c7,c8,c5,w8,a0,b0,c0,c6],0x1003000019b01c9001d001c9001c90001bf0018b1bf0018b01c90000000),
([c7,d1,c5,e3,a0,b0,c0,c6],0x10030000580001d0705005058005005005000000005),
([i8,c8,c5,e3,a0,b0,c0,c6],0x1003003b003b01d0000590059059003c18e0018e018e03c05900000001c),
([h8,c8,c5,e3,a0,b0,c0,c6],0x10030000790001d001b9001b900019a006d19a006d01b900000001c),
([c7,c8,c5,a2s,a0,b0,c0,c6],0x100000000000000000700000000000),
([c7,c8,c5,a2t,a0,b0,c0,c6],0x10000000000000000070002800000000),
([c7,d1,c5,j8,a0,b0,c0,c6],0x10000000707000000070000000000000),
([c7,c8,c5,E9,a0,b0,c0,c6],0x1002000000000000000700000000000),
([c7,c8,c5,M9,a0,b0,c0,c6],0x10000000001b0000001800700000000000),
([c7,c8,c5,d8,i6,b0,c0,c6],0x10701a070000000000180000700000000000),
([c7,c8,c5,F2,a0,b0,c0,c6],0x10000000000000000070002800000000),
([c7,d1,c5,d8,a0,b0,c0,c6],0x1001007000700700001db0070000000000000),
([c7,c8,c5,g7,a0,b0,c0,c6],0x1001a0000000000028b000000000000000),
([c7,c8,c5,a2p,a0,b0,c0,c6],0x100100001800000001db02ae180180000000000000),
([c7,c8,c5,A0,a0,b0,c0,c6],0x1001000000000002ea000000000000000),
([c7,d1,c5,i6,a0,b0,c0,c6],0x1001a0700700070700004900500000700001cb0000),
([c7,c8,c5,M7,a0,b0,c0,c6],0x10020700000000001cc0000700000000000),
([c7,c8,c5,N1,a0,b0,c0,c6],0x10020700001b00000049001800700000000000),
([c7,c8,c5,q2,a0,b0,c0,c6],0x100207000000000018a0000700000000000),
([c7,c8,c5,j7,a0,b0,c0,c6],0x1002000000000001be000000000000000),
([c7,c8,c5,a0,M4,b0,c0,c6],0x103000000000018018001800000000000000),
([c7,c8,c5,a0,t7,b0,c0,c6],0x100300000000000000000000000000),
([c7,c8,c5,a0,B0,b0,c0,c6],0x100100000000001801801800000000000000),
([c7,c8,c5,a0,B3,b0,c0,c6],0x1001a00000000000000000000000000),
([c7,c8,c5,a0,M5,b0,c0,c6],0x100000000000000180000028000000000),
([c7,c8,c5,a0,u3,b0,c0,c6],0x1003000000000000000000000700000),
([c7,c5,i6,a0,F4,b0,c0,c6],0x100207007000000060000004f0000000000),
([c7,c8,c5,a0,E8,b0,c0,c6],0x10000000000018003d01800000000000000),
([c7,c8,c5,a0,i7,b0,c0,c6],0x10000001b0004a001801870004a0000004a0000000),
([c7,c8,j8,a0,i7,b0,c0,c6],0x1000000000000700000700000000000),
([c7,c8,c5,a0,p4,b0,c0,c6],0x10010100010000018001db01800000000002e0000),
([c7,c8,c5,a0,f3,b0,c0,c6],0x100101000100018001802e180180018001db01db01db00180000000),
([c7,c8,d8,a0,f3,b0,c0,c6],0x1070107000100000000000700000000000),
([c7,c8,c5,d8,e4,b0,c0,c6],0x1001010000001001802e01db000000000000000),
([c7,c8,c5,a0,q7,b0,c0,c6],0x100200002a0000000490180000028000001f0000),
([c7,c8,c5,a0,q9,b0,c0,c6],0x10020401b0020003880018070490000490490490490490000000),
([c7,c8,e3,a0,e4,b0,c0,c6],0x100204000580580058000704058001c05801c05805000000001c),
([c7,c8,c5,a0,d7,d3,c0,c6],0x100000000000000000000400000000),
([c7,c8,c5,a0,v1,b0,c0,c6],0x10000000000000000000280200000000),
([c7,d1,c5,a0,d7,b0,c0,c6],0x10000000297002902970000502900002805e00000000),
([c7,c8,c5,a0,F0,b0,c0,c6],0x100000007400000000400000700000000),
([c7,c8,c5,a0,N0,b0,c0,c6],0x100000006c700000019f019f019f000005e00000000),
([c7,c8,c5,a0,D6,b0,c0,c6],0x100000000000001801800000000000000),
([c7,d1,c5,a0,d3,b0,c0,c6],0x10000000007f070000500000603e0000000069),
([c7,c8,c5,a0,i9,b0,c0,c6],0x101f0000001f000018c4018c000402f403a00280402f18c0000000),
([c7,c8,c5,a0,B2,b0,c0,c6],0x100001b0002a010007c003d07c07c000003e00000000),
([c7,c8,c5,a0,N2,b0,c0,c6],0x1000000000000001800000000000000),
([c7,c8,c5,a0,i3,b0,c0,c6],0x1000000074000000004000600700000000),
([c7,c8,c5,a0,b0,a2h,c0,c6],0x1000000000000050005f000000000000),
([c7,c8,c5,a0,b0,q0,c0,c6],0x1001d0019c0005a005a05a028e4001b1d01d05a05a0000028e0000000),
([c7,c8,c5,a0,b0,w5,c0,c6],0x1000000000040001b0000000400000000),
([c7,c8,c5,a0,b0,w4,c0,c6],0x10000300000040001b0002ac0002ac000000000),
([c7,c8,c5,a0,b0,M6,c0,c6],0x1000000000040001b000000000000000),
([c7,c8,c5,a0,b0,n0,c0,c6],0x1000019c00000040001b0002aa0690282aa02aa0403f900000002aa),
([c7,c8,c5,a0,b0,d6,c0,c6],0x1000019c00000040001b000189000189000000001fa0189),
([c7,c8,c5,a0,b0,u7,c0,c6],0x10030030004001d0402d94001b1d01d0401ef1d001ef01ef01ef01ef2d90000000),
([c7,d1,c5,a0,b0,e0,c0,c6],0x10000300000705a00050006900601d000000000),
([i8,c8,c5,a0,b0,e0,c0,c6],0x100000004000018c40000402f1d00002f02f18c0000000),
([h8,c8,c5,a0,b0,e0,c0,c6],0x10000300000040000002a90002a9003f80000000),
([c8,c5,a0,d3,b0,d6,c0,c6],0x100000000000000000000000000189040),
([c7,c8,c5,a0,b0,t9,c0,c6],0x100000700000000505001b8000000407001d00501b8),
([c7,d1,c5,a0,b0,D5,c0,c6],0x100602800000000005000600000069060601d00506),
([c7,c8,c5,a0,b0,D5,c0,c6],0x10060280000000000500060000004060601d00506),
([c7,c8,c5,a0,b0,a2n,c0,c6],0x1002800000000000505006b000000201d01d01d0050),
([c7,c5,a0,d3,b0,r5,c0,c6],0x10019e00000060000019e000000000000000),
([c7,c8,c5,a0,b0,u9,c0,c6],0x10000001b00006c00019f00000005e000006a000),
([c7,c8,c5,a0,b0,r0,c0,c6],0x100019f0001b00006c0019f000000005e019f0000000),
([c7,c8,c5,a0,d7,d5,c0,c6],0x100000000006c0019f003d0000005e019f0000000),
([c7,c8,c5,a0,b0,l0,c0,c6],0x10000007c000028d007c07c07c000028003e07c000018c000),
([c7,c8,c5,a0,b0,d2,c0,c6],0x1007c00001b000028d07c07c0007c000003e07c1ac0000007c0),
([c7,d1,c5,a0,b0,d5,c0,c6],0x1000000000704a00500504a00050050500006a0005),
([c7,c8,e3,a0,b0,d5,c0,c6],0x1000030000058018000001801c050501c050500000001c),
([c7,c8,a0,e4,b0,d5,c0,c6],0x10002e0104004a004a04a3d04a0004a001c04a0504a04a050000404a001c),
([c7,c8,a0,d3,b0,d2,c0,c6],0x1000000000000000000001ac040000000),
([c7,c8,c5,a0,b0,o0,c0,c6],0x10000300000028e00000029f00029f000000000),
([c7,c8,c5,a0,b0,g0,c0,c6],0x1000000000000180180000000004b01e030300180),
([c7,c8,c5,a0,b0,j0,c0,c6],0x100000006e006e06e0001b006e000000001e03030030),
([c7,c8,c5,a0,b0,v0,c0,c6],0x100002002a0000018001801800002800000001f000),
([c7,c8,c5,d8,b0,f5,c0,c6],0x101e1000101001ae0001018018001801800000004b01e001a00180),
([c7,c8,c5,a0,b0,k8,c0,c6],0x107102a0101071002c02c02c02c018a1018a7018a10102c02c02c02c02c002c01f0701019c0019c0),
([c7,c8,c5,d3,b0,g4,c0,c6],0x10000000000000000007f001cd00000000),
([c7,d1,c5,a0,b0,e5,c0,c6],0x1000000000703f00050000028004c00000000),
([c7,c8,c5,a0,b0,m7,c0,c6],0x100003001d00001a0001b03bd001ed001ed01d01a03bd0000000),
([c7,c8,c5,a0,b0,x4,c0,c6],0x1001b000000002ad01dc001dc00000004c000005d000),
([c7,c8,c5,a0,b0,x6,c0,c6],0x1000010101000000018018000000000001fd000),
([c7,c8,c5,a0,b0,f9,c0,c6],0x100000001a1010010001b00100000100193a01903030191030),
([c7,c8,c5,a0,b0,c0,w7,c6],0x10000201a000001a001b003bb00602860020703bb0000000),
([c7,c8,c5,a0,b0,c0,d9,c6],0x1000030000001a001b00007b0007b0000000007b),
([c8,c5,a0,b0,e5,c0,d9,c6],0x10000000030000000100001ff0000007b0020),
([c7,c5,a0,b0,e5,c0,m6,c6],0x101a8000000000001a8000100001c000000000),
([c7,c8,c5,a0,d3,b0,g8,c6],0x1000000000000000000060400000000),
([c7,c8,c5,d8,a0,b0,c6,g9],0x10002b007039000700001be00700603960390390390000000),
([c7,c8,c5,a0,b0,c0,x3,c6],0x100000000002ad001dc00000280004c00000000),
([c7,c8,c5,a0,b0,c0,r6,c6],0x101b001dc00000002ad01dc0000000004c000005d000),
([c7,c8,a0,e4,b0,c0,p0,c6],0x1002e00102e02e002e18001801802e2ae02e018001c02e02e051c01805002e002e0002e),
([c7,c8,c5,a0,b0,c0,F3,c6],0x100000000000018000002800000000000),
([c7,c8,c5,a0,b0,c0,B4,c6],0x100000000001001b0000028000700000000),
([c7,c8,c5,a0,b0,c0,k5,c6],0x100000002a00101001b0001000001001f03019030191030),
([c7,c8,c5,a0,b0,c0,c6,a2i],0x1000000000005000006806800000000000),
([c7,c8,c5,a0,b0,c0,c6,M3],0x100000000001cc01b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,s2],0x1000020200202001f029d2020002022802001e801e801e829d0000000),
([c7,c8,c5,a0,b0,c0,c6,u6],0x100001f01f000001f01b0003ba002be02be001f003ba0000000),
([l6,c8,c5,a0,b0,c0,c6,d4],0x10000402000001cc00001cc0001ca001ca000000000),
([c7,d1,c5,a0,b0,c0,c6,d4],0x100003a02bf0070007e050002dd0060690069000000000),
([j9,c8,c5,a0,b0,c0,c6,d4],0x1000040200000400003bc002dc02dc002003bc0000000),
([c8,c5,e3,a0,b0,c0,c6,d4],0x1000002000001cc019d0000019d019d000001c01ec001ec000),
([c8,c5,a0,b0,e0,c0,c6,d4],0x1000000001f00000004000000002bd0002bd00),
([c8,c5,a0,b0,c0,j4,c6,d4],0x10000000000000004b000000001af0001af00),
([c7,c8,c5,a0,b0,c0,c6,M8],0x1002b07202a02a0701cf00005050505001cf01cf000002020701f00501cf),
([c7,c8,c5,a0,b0,c0,c6,a2m],0x1000000000005000006b06b006b00030203030050),
([c7,d1,c5,a0,b0,c0,c6,g6],0x1002800600060000500000000600506069006900506),
([c7,c8,c5,a0,b0,c0,c6,g6],0x1002800600060000500000286060060050602006900506),
([l6,c7,c5,a0,b0,c0,c6,c9],0x10000020000000004f00000000000000),
([i8,c7,c5,a0,b0,c0,c6,c9],0x100001ce02f3001ce01f001a01ce0199003018e199000000028000000),
([h8,c7,c5,a0,b0,c0,c6,c9],0x1001e9001e903001e90001a01e900019a00000000000000),
([j9,c7,c5,a0,b0,c0,c6,c9],0x100001ee02001ee0001a01ee0001bf00000000000000),
([c7,c5,e3,a0,b0,c0,c6,c9],0x1001c001c030301c0004f01c0003001c01c0050001c000000),
([c7,c5,j8,a0,b0,c0,c6,c9],0x100000000000000000000000002f000),
([c7,c5,d8,a0,b0,c0,c6,c9],0x1000001a01a00000000000004f000000000),
([c7,c5,i6,a0,b0,c0,c6,c9],0x100000201a00000000000004f0000001aa000),
([c7,c5,a0,l4,b0,c0,c6,c9],0x100299002990201a02990000299000004f0004f0500000000),
([c7,c5,a0,e4,b0,c0,c6,c9],0x1001c001c0201eb01c00001c000001c01c005000000199000),
([c7,c5,a0,d7,b0,c0,c6,c9],0x1001ad001ad0001ad00001ad01a01a01a01a01ad0000501eb003a0030301a03),
([c7,c5,a0,d3,b0,c0,c6,c9],0x10000000000019e0002a0019e00005000002f000),
([c7,c5,a0,b0,e0,c0,c6,c9],0x1005f005f0005f0303005f00001a05f0005029f005f000000),
([c7,c5,a0,b0,d5,c0,c6,c9],0x100001c00000001c00004f01c001c001c000000300),
([c7,c5,a0,b0,f5,c0,c6,c9],0x1001b802a1ae01b80001b802a01a001b8000001b804f04f0504f001b801f01a001a004f),
([c7,c5,a0,b0,e5,c0,c6,c9],0x1000000000001a800002a01a80005000000000),
([c7,c5,a0,b0,c0,j4,c6,c9],0x100600000603000600001a06005002db00000000),
([c7,c5,a0,b0,c0,p0,c6,c9],0x1001c0000000001c00004f01c000000000000),
([c7,c5,a0,b0,c0,n5,c6,c9],0x100600000000060000060050000000000),
([c7,c5,a0,b0,c0,j3,c6,c9],0x1006000000000600001a060050000000000),
([c7,c5,a0,b0,c0,c6,d4,c9],0x1068000680006801f0203a06800001f068050001ec0068000000),
([c7,d1,c5,a0,b0,c0,c6,f4],0x1000000070003880050000500005000005d0005),
([c7,c8,a0,b0,d5,c0,c6,f4],0x100000003d00004a0000180500000500000400),
([c7,c5,a0,b0,c0,c6,c9,f4],0x101c000000000001c0004f001c01c0000000019900),
([c7,c8,c5,a0,b0,c0,c6,q6],0x1000002000001cc0019d000001ec001ec000000000),
([c7,c8,c5,a0,b0,c0,c6,q1],0x100000000002c01b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,m5],0x1000020201fb00003901b0001be0039003903900390000000),
([c7,c8,c5,a0,b0,c0,c6,j6],0x100000002b02b02b01df01b00002b000002b001901901901fe0192b01fe0),
([c7,d1,c5,a0,b0,c0,c6,d0],0x100000007102c1a0102c0500002c0600005b001902bf019030192c0303),
([c7,c8,l5,a0,b0,c0,c6,d0],0x100000001820201018a00005c05c051c00005b0030203030205c0),
([e8,c8,c5,a0,b0,c0,c6,d0],0x10000000202010107d0000201f90000200020190302030),
([c7,c8,c5,a0,b0,c0,c6,l8],0x10000000000401b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,q8],0x1000000000018a00000000005b000001d000),
([c7,c8,c5,a0,d5,c0,c6,d0],0x100005c00000005c005c00000005b05c03000000),
([c7,c5,a0,b0,c0,c6,c9,i0],0x101cf00001cf0001cf020001cf0000501cf0004f0000001f00),
([c7,c5,a0,b0,c0,c6,c9,d0],0x106b0000000000206b0201a02a01c06b000020306b0203030203),
([c7,c5,a0,b0,c0,c6,c9,g9],0x10600006000000060001ae01c0600000000000),
([h8,c7,j5,c8,c5,a0,b0,c0,c6],0x1000000000001e90006d0030007900000006d0001f00006d000),
([j9,c7,j5,c8,c5,a0,b0,c0,c6],0x1000000000001ee00018b00200019b00020000000000018b02800),
([i8,c7,j2,c8,c5,a0,b0,c0,c6],0x1000000000001ce07a000007a01d03b03c007a07a01d07a03c000207a007a07a01ce03c7a0),
([h8,c7,j2,c8,c5,a0,b0,c0,c6],0x10000000000000000001d00000000000007a00000),
([j9,c7,j2,c8,c5,a0,b0,c0,c6],0x10000000000000000001d0000007a00000001d000280280),
([c7,c8,c5,s9,e3,a0,b0,c0,c6],0x10000000001d00001d00000000000000000000000),
([c7,c8,c5,p8,e3,a0,b0,c0,c6],0x100000001d01d001d020001800590004000301d0003c01c0001d000000),
([c7,c8,c5,u5,e3,a0,b0,c0,c6],0x10000000001d000000000000000006d000000000019a),
([c7,c8,c5,p3,e3,a0,b0,c0,c6],0x10000000001d00001d000000001b0000018b01c00001d0001b001bf),
([c7,c8,c5,e3,j8,a0,b0,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,e3,d8,a0,b0,c0,c6],0x100040001800030000100000000000000000000000),
([c7,c8,c5,e3,i6,a0,b0,c0,c6],0x100000000019c00002a00000000000001c0000000000),
([c7,c8,c5,j8,a0,i7,b0,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,d8,a0,f3,b0,c0,c6],0x10001000100018000010000018000000000000000000),
([i8,c7,c8,c5,a0,e4,b0,c0,c6],0x100003b1f02e03b03b003b005902e0400019902e003b3c00002e04000590020000001c0),
([h8,c7,c8,c5,a0,e4,b0,c0,c6],0x10000000007900000000006d00000000000000000),
([j9,c7,c8,c5,a0,e4,b0,c0,c6],0x100000000019b000000000018b000000000000400001c0),
([c7,c8,c5,i6,a0,q9,b0,c0,c6],0x100000020000000100000000000000000000000),
([c7,k2,c8,c5,a0,d7,b0,c0,c6],0x1004002b000702d0290290005e05e05e01ad05e05e05e01ad05e005e005e005e000000001ad0),
([c7,d1,c8,c5,a0,d7,b0,c0,c6],0x10000000029000000000002805e000002805e0000000000),
([c7,j2,c8,c5,a0,d7,b0,c0,c6],0x10000000029000000000000000000290000007a0000),
([c7,c8,c5,e3,a0,d7,b0,c0,c6],0x100001fe00004005801d00007019f000040030001c00000000000),
([c7,c8,c5,d8,a0,d7,b0,c0,c6],0x1010002b00070010101fb00700006c001db010101a02900005e000000000),
([c7,c8,c5,i6,a0,d7,b0,c0,c6],0x100002b000070000010719c000004900401a07000701ad7000000000),
([o5,c7,c8,c5,a0,d3,b0,c0,c6],0x100000000000000000002800000000019e00000000),
([l6,c7,c8,c5,a0,d3,b0,c0,c6],0x1000000000000000000000000000000000000),
([h8,c7,c8,c5,a0,d3,b0,c0,c6],0x100000000000000000001e900000000000000000),
([j9,c7,c8,c5,a0,d3,b0,c0,c6],0x100000000000000000001ee000000000000000019e0),
([c7,k2,c8,c5,a0,d3,b0,c0,c6],0x100040074002a007f07f0000403e019e03e03e019e019e03e02a03e03e040000000400019e0),
([c7,d1,c8,c5,a0,d3,b0,c0,c6],0x100000000000000000002803e00000603e0000000000),
([c7,j2,c8,c5,a0,d3,b0,c0,c6],0x10000000000000000000280000002800000000000),
([c7,c8,c5,e3,a0,d3,b0,c0,c6],0x10000000000180000000000000001c00000000000),
([c7,c8,c5,d8,a0,d3,b0,c0,c6],0x10004800000010000000000000000003e000000000),
([c7,c8,c5,i6,a0,d3,b0,c0,c6],0x100000700000000100000000000002a019e000000000),
([c7,c8,c5,a0,l4,d7,b0,c0,c6],0x100002b000000002d00000000001a00005e0000000000),
([c7,c8,c5,a0,l4,d3,b0,c0,c6],0x1000000000000000000000000029903e0000000000),
([c7,c8,c5,a0,e4,d7,b0,c0,c6],0x100002b0002901029029029010290290019f02e0404002ae01eb0290002905e0000000040),
([c7,c8,c5,a0,e4,d3,b0,c0,c6],0x100000000000007f0000000000001c03e03e000000000),
([c7,c8,c5,a0,d7,b0,w4,c0,c6],0x100000001fe00000400040000000300002ac0000000000),
([c7,k2,c8,c5,a0,b0,e0,c0,c6],0x10040400000005a0005005a05f0000001f0001d00000000000),
([c7,j5,c8,c5,a0,b0,e0,c0,c6],0x100000000000000005f000000300000000000000),
([c7,z2,c8,c5,a0,b0,e0,c0,c6],0x100000000000000005f005f0000300000000000000),
([c7,d1,c8,c5,a0,b0,e0,c0,c6],0x10069000000000000005f002805f0006900601d00000000000),
([c7,j2,c8,c5,a0,b0,e0,c0,c6],0x100000000000000000000000001d00000001d0000),
([c7,c8,c5,e3,a0,b0,e0,c0,c6],0x100000000000001c800000000000000000000000),
([c7,c8,c5,j8,a0,b0,e0,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,E9,a0,b0,e0,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,d8,a0,b0,e0,c0,c6],0x1000004000001a000030000000000000000000000),
([c7,c8,c5,i6,a0,b0,e0,c0,c6],0x10000000000000019c00000000000005f000000000),
([c7,c8,c5,a0,l4,b0,e0,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,e4,b0,e0,c0,c6],0x1000000000000005a00000000000005a0000040000),
([c7,c8,c5,a0,d3,b0,d6,c0,c6],0x1000000000000000000000000001890000000000),
([c7,c8,c5,a0,d7,b0,e0,c0,c6],0x100000001fe00000400405a0000000300005f0000000000),
([c7,c8,c5,a0,d3,b0,e0,c0,c6],0x1000000000000000000000000005f0000000000),
([c7,c8,c5,a0,b0,w5,e0,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,b0,n0,e0,c0,c6],0x100000000000000000000000005f00000000000),
([c7,c8,c5,a0,d7,b0,r0,c0,c6],0x100000019f0000004029006c0000004000000000000000),
([l6,c7,c8,c5,a0,b0,d5,c0,c6],0x1000000000000001800000001800006a00000001d0000),
([i8,c7,c8,c5,a0,b0,d5,c0,c6],0x10018c1d06a03000003b03b0405900040306a01ce3c0005906a06a018c006a05900000018001c0),
([F1,c7,c8,c5,a0,b0,d5,c0,c6],0x1000000000000003d00003c00059000000000000000),
([h8,c7,c8,c5,a0,b0,d5,c0,c6],0x1000000000000001b900006d0001b9000000000000000),
([j9,c7,c8,c5,a0,b0,d5,c0,c6],0x1000000000000001c9000018b0001c900006a00000001d0001c0),
([c7,c8,c5,j8,a0,b0,d5,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,M9,a0,b0,d5,c0,c6],0x100000000000000000003d00000000000000000),
([c7,c8,c5,d8,a0,b0,d5,c0,c6],0x100000400000180000000001800000000504a00000000),
([c7,c8,c5,i6,a0,b0,d5,c0,c6],0x1000000000000001000001800000004901c04a00000000),
([c7,c8,c5,a0,d3,b0,d2,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,d7,b0,d5,c0,c6],0x1000000000000402906c04a0000004000000000000000),
([c7,c8,c5,a0,d3,b0,d5,c0,c6],0x100000000000000018000000000001c0000000000),
([c7,c8,c5,a0,b0,e0,d5,c0,c6],0x10000001c800000000000001b01c8000000001c800000000),
([c7,c8,c5,a0,b0,u9,d5,c0,c6],0x1000000000019f0000000001b03d0000000000000000),
([c7,c8,c5,a0,b0,l0,d5,c0,c6],0x100000000001b0000180000003d000001c00000000000),
([c7,c8,c5,e3,a0,b0,o0,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,b0,e0,o0,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,b0,d5,o0,c0,c6],0x1000000000000000000003d000000001c80000018c000),
([c7,c8,c5,a0,d7,b0,D7,c0,c6],0x1001a02900001df000029010000002906c06c02901a0290290029029000029004000),
([c7,c8,c5,d8,a0,b0,j0,c0,c6],0x10701010101000010101fb00000001db0010100701000000000000),
([i8,c7,c8,c5,a0,b0,f5,c0,c6],0x1001f01e3b001e003b0000003b03b03b01a01e03b3c000001e00003b001f0700003b01b80),
([h8,c7,c8,c5,a0,b0,f5,c0,c6],0x1007901e790000790000001b9007901a01e06d79000001e0040079001f0004007900),
([j9,c7,c8,c5,a0,b0,f5,c0,c6],0x10019b01e19b000019b0000001c90019b01a01e018b19b00004000000001e0040019b01b80),
([c7,c8,c5,i6,a0,b0,k8,c0,c6],0x10020700000000070000004900010070000000000000),
([c7,c8,c5,a0,d7,b0,f5,c0,c6],0x100029001e001df000029010000002906c06c02901a029029000290000290404000),
([c7,c8,c5,a0,d3,b0,g4,c0,c6],0x10000000000000000000000003e007f07f000000000),
([c7,c8,c5,a0,d3,b0,f5,c0,c6],0x10007f0100001e0007f010000000028d07f02a07f07f07f01b807f00007f004000),
([c7,c8,c5,a0,b0,e0,f5,c0,c6],0x1005a05a30401e405a019c040005a01a0000001c8028e005a01a05a05a005a05a0040405a00000),
([c7,c8,c5,a0,b0,e0,a2j,c0,c6],0x1000000000000000000000000000000000000),
([c7,k2,c8,c5,a0,b0,e5,c0,c6],0x10000001070003f0004c004c01a804c01a804c01a804c0204c020000000200001a80),
([c7,j5,c8,c5,a0,b0,e5,c0,c6],0x100000000000000000028004c0000003f00000000003),
([c7,N6,c8,c5,a0,b0,e5,c0,c6],0x10000000000000000001a8000000000000000000),
([c7,d1,c8,c5,a0,b0,e5,c0,c6],0x100000000000000000028004c000028004c0000000000),
([c7,j2,c8,c5,a0,b0,e5,c0,c6],0x100000000000000000028000000000000000000),
([c7,c8,c5,e3,a0,b0,e5,c0,c6],0x1000000300000000300000000001c000000000000),
([c7,c8,c5,j8,a0,b0,e5,c0,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,F2,a0,b0,e5,c0,c6],0x10000000000000000000000000001a8000000000),
([c7,c8,c5,d8,a0,b0,e5,c0,c6],0x10000010100001000000000000000004c000000000),
([c7,c8,c5,i6,a0,b0,e5,c0,c6],0x10000002a000000001000000000000701a8000000000),
([c7,c8,c5,a0,l4,b0,e5,c0,c6],0x100000010000300003f0000000000299004c0000000000),
([c7,c8,c5,a0,e4,b0,e5,c0,c6],0x10000001000000003f00000000001c004c04c000000000),
([c7,c8,c5,a0,v1,b0,e5,c0,c6],0x1000000000000000000000000001a80000000000),
([c7,c8,c5,a0,d7,b0,e5,c0,c6],0x10000000000001029003f0000000001ad000000000000),
([c7,c8,c5,a0,d3,b0,e5,c0,c6],0x100000000000000000000000019e001a80000000000),
([c7,c8,c5,a0,b0,e0,e5,c0,c6],0x100000000030000000000000005f000000000000),
([c7,c8,c5,a0,b0,d5,e5,c0,c6],0x1000000000000000000003d00001c000000000000),
([c7,c8,c5,a0,b0,f5,e5,c0,c6],0x1000003f03f0001003f0103f000002ad0003f02a03f01b8103f003f00001a03f003f00),
([c7,j5,c8,c5,a0,b0,c0,j4,c6],0x1020000000000000006000000300000000000000),
([c7,j2,c8,c5,a0,b0,c0,j4,c6],0x100000000000000000000000001d00000007a0000),
([c7,c8,c5,a0,e4,b0,c0,j4,c6],0x10000040000000004e0002e00000000007000002e0000),
([c7,c8,c5,a0,d3,b0,c0,j4,c6],0x10000000000000000000000000060000000000),
([c7,c8,c5,a0,b0,d5,c0,j4,c6],0x1000000000000000001b000288000500000288000006a000),
([c7,c8,c5,a0,b0,f5,c0,j4,c6],0x101a01e004e01e4e01e4e001e0004e01e01e00001e1800288004e01a01e01e04e004e004b001e01e01e000),
([c7,c8,c5,a0,b0,e5,c0,d9,c6],0x10000000030030000000000000007b00000000000),
([c7,c8,c5,a0,d3,b0,c0,p0,c6],0x100000000000000018000000000001c0000000000),
([c7,c8,c5,a0,b0,e5,c0,r6,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,d3,b0,c0,n5,c6],0x10000000000000000000000000060000000000),
([c7,c8,c5,a0,b0,e5,c0,F5,c6],0x100000000001000003f000000004c003f00000000000),
([c7,j5,c8,c5,a0,b0,c0,j3,c6],0x1000000000000000000006e0000006e0000000000),
([c7,j2,c8,c5,a0,b0,c0,j3,c6],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,e4,b0,c0,j3,c6],0x1000000000000006e0002e0000000006e06e000000000),
([c7,c8,c5,a0,d3,b0,c0,g8,c6],0x10000000000000000000000000060000000000),
([c7,c8,c5,a0,d3,b0,c0,j3,c6],0x10000000000000000000000000060000000000),
([c7,c8,c5,a0,b0,d5,c0,j3,c6],0x1000001b0000000000001b0003d00050000000000000),
([c7,c8,c5,a0,b0,f5,c0,j3,c6],0x10101e0006e06e01001e006e01e01e00001e1800006e01a01e01e06e06e06e0001e001e01e01e00),
([c7,c8,c5,a0,b0,e5,c0,k5,c6],0x1000000000000001010000000000000000030000),
([c7,c8,c5,a0,b0,d5,c0,a2o,c6],0x1000000000000000000003d00050000000000000),
([c7,k2,c8,c5,a0,b0,c0,c6,d4],0x1001a0040000007e0500002dd0068000000200400000000000),
([c7,j5,c8,c5,a0,b0,c0,c6,d4],0x1001d00000000000000068000000200000002000000),
([c7,d1,c8,c5,a0,b0,c0,c6,d4],0x100003a00000000000028068006800060200400000000000),
([c7,j2,c8,c5,a0,b0,c0,c6,d4],0x100004000000000000000000000200000000000),
([c7,a2k,c8,c5,a0,b0,c0,c6,d4],0x10000400000000000068000000000200000000000),
([c7,c8,c5,e3,a0,b0,c0,c6,d4],0x10000000000019d000001b00000000000000000000),
([c7,c8,c5,j8,a0,b0,c0,c6,d4],0x1000000000000000000000000000000000000),
([c7,c8,c5,d8,a0,b0,c0,c6,d4],0x1000000400004b00000000000000000000000000),
([c7,c8,c5,i6,a0,b0,c0,c6,d4],0x100001f00000000001f000000000000068000000000),
([c7,c8,c5,M7,a0,b0,c0,c6,d4],0x100004000000000040000000000000000000000),
([c7,c8,c5,a0,l4,b0,c0,c6,d4],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,e4,b0,c0,c6,d4],0x10000400000000007e001b000000000002dd000000000),
([c7,c8,c5,a0,d7,b0,c0,c6,d4],0x1000000000007004007e000000003a000680000000000),
([c7,c8,c5,a0,d3,b0,c0,c6,d4],0x100000000000000000000000000680000000000),
([c7,c8,c5,a0,i9,b0,c0,c6,d4],0x1001f0002000000400040018c000000401f03a0068000040000400),
([c7,c8,c5,a0,b0,e0,c0,c6,d4],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,b0,d5,c0,c6,d4],0x10000000000000000000019d0000000019d00000000),
([c7,c8,c5,a0,b0,f5,c0,c6,d4],0x1001a007e07e04b04000007e04b0001cc00019d007e001f07e07e007e000404b07e0407e01cc0),
([c7,c8,c5,a0,b0,e5,c0,c6,d4],0x100000001f0001f0000000000000006800000000000),
([c7,c8,c5,a0,b0,m7,c0,c6,d4],0x100000001f0000000000000001ed0006800000000000),
([l6,c7,c8,c5,a0,b0,c0,c6,f4],0x100000000000000000000000005d000000040000),
([i8,c7,c8,c5,a0,b0,c0,c6,f4],0x1005d0040003b0000059004001ce3c019905d00005d05d05d0405d059005d0205d005d1805d05d1c0),
([h8,c7,c8,c5,a0,b0,c0,c6,f4],0x100000000000000006d00000000000000005d0000),
([j9,c7,c8,c5,a0,b0,c0,c6,f4],0x1000000000000000018b0000000005d000000040001c0),
([a2q,c7,c8,c5,a0,b0,c0,c6,f4],0x1000000000000000018b0000000005d00000000000),
([c7,c8,c5,j8,a0,b0,c0,c6,f4],0x1000000000000000000000000000000000000),
([c7,c8,c5,d8,a0,b0,c0,c6,f4],0x100001004000018000000000000000005000000000),
([c7,c8,c5,i6,a0,b0,c0,c6,f4],0x100002a000000000010000000000004901c000000000),
([c7,c8,c5,N1,a0,b0,c0,c6,f4],0x10000400000000004000000000000490000000000),
([c7,c8,c5,a0,d7,b0,c0,c6,f4],0x100000000000297004003880000000000000000005d000),
([c7,c8,c5,a0,d3,b0,c0,c6,f4],0x100000000000000018000000000001c0000000000),
([c7,c8,c5,a0,B2,b0,c0,c6,f4],0x100000000000400001800003d000000000000040000),
([c7,c8,c5,a0,b0,e0,c0,c6,f4],0x10000000000000000000000000000000004000),
([c7,c8,c5,a0,b0,e5,c0,c6,f4],0x100000000000000000000000001c00000000000),
([c7,c8,c5,a0,b0,x4,c0,c6,f4],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,j4,c6,f4],0x100000000000000000000000050000000005d000),
([c7,c8,c5,a0,b0,c0,j3,c6,f4],0x10000000000000000000000005000000000000),
([c7,c8,c5,a0,b0,c0,c6,d4,f4],0x1019d000000040000000001b0000000000000000000),
([c7,c8,c5,e3,a0,b0,c0,c6,q6],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,d4,q6],0x10000000000000000019d0000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,f4,q6],0x10000000400000000000000000000000000000),
([c7,c8,c5,j8,a0,b0,c0,c6,q1],0x1000000000000000000000000000000000000),
([c7,c8,c5,d8,a0,b0,c0,c6,m5],0x100001001fb00001ae00001fb0000000000000000000000),
([i8,c7,c8,c5,a0,b0,c0,c6,i0],0x1001fd003b0000003b03b00003b01ce3c01f01fd0000001fd04003b0002000001cf0),
([h8,c7,c8,c5,a0,b0,c0,c6,i0],0x1000079000000790000006d00000000000000000000),
([j9,c7,c8,c5,a0,b0,c0,c6,i0],0x1000019b00000019b00000018b000000000000000040001cf0),
([c7,c8,c5,a0,d7,b0,c0,c6,i0],0x10010000002b000002902902902900001802905e0029000000000000),
([c7,c8,c5,a0,d3,b0,c0,c6,i0],0x1000000000000007f000000003e00001cf0000000000),
([c7,c8,c5,a0,b0,e0,c0,c6,i0],0x100000005a000000005a0000000000000000004000),
([c7,c8,c5,a0,b0,e5,c0,c6,i0],0x100000000001000003f00000004c0001cf00000000000),
([c7,c8,c5,a0,b0,c0,j4,c6,i0],0x100000004e0040000004e0000000000000000001fd000),
([o5,c7,c8,c5,a0,b0,c0,c6,d0],0x1000000000005000000000000000006b000002c000),
([l6,c7,c8,c5,a0,b0,c0,c6,d0],0x1001900000001900182000000201900001902019019000019019019019c00200),
([i8,c7,c8,c5,a0,b0,c0,c6,d0],0x10019000003b00003590003001ce3c0301900001901901900190300020002c0306b0),
([h8,c7,c8,c5,a0,b0,c0,c6,d0],0x10019000007900001b93000001e96d030190000190190190301903001901f0002c0300),
([j9,c7,c8,c5,a0,b0,c0,c6,d0],0x100190000019b00001c92000001ee18b020190000190201901900000019030192c0306b190),
([e8,c7,c8,c5,a0,b0,c0,c6,d0],0x10019000001d000030003001d1f903019000019020190302030002019030192c0306b190),
([c7,k2,c8,c5,a0,b0,c0,c6,d0],0x100100000202002c05b0005b05b05b06b05b05b06b05b05b0205b0005b0020000006b02),
([c7,j5,c8,c5,a0,b0,c0,c6,d0],0x1000000000005000002800005b0000002c00000000003),
([c7,d1,c8,c5,a0,b0,c0,c6,d0],0x1000000000005000002800005b00600005b00000000003),
([c7,j2,c8,c5,a0,b0,c0,c6,d0],0x10000000000050000000000000002c0007a00000003),
([c7,N3,c8,c5,a0,b0,c0,c6,d0],0x1000000000005000006b00005b0000000001d0000000),
([c7,c8,c5,e3,a0,b0,c0,c6,d0],0x10030000058000030203030205c05c00302001c03030000030203030000),
([c7,c8,c5,j8,a0,b0,c0,c6,d0],0x1000000000000000018000000000000000000300),
([c7,c8,c5,d8,a0,b0,c0,c6,d0],0x100102b00010101a0010102001001810000101001a010005b00100001901a00),
([c7,c8,c5,i6,a0,b0,c0,c6,d0],0x1001a00000001a0000010018200000200201a00206b20020000019300),
([c7,c8,c5,q2,a0,b0,c0,c6,d0],0x1001000002c00100020010020000020020100200020000019300),
([c7,c8,c5,a0,l4,b0,c0,c6,d0],0x100100000302c01000002c001818a00002c000202c002c00020000000),
([c7,c8,c5,a0,e4,b0,c0,c6,d0],0x1001000002020102c002c0102c005c05c0101002ae00202c002c05b0020000192c0020),
([c7,c8,c5,a0,d7,b0,c0,c6,j6],0x1000000000007001df001df019f000000000000000001fe000),
([c7,c8,c5,a0,d7,b0,c0,c6,d0],0x1000000000007001002c019f000000000000000003000),
([c7,c8,c5,a0,d3,b0,c0,c6,d0],0x100000000000000102c07c00000000006b000000019c000),
([c7,j5,c8,c5,a0,b0,c0,c6,g9],0x10000000003900500000000039000000390000000000),
([c7,j2,c8,c5,a0,b0,c0,c6,g9],0x10000000000050000000000000000000000000),
([c7,c8,c5,a0,e4,b0,c0,c6,g9],0x100004000000000039001b002e0000000039039000000000),
([c7,c8,c5,a0,d3,b0,c0,c6,g9],0x100000000000000007c000000000060000000000),
([c7,c8,c5,a0,b0,e0,c0,c6,d0],0x1003003019c019000005a0002019c01c8300030005f030300000301f0300000),
([c7,c8,c5,a0,b0,e0,c0,c6,l8],0x100000000000000001c800000000000000000000),
([c7,c8,c5,a0,b0,d5,c0,c6,d0],0x100005c00000000002c018a01b00005c01000000006a0003030030),
([c7,c8,c5,a0,b0,d5,c0,c6,q8],0x1000000000000000000003d0000000000000000),
([c7,c8,c5,a0,b0,d5,c0,c6,g9],0x100000000000000001b00003d00500000000000000),
([c7,c8,c5,a0,b0,f5,c0,c6,d0],0x10010010202c001010002c0100018a0002c018a02c002a02c02c002c001000192c019c02c00),
([c7,c8,c5,a0,b0,e5,c0,c6,d0],0x1000000000000002c001dc0000000006b000000030000),
([c7,c8,c5,a0,b0,f9,c0,c6,d0],0x100000000000100100000000000000001900030000),
([c7,c8,c5,a0,b0,f5,c0,c6,g9],0x100001e39003901e001e001e039070001e18001e0003901e01ae01e0390039001e001e01e001e00),
([c7,c8,c5,a0,b0,c0,j3,c6,i0],0x10000000000000006e00000006e00000000000000),
([c7,c8,c5,a0,b0,c0,c6,d4,i0],0x100000007e0400000007e000000000000000000000),
([c7,c8,c5,a0,b0,c0,j4,c6,d0],0x100302019019000019004e001a0002883001900002db0301901900001900019019000),
([c7,c8,c5,a0,b0,c0,c6,d4,a2l],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,p0,c6,d0],0x1000000000000010001b00000100000000001900000),
([c7,c8,c5,a0,b0,c0,n5,c6,d0],0x10000000000000000180000000000000001900000),
([c7,c8,c5,a0,b0,c0,j3,c6,d0],0x10000000000000100102cb0000000000000001900000),
([c7,c8,c5,a0,b0,c0,c6,d4,d0],0x1020003a030190020007e02000019d202000006800202bf00002002001f02020),
([c7,c8,c5,a0,b0,c0,c6,f4,d0],0x105c00000000000200001b00000000000005d02000000),
([c7,c8,c5,a0,b0,c0,c6,i0,d0],0x1000010100000000002c018a02c00002c005b0202c000020192c000000),
([c7,c8,c5,a0,b0,c0,c6,d4,l8],0x1000000000000000019d00000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,d0,l8],0x1000000000002000005c0000000000000019000000),
([c7,c8,c5,a0,b0,c0,c6,f4,q8],0x1000000000000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,d0,q8],0x10000000000020000005c0000000000001901d000000),
([c7,c8,c5,a0,b0,c0,c6,d0,N4],0x10000000000002c00005c0180000000000001901d000000),
([c7,c8,c5,a0,b0,c0,c6,f4,g9],0x101b0000000000000001b002af0000500000000000000),
([c7,c8,c5,a0,b0,c0,c6,f4,a2r],0x10000000000000000000000500000000000000),
([c7,c8,c5,a0,b0,c0,c6,i0,g9],0x1000000040000000039018000000039039000000000000),
([c7,c8,c5,a0,b0,c0,c6,d0,g9],0x10000000000020002b005c02af0000000000001900190190000),
([c7,c8,c5,a0,b0,c0,c6,d0,N5],0x1000000000002000005c0000000000000190000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D8 : List StD := ([
([c7,c8,c5,d8,a0,i3,c6],0x102b0707800700048007060486078078078000000),
([c7,d1,c5,a0,b0,m7,c6],0x100301d0003df0003de00690281d01d00000000),
([h8,c7,c5,a0,b0,e9,c6],0x1003030029a01a0019a019a000600000280000),
([c7,d1,c5,a0,b0,f9,c6],0x100002e81a002e800002e80028002de00193a03030192e80303),
([c7,c8,c5,a0,s3,c0,c6],0x100000002a800002f0000000000),
([c7,d1,c5,r7,b0,c0,c6],0x10000007000049060006001cb01cb01cb0006),
([c7,c8,c5,r7,b0,c0,c6],0x1000000000000000000000),
([e8,c8,l5,a0,b0,c0,c6],0x1000020102c90007d07d000039d00201a901d01a92c907d0),
([c8,c5,a0,a4A,b0,c0,c6],0x10000000000000000070000),
([c8,c5,a0,R2,b0,c0,c6],0x10000000000000000070000),
([c7,c5,a0,a3T,b0,c0,c6],0x10000028000006000000001cb000),
([c7,c8,a0,Q6,b0,c0,c6],0x10000000000007000000000),
([c7,c8,a0,Q7,b0,c0,c6],0x10000000000007000000000),
([c7,d1,a0,i7,b0,c0,c6],0x10000000004a000000000000),
([c7,c8,a0,i7,b0,c0,c6],0x10000000000004a000000000),
([c7,c8,a0,B5,b0,c0,c6],0x100200000000007000000000),
([c7,s4,a0,f3,b0,c0,c6],0x10010100010003800380380380000019800038),
([c7,c8,a0,B9,b0,c0,c6],0x10000000000007000000000),
([c7,d1,a0,f3,b0,c0,c6],0x102e0102e000100038003800380380001cb01cb000),
([c7,c8,a0,f3,b0,c0,c6],0x102e0102e0001000380002e00380000000),
([c7,c8,g7,k1,b0,c0,c6],0x102e01a02e0004b0000002e000000000),
([c7,c8,a0,k1,b0,c0,c6],0x102e01a02e0004b0000002e000000000),
([c7,c8,a0,C0,b0,c0,c6],0x102e0102e00010000002e000000000),
([c7,c5,a0,x9,b0,c0,c6],0x100201eb002b02a00001c01c004901c00001990200),
([c7,c8,a0,O7,b0,c0,c6],0x1000000000004a04a004a0000000),
([c7,c5,a0,d7,b0,e9,c6],0x10000028001a101010100000103a0603030103),
([c8,c5,a0,b0,v3,c0,c6],0x1000000000000000000000),
([d1,c5,a0,b0,d6,c0,c6],0x100000000001ba00000000000),
([c8,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([c7,c5,a0,b0,x8,c0,c6],0x10006000000607f000000006000),
([c5,a0,b0,d6,r5,c0,c6],0x1000000000000018900000000),
([c7,c8,p8,a0,d5,c0,c6],0x10000000000018e03c03c03c0000000),
([c7,c8,a0,b0,s5,c0,c6],0x10000000000000002000000),
([c7,c8,a0,d7,d2,c0,c6],0x10000000000000004000000),
([c7,d1,a0,b0,d2,c0,c6],0x1000000000018f000003e00000069),
([c7,c8,a0,b0,d2,c0,c6],0x10000000000000003e000000),
([c7,c8,a0,b0,v2,c0,c6],0x1000000000002f01018c004000000),
([c7,h9,a0,b0,d5,c0,c6],0x10000104000004a050505050500004005),
([c7,c8,a0,b0,R5,c0,c6],0x10000000000004a0004a000000),
([c8,a0,b0,d6,d2,c0,c6],0x10000000000000000000004),
([c7,a0,b0,r5,d2,c0,c6],0x1000000000000001ac0000000),
([c8,c5,a0,b0,n6,c0,c6],0x1000000000039e00000000000),
([c7,c8,c5,a0,y3,c0,c6],0x10000000000007000000000),
([c7,c5,a0,b0,F9,c0,c6],0x102b001010101b80001b8004f04f04f04f00201a0201a004f),
([c7,c8,f3,b0,f5,c0,c6],0x10710380380101001eb10380380103803803803803804b0703801a04b0),
([c8,c5,b0,d6,g4,c0,c6],0x10000000000000000001ba000),
([c7,c5,b0,r5,g4,c0,c6],0x10000001cd000000000000000),
([c7,c8,b0,d2,g4,c0,c6],0x1000000000000018f00000000),
([d1,c5,a0,b0,c0,d9,c6],0x1000001d000001bb00000000000),
([c8,c5,a0,b0,c0,d9,c6],0x10000000000100000000000),
([c7,c5,a0,b0,c0,P4,c6],0x100003060006001a002db002db0000000),
([c5,a0,b0,c0,d9,m6,c6],0x100000000030007b0001000000),
([c7,c8,a0,f3,b0,c6,g9],0x1002e02b02e002b02e001d8002e02cf01d82cf01d80702e002e0002e),
([c7,c5,a0,b0,c0,P9,c6],0x10000000060039c001c000000000),
([c8,c5,a0,b0,d6,g8,c6],0x10000000000000000000040),
([c8,c5,a0,b0,c0,y2,c6],0x1000000000039f00000000000),
([c7,c5,a0,b0,r5,g8,c6],0x100060000006000000000000),
([c7,c5,a0,b0,c0,a3X,c6],0x10000000060000000000000),
([c7,c8,a0,b0,d2,g8,c6],0x10000000000000004000000),
([c7,c8,c5,b0,g4,g8,c6],0x100000000000001de00000000),
([c7,c5,a0,b0,g0,c6,c9],0x100000001fc00001fc000001fc01f0303004f),
([c7,c5,a0,b0,c0,a3Y,c6],0x100000000600100000000000),
([c8,c5,a0,b0,c0,C1,c6],0x10000000000100000000000),
([c8,c5,g7,b0,c0,c6,d4],0x1000000000000000001ca001ca00),
([c8,k4,a0,b0,c0,c6,d4],0x10000402000001cc000020001ca001ca00),
([c8,c5,a0,b0,k3,c6,d4],0x1000040200000400003ab001af01af002003ab),
([c7,c5,a0,b0,c0,c6,G0],0x1002b002a0203a0000050500500200019900),
([c7,c5,a0,b0,c0,c6,Q8],0x1000000000005000003020303005),
([c7,c5,r7,b0,c0,c6,g6],0x100600000020602a049600002060203af0693af0202),
([c7,F8,a0,b0,c0,c6,g6],0x1001c000006029c206029c000500502df0202df02df69029c2df05),
([c7,c5,a0,b0,c0,c6,g6],0x100000006000050000000000),
([c7,c5,a0,b0,c0,c6,a3i],0x100000006000050000000000),
([c7,c5,a0,b0,c0,c6,a4k],0x100000006000050000000000),
([c7,c5,a0,b0,c0,c6,a4I],0x100000006000050000000000),
([c7,c5,a0,b0,c0,c6,a4V],0x100000006000050000000000),
([c7,c5,g7,b0,c0,c6,c9],0x10000030000000003dc0000000),
([t8,c5,a0,b0,c0,c6,c9],0x100002e902a002e900004f0004f0000000),
([c7,c5,a0,i3,c0,c6,c9],0x10060000060001a060000000000),
([x5,c5,a0,b0,c0,c6,c9],0x100000006000060000000000),
([c7,c5,j7,b0,c0,c6,c9],0x1000000000000000000000),
([e8,c5,a0,b0,c0,c6,c9],0x100000001f902002a01f900002000000),
([k7,c5,a0,b0,c0,c6,c9],0x10060000060001a060000000000),
([c7,k4,a0,b0,c0,c6,c9],0x100000200000000020000000),
([c7,k0,a0,b0,c0,c6,c9],0x100001bc03001bc0002a01bc0002f0000000),
([c7,c5,t0,b0,c0,c6,c9],0x100002fd03002fd00004f0002f0000000),
([c7,a0,i7,b0,c0,c6,c9],0x100000000000000000001aa00),
([c7,a0,f3,b0,c0,c6,c9],0x1000001a01a00002b0000000001aa00),
([c5,a0,b0,d6,c0,c6,c9],0x100000000002f018900002a018900000),
([c7,a0,b0,d2,c0,c6,c9],0x100001ac00000001ac00002a000002f0),
([c7,c5,b0,g4,c0,c6,c9],0x100001cd00000001cd0000000002f0),
([c7,c5,a0,b0,k3,c6,c9],0x100006020060001a060003ac0000000),
([c5,a0,b0,c0,d9,c6,c9],0x10000000003007b00002a07b00000),
([c7,c5,a0,b0,g8,c6,c9],0x1000000060002a060000000000),
([c7,c5,a0,b0,c0,c9,m5],0x100002001a000000003ea000001aa00),
([c7,c5,a0,b0,e9,c6,g9],0x1000000000601ae00000000000),
([c7,c8,c5,a0,q7,d3,b0,c0],0x1000000000000000000007f00000000),
([c7,c8,c5,i6,a0,b0,l0,c0],0x1000000000000028d0000003eb0028d0000000),
([c7,c8,c5,u5,d8,a0,b0,c6],0x100079000004800000000000000000000),
([h8,c7,c8,c5,a0,p4,b0,c6],0x100000790000000000000000002e00000),
([c7,c8,c5,d8,a0,d7,d3,c6],0x1000000480000000000000000000000),
([c7,c8,c5,d8,i6,d7,b0,c6],0x1002b000102d19c002d000000402d018d0002d000000000),
([c7,d1,c5,d8,a0,d7,b0,c6],0x1002b007029029007000000290102ba000000000000),
([c7,c8,c5,d8,a0,i3,b0,c6],0x10102b0070487804800707000480040701a048600000000000),
([c7,c8,c5,a0,B0,d7,b0,c6],0x1002b000000000000001a000000000000),
([c7,c8,c5,a0,p4,d7,b0,c6],0x1002b00000029029006c040401003a00029000002e0000),
([c7,c8,d8,a0,f3,d7,b0,c6],0x1002b000002d01010101fb02d038100018d0001002d000002d00),
([c7,c8,c5,d8,e4,d7,b0,c6],0x1002b000290290010006c040400101eb000290000000040),
([c7,c8,c5,d8,a0,b0,w5,c6],0x100000040000000000000000000000),
([c7,c8,c5,d8,a0,b0,u9,c6],0x10000006c0000000000000000000000),
([c7,c8,c5,d8,a0,d7,d5,c6],0x10000006c000000048000000006c0000000),
([i8,c7,c8,c5,a0,b0,g0,c6],0x1004802d0000003b02f80302f800002d0304802d03b001f04800480483b0481fc0),
([a4D,c7,c8,c5,a0,b0,g0,c6],0x100000000002da0302da00002d030302d079001f004802d02d7900),
([h8,c7,c8,c5,a0,b0,g0,c6],0x100000000002da0302da00002d030302d079001f02d048007900),
([j9,c7,c8,c5,a0,b0,g0,c6],0x100000000002f901a02f90000402d02d000001a0302d019b01fc2d0),
([c7,c8,c5,a0,d7,b0,g0,c6],0x100000000000000000000000003000),
([c7,c8,c5,a0,d3,b0,g0,c6],0x100000000000000000001fc000004804000),
([c7,c8,c5,a0,b0,e0,g0,c6],0x1004030000002d000028e005a0305a000004030048000),
([c7,c8,c5,a0,b0,R0,g0,c6],0x10000000000000000001fc00000030000),
([c7,c8,c5,d8,d7,b0,D7,c6],0x101a04804801df0000010002906c00101a029000000290048000),
([c7,c8,c5,d8,a0,d7,j0,c6],0x1002b002d010101fb0000000102d018d010002d000002d000),
([c7,c8,c5,d8,d7,b0,f5,c6],0x10048001df0000010002906c00101a02900000029040000),
([c7,c8,c5,a0,b0,g0,j0,c6],0x1000000002d0000000000000003002d000),
([c7,c8,c5,a0,b0,e0,a31,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,g0,Q9,c6],0x101a01d00030002d3000028b0004e0304e04e00004b00303000),
([c7,d1,c8,c5,a0,b0,m7,c6],0x1000000000001ed01ed01ed00001ed00000000000),
([c7,j5,c8,c5,g7,b0,c0,c6],0x100000000000000003000000000000),
([c7,j2,c8,c5,g7,b0,c0,c6],0x10000000000000000001d0000007a0000),
([c7,d1,c8,c5,a0,b0,f9,c6],0x1000000000000002de000002de000000000),
([i8,c7,h9,c5,a0,b0,c0,c6],0x10000003b03c00400199029b0000198029b04019803c002019800198019803c1980),
([h8,c7,h9,c5,a0,b0,c0,c6],0x1000000790000000000000000001980006d0),
([j9,c7,h9,c5,a0,b0,c0,c6],0x100000019b00000000000019800018b000400018b0),
([i8,c7,i5,c5,a0,b0,c0,c6],0x1001ab00000003c03c0304d00004d04d01ab03b03c00201ab001ab01ab3c01b81ab0),
([h8,c7,i5,c5,a0,b0,c0,c6],0x100000000006d0304d00004d04d01d04d06d001f001ab006d00),
([j9,c7,i5,c5,a0,b0,c0,c6],0x1000000000018b0204d0000204d04d000004d01d0018b04d0),
([e8,c7,c8,l5,a0,b0,c0,c6],0x10000000007d07d0301a90000201a901d01a92c907d00201a901d01a91807d01a91c0),
([c7,j2,c8,c5,a0,i3,c0,c6],0x10000000000000000000000000000),
([c7,j5,c8,c5,j7,b0,c0,c6],0x10000000000000000000000000000),
([e8,j5,c8,c5,a0,b0,c0,c6],0x10000000000000018800000188000000000),
([k7,j5,c8,c5,a0,b0,c0,c6],0x1000000000000001d9000001d9000000000),
([c7,j2,c8,c5,j7,b0,c0,c6],0x10000000000000000000000000000),
([e8,j2,c8,c5,a0,b0,c0,c6],0x100000000000000000001880000000007a),
([k7,j2,c8,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([e8,N3,c8,c5,a0,b0,c0,c6],0x10000000000000018800000000000000),
([c7,d1,a3S,c5,a0,b0,c0,c6],0x100000000000000000003c000000000),
([c7,c8,a3O,c5,a0,b0,c0,c6],0x100000000000000000006d000000000),
([c7,c8,a3f,c5,a0,b0,c0,c6],0x100000000000000000006d000000000),
([c7,c8,a3P,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a3u,c5,a0,b0,c0,c6],0x100000000000000001ef00018b0002000000),
([h8,c8,z3,c5,a0,b0,c0,c6],0x100000000000000003da0006d0001f00006d00),
([c7,c8,a2U,c5,a0,b0,c0,c6],0x10000000000007a00001e807a00001e807a07a01d07a03c00),
([c7,c8,a3U,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([c7,d1,P7,c5,a0,b0,c0,c6],0x100000000000001d000000000007a0000),
([c7,c8,P7,c5,a0,b0,c0,c6],0x100000000000001d000000000007a0000),
([c7,c8,a3g,c5,a0,b0,c0,c6],0x10000000000000000000000000000),
([j9,c8,u8,c5,a0,b0,c0,c6],0x10000000000000000000000001d0000),
([c7,c8,c5,O5,a0,b0,c0,c6],0x10000000001d000019b0000000019b0001da001b00),
([c7,c8,a2J,k4,a0,b0,c0,c6],0x100000001d00002000580020000002000000),
([c7,c8,O5,k4,a0,b0,c0,c6],0x10000000001d00001d0580000003cf00001da000180),
([c7,d1,c5,p8,a0,b0,c0,c6],0x10000000100003c000002a0000000000003c),
([c7,a2R,c8,k0,a0,b0,c0,c6],0x1000000000001bc03c003c002a03c0590000000000593c),
([c7,j2,c8,k0,a0,b0,c0,c6],0x10000000000000000001d0000000000),
([c7,c8,c5,O8,a0,b0,c0,c6],0x10000000001b000000000000000001b00),
([c7,c8,O8,k0,a0,b0,c0,c6],0x100000000018c000059000000001bc000000590),
([c7,c8,c5,e3,a0,s3,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a2C,a0,b0,c0,c6],0x1000000000000000000000000001b00),
([c7,c8,c5,a3b,a0,b0,c0,c6],0x1000000000000000000000000001b00),
([c7,d1,c5,p3,a0,b0,c0,c6],0x10000000001d00000000000600001da00500),
([i8,c8,c5,p3,a0,b0,c0,c6],0x1000000001da01d000001990019901da0001d00201da001da01d01da01da),
([h8,c8,c5,p3,a0,b0,c0,c6],0x10000000001d00000000000002d8001da0000),
([c7,c8,c5,O2,a0,b0,c0,c6],0x1000000001d01d007d001d0207d0301d00000201d01d007d00),
([c7,c5,p3,a2E,a0,b0,c0,c6],0x1000000000000601d00000001bf00001d0001c0),
([c7,c8,c5,d8,a0,b0,f9,c6],0x102b0001a00100010000010101a00002de0000019000),
([c7,c8,l5,q2,a0,b0,c0,c6],0x100000100180018a000018a018a018a0201003ef00000001d00),
([c7,d1,c5,a0,t7,b0,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,u3,b0,c0,c6],0x1000001cb00000000000000000000000),
([c8,c5,e3,a0,u3,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a2X,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,Q4,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,Q6,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,Q5,b0,c0,c6],0x10000001b0000000000000000000000),
([c7,c8,c5,a0,Q7,b0,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,i7,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,e3,a0,i7,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,Q4,i7,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,Q5,i7,b0,c0,c6],0x10000000070180000004a0000000000000),
([c7,c8,c5,a0,B5,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a45,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a4N,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a3j,b0,c0,c6],0x10000000004e000000000004e00002e0000),
([c7,c8,c5,a0,G3,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,B9,b0,c0,c6],0x10000000000000000000000000000),
([c7,s4,c5,a0,f3,b0,c0,c6],0x100000040003800001db0000000000000001db),
([c7,d1,c5,a0,f3,b0,c0,c6],0x100010000003800001db000000000000000),
([c7,c8,e3,a0,f3,b0,c0,c6],0x10000000001800001000000000000000),
([c7,s4,d8,a0,f3,b0,c0,c6],0x100010000003800001000000000000000),
([c7,c8,c5,g7,k1,b0,c0,c6],0x100000000000001dd000000000000000),
([c7,c8,c5,a0,k1,b0,c0,c6],0x100000000028b00001dd000000000000000),
([c7,c8,c5,a0,a4a,b0,c0,c6],0x10000000006e0000000000000000000),
([c7,c8,c5,d8,q7,b0,c0,c6],0x100000010000000000000000000000),
([c7,c8,c5,d8,q9,b0,c0,c6],0x100040000000000000000000000000),
([c7,c8,c5,a0,C0,b0,c0,c6],0x10000000002ea00002ea000000000000000),
([c7,c8,c5,g7,e4,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a3x,b0,c0,c6],0x1000000000000000000007e00000000),
([c7,c8,c5,A0,e4,b0,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,q9,b0,c0,c6],0x1000000000000000000004900000000),
([c7,c8,c5,a0,a3B,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,e4,i3,c0,c6],0x10000000007800000000003b90700000000),
([c7,c8,c5,a0,a4b,b0,c0,c6],0x10000002c001002c018a0103d1018a02ae0202c0002c000000020),
([c7,c8,c5,a0,a57,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a4c,b0,c0,c6],0x100000000039000000000003900000000),
([c7,c8,c5,j7,S5,b0,c0,c6],0x100000000040000000000000000000),
([c7,c8,c5,a0,S5,b0,c0,c6],0x10000000001be0000000000000000000),
([c7,c8,c5,j7,e4,b0,c0,c6],0x100000000040000000000000000000),
([e8,c8,c5,a0,e4,b0,c0,c6],0x10000202e0188018800188007d02e04000202e00188000000000),
([k7,c8,c5,a0,e4,b0,c0,c6],0x10000000001d900000000001d9000000000),
([c7,c8,e3,d8,e4,b0,c0,c6],0x1000400000030000000000000000000),
([c7,c8,k0,a0,e4,b0,c0,c6],0x10000000003b00000000003c000000000),
([c7,c8,e3,a0,q7,b0,c0,c6],0x100000019c00001b00000000004900001f000058),
([c7,c8,e3,a0,q9,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,B1,a0,e4,b0,c0,c6],0x1000000000790000000000000000000),
([i8,c8,e3,a0,e4,b0,c0,c6],0x100001f003b03b003b0019902e0400019902e003b00020000001c),
([c7,c8,p3,a0,e4,b0,c0,c6],0x100000000019b0002e04000000018b00001990001b0),
([c7,c8,w8,a0,e4,b0,c0,c6],0x100000000019b0000000000000000000),
([h8,c8,e3,a0,e4,b0,c0,c6],0x10000000007900000000000000000001c),
([c7,c5,a0,F4,q9,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,L3,f3,b0,c0,c6],0x102b0000001010000010038102b01001000000000),
([c7,c8,a0,p4,f3,b0,c0,c6],0x10001000000100003800000003800000000),
([c7,c8,a0,G3,f3,b0,c0,c6],0x1000000002e0100001eb00380000289000000000),
([c7,c8,d8,f3,e4,b0,c0,c6],0x1000100000000001000000000000000),
([c7,c8,c5,a0,a41,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,O0,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,i7,O0,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,k0,a0,a2S,b0,c0,c6],0x10000000003b00000000003c000000000),
([c7,c8,c5,a0,a43,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,O1,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a47,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,a2H,b0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,f3,O1,b0,c0,c6],0x100000380100000004b00000038000000000),
([c7,c5,a0,q7,a48,b0,c0,c6],0x10000000002a000002fe000002fe000000000),
([c7,d1,c5,a0,d7,b0,e5,c6],0x1000000000000000001ad00000000000),
([c7,c8,c5,a0,d7,b0,x6,c6],0x100002b0000029029000002901a000000000000),
([c7,d1,c5,a0,d7,d3,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,v1,b0,c0,c6],0x1000000000000000000028000000000),
([c7,h9,c5,a0,d7,b0,c0,c6],0x100002b00002902902905e00404003a05e005e000000198000),
([c7,a4U,c5,a0,d7,b0,c0,c6],0x10000000029000000000000000001ab000),
([c7,i5,c5,a0,d7,b0,c0,c6],0x10000000029000000000000000001ab000),
([c7,c8,c5,g7,d3,b0,c0,c6],0x10000000000000000000000000000),
([c7,h9,c5,a0,d3,b0,c0,c6],0x10000000007f00000000003e000000000),
([c7,i5,c5,a0,d3,b0,c0,c6],0x100000000000000000001b8000001ab0000),
([c7,w6,c5,a0,d3,b0,c0,c6],0x100000000000000000006000000000),
([c7,x2,c5,a0,d3,b0,c0,c6],0x100000000000000000006000000000),
([c7,u2,c5,a0,d3,b0,c0,c6],0x100000000000000000006000000000),
([t8,c8,c5,a0,d3,b0,c0,c6],0x100000000000000000002e9000000000),
([c7,s6,c5,a0,d3,b0,c0,c6],0x100000000000000000006000000000),
([c7,p6,c5,a0,d3,b0,c0,c6],0x100000000000000000006000000000),
([c7,c8,c5,j7,d3,b0,c0,c6],0x10000000000000000000000000000),
([x5,c8,c5,a0,d3,b0,c0,c6],0x100000000000000000006000000000),
([c7,x7,c5,a0,d3,b0,c0,c6],0x100000000000000000006000000000),
([e8,c8,c5,a0,d3,b0,c0,c6],0x1000000000401880000000001f9000000000),
([k7,c8,c5,a0,d3,b0,c0,c6],0x100000000000000000006000000000),
([l6,c8,c5,a0,i9,b0,c0,c6],0x100200000002b800000001f0000000000040),
([c7,d1,c5,a0,i9,b0,c0,c6],0x1002bf00000001bd00000000006000000003a03a),
([j9,c8,c5,a0,i9,b0,c0,c6],0x10020000000400000001f0000000000040),
([c7,d1,c5,a0,F7,b0,c0,c6],0x10000000000000000000603e00000000),
([c7,d1,c5,a0,B2,b0,c0,c6],0x100000000000003d000000000000000),
([c7,c8,k4,a0,d3,b0,c0,c6],0x1000000000058000000000000000000),
([c8,c5,e3,a0,i9,b0,c0,c6],0x100200000002b8003aa00004018c00004003a03a001c000),
([c7,c8,a0,f3,d7,b0,c0,c6],0x102e0002b00001001002d010381001a02e2ce000100000000),
([c7,c8,a0,f3,d3,b0,c0,c6],0x1000002e00000000103800000000000000),
([c7,c8,c5,a0,b0,a2u,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2w,c0,c6],0x10000000000000000000000000000189),
([c7,c8,c5,a0,b0,a2K,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2M,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a36,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,R8,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a4S,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,v3,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a3d,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a3h,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,n0,c0,c6],0x100000000000000000060000000000),
([i8,c8,c5,a0,b0,n0,c0,c6],0x10000000000400040001f0000001f000000),
([h8,c8,c5,a0,b0,n0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,n0,c0,c6],0x10000000000000000000000000000),
([o5,c8,c5,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([l6,c8,c5,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([h8,c8,c5,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([j9,c8,c5,a0,b0,d6,c0,c6],0x10000000000000000000000000000189),
([c7,c8,c5,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([k2,c8,c5,a0,b0,d6,c0,c6],0x100000000001ba000003ad01890000002a000000),
([a4Y,c8,c5,a0,b0,d6,c0,c6],0x10000000000000000001890000000000),
([d1,c8,c5,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([j2,c8,c5,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2Y,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a4t,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a34,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a4P,c0,c6],0x10000000000000000000000000000),
([c7,h9,c5,a0,b0,e0,c0,c6],0x100000000005a0000000000000004000),
([c7,i5,c5,a0,b0,e0,c0,c6],0x100400000000000005a0300000001d001ab000),
([c7,a30,c5,a0,b0,e0,c0,c6],0x10000000000000000000000000000),
([c8,C8,c5,a0,b0,e0,c0,c6],0x10000000000000000000000000000),
([c8,u8,c5,a0,b0,e0,c0,c6],0x10000000000000000000000000000),
([c8,c5,e3,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([c8,c5,a4Z,a0,b0,d6,c0,c6],0x10000000000000000000000000000),
([c8,c5,d8,a0,b0,d6,c0,c6],0x10000048000001000000000000000000),
([c8,c5,i6,a0,b0,d6,c0,c6],0x100000000000000100000000000001890),
([c8,c5,a0,l4,b0,d6,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,u3,b0,e0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,i7,b0,e0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,B5,b0,e0,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,e4,b0,d6,c0,c6],0x1000000000000001ba00000000000003ad0),
([c7,c8,a0,f3,b0,e0,c0,c6],0x1000000000000001a00000000000000),
([d1,c5,a0,d3,b0,d6,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,R8,d6,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,n0,d6,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,e0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a3H,c0,c6],0x1000000002d000000000000000700000),
([c7,c8,c5,a0,b0,a3L,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a3I,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a3M,c0,c6],0x1000100002001cd07f000003e01cd03e01cd01ab01cd03e00000001cd),
([c7,c8,c5,a0,d3,t9,c0,c6],0x100000700000000000000000000000),
([c7,c8,c5,a0,e0,t9,c0,c6],0x100004000000000005a03d9000000000000),
([c7,c8,c5,a0,b0,a3V,c0,c6],0x1000000002900000000000000000000),
([c7,c5,a0,d3,b0,C2,c0,c6],0x1000000006060000000000000000000),
([c7,c8,c5,a0,b0,a3W,c0,c6],0x1000000002900000000000000000000),
([c7,d1,c5,a0,b0,P8,c0,c6],0x100000000000000000060000000000),
([c7,c8,c5,a0,b0,P8,c0,c6],0x10000000000000000000000000000),
([c7,c5,a0,d3,b0,x8,c0,c6],0x100000000600000000000000000000),
([c7,c5,a0,b0,d6,r5,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2V,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2W,c0,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,n0,P0,c0,c6],0x100000600000000000000000000000),
([c7,c8,p8,e3,a0,d5,c0,c6],0x1000000000000000000003c00000000),
([c7,c8,c5,a0,b0,a4g,c0,c6],0x10000001b0000000000000000000000),
([c7,c8,c5,a0,b0,R9,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,u9,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a3k,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a4T,c0,c6],0x10000001b0000000000000000000000),
([c7,c8,c5,a0,b0,s5,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,r0,c0,c6],0x10000000000000000000000000000),
([c7,c8,e3,a0,b0,r0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,e4,b0,r0,c0,c6],0x1000000000000006c0000005e05e0000000),
([c7,c8,c5,a0,b0,a3o,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,d7,l0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,d7,d2,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,d7,d5,c0,c6],0x1000000000000003d00000000000000),
([c7,c8,e3,a0,d7,d5,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,F0,d5,c0,c6],0x10000000000000000000000000000),
([o5,c7,c8,a0,b0,d2,c0,c6],0x10000000000000000000001ac0000000),
([l6,c7,c8,a0,b0,d2,c0,c6],0x10000000000000000000000000000),
([a52,c7,c8,a0,b0,d2,c0,c6],0x10000000000000000000000000000),
([h8,c7,c8,a0,b0,d2,c0,c6],0x10000000000000000000000000000),
([j9,c7,c8,a0,b0,d2,c0,c6],0x10000000000000000000000000001ac0),
([c7,k2,c8,a0,b0,d2,c0,c6],0x1000004002a0018f018f01ac03e03e01ab01ac02a03e003e000000001ac0),
([c7,a53,c8,a0,b0,d2,c0,c6],0x10000000000000003e0000000000000),
([c7,d1,c8,a0,b0,d2,c0,c6],0x10000000000000003e000003e00000000),
([c7,j2,c8,a0,b0,d2,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,l0,c0,c6],0x1000000500000000000060000000000),
([c7,c8,c5,a0,b0,P6,c0,c6],0x1000000000000003d00000002a80000000),
([c7,c8,e3,a0,b0,l0,c0,c6],0x10000001b000580000018c0000000000018c000),
([c7,d1,c5,a0,b0,d2,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,v2,c0,c6],0x10000000000000000000002a80000000),
([c7,c8,c5,g7,b0,d5,c0,c6],0x1000000000000003d00000001dd00006a000),
([c7,c8,c5,a0,b0,a4j,c0,c6],0x1000000000000003d00000000000000),
([c7,c8,c5,a0,i3,S7,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,S7,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,i3,d5,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,j7,b0,d5,c0,c6],0x1000000000000003d00000000000000),
([e8,c8,c5,a0,b0,d5,c0,c6],0x100000000018802c900007d040000000006a06a006a0),
([B8,c8,c5,a0,b0,d5,c0,c6],0x1000000000000003d00000000000000),
([k7,c8,c5,a0,b0,d5,c0,c6],0x1000000000000003d00000000000000),
([c7,c8,e3,a0,b0,d2,c0,c6],0x10000000000000000000000000000),
([c7,c8,k4,a0,b0,d5,c0,c6],0x100000000000000000000000006a000),
([c7,c8,k0,a0,b0,d5,c0,c6],0x10000000000000000003c0000000000),
([c7,c8,u5,a0,b0,d5,c0,c6],0x10000000000000000000000000000),
([c7,c8,B1,a0,b0,d5,c0,c6],0x10000000000000000000000000000),
([c7,d1,e3,a0,b0,d5,c0,c6],0x100000000000000000000000006a0005),
([i8,c8,e3,a0,b0,d5,c0,c6],0x10018c003000003b03b000000306a000002fc0000001c),
([F1,c8,e3,a0,b0,d5,c0,c6],0x10000000000000000000000000000),
([c7,c8,w8,a0,b0,d5,c0,c6],0x100000000000000000000000006a000),
([h8,c8,e3,a0,b0,d5,c0,c6],0x10000000000000000000000000000),
([c7,c8,a54,a0,b0,d2,c0,c6],0x10000000000000000000000000000),
([c7,c8,d8,a0,b0,d2,c0,c6],0x10000048000001000000000003e0000000),
([c7,c8,i6,a0,b0,d2,c0,c6],0x10000000000000010000002a01ac0000000),
([c7,c8,a0,l4,b0,d2,c0,c6],0x1000000000000000000003e00000000),
([c7,c8,a0,e4,d7,d5,c0,c6],0x1000000000000006c0000005e05e0000000),
([c7,c8,a0,i7,b0,d5,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,e4,b0,l0,c0,c6],0x10002e0001b0000000028d0000003e03e0000000),
([c7,c8,a0,e4,b0,d2,c0,c6],0x10000000000000018f0000003e03e0000000),
([c7,c8,a0,p4,b0,d5,c0,c6],0x10000040000000004a000000500000000),
([c7,c8,a0,f3,b0,d5,c0,c6],0x10000000000000018000000500000000),
([c7,c8,d8,e4,b0,d5,c0,c6],0x1000004000000000000000050000000),
([c7,c8,a0,q9,b0,d5,c0,c6],0x1000000000000000000000490000000),
([c7,d1,a0,d3,b0,d2,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,u7,d5,c0,c6],0x1000000000000003d00000002d900006a000),
([c7,c8,a0,b0,d6,d2,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,e0,d2,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,d2,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,d5,c0,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,r5,d2,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,R9,d2,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,l0,d2,c0,c6],0x100000000007c000000000000000000),
([c7,c8,a0,b0,d2,d5,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2x,c0,c6],0x100002070000000000007000004000000),
([c7,c8,c5,a0,b0,O4,c0,c6],0x100000000000000000000028e00006a000),
([c7,c8,k4,a0,b0,O4,c0,c6],0x10000000000000000000003ce00006a000),
([c7,c8,c5,a0,b0,a2z,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a4f,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a35,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2I,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2B,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a3a,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,N8,c0,c6],0x100003cd001d00000000002ef0000002d80003a9000),
([c7,c8,c5,a0,b0,n6,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a38,c0,c6],0x100000000000000000000000004000),
([c7,c8,c5,a0,b0,F6,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2F,c0,c6],0x1000000000028a0002d90040301d00000401d01d01d000),
([c7,c8,c5,a0,b0,a3t,c0,c6],0x100000000000000000000000006a000),
([c7,d1,c5,a0,b0,o0,c0,c6],0x100000000000000000000000006a000),
([i8,c8,c5,a0,b0,o0,c0,c6],0x1003a90000000029e0000040306a0000069000000),
([F1,c8,c5,a0,b0,o0,c0,c6],0x10000000000000000000000000000),
([h8,c8,c5,a0,b0,o0,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,e4,b0,o0,c0,c6],0x10000000000000028e000000000004000),
([c8,c5,a0,b0,d6,F6,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,l0,n6,c0,c6],0x100000000001fa000000000000000000),
([c8,c5,a0,b0,d5,n6,c0,c6],0x1000000000000000000003d00000000),
([c7,c8,a0,b0,d2,F6,c0,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,l0,B7,c0,c6],0x1000006000001c000000000000000000),
([c7,c8,c5,a0,b0,g0,e5,c6],0x1000000000000000001fc000000300000),
([c7,c8,c5,a0,b0,R0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,R3,c0,c6],0x1000000002d00000000000000000000),
([c7,c8,c5,a0,b0,a3m,c0,c6],0x101e004e00004e01e01e0000004e01a01e04e004e004b01e01e01e000),
([c7,c8,c5,a0,b0,R4,c0,c6],0x1000000007000000001a070007000019c0000),
([h8,c7,c8,c5,b0,g4,c0,c6],0x10000000000000000000000000000),
([j9,c7,c8,c5,b0,g4,c0,c6],0x10000000000000000000000000001cd0),
([c7,k2,c8,c5,b0,k8,c0,c6],0x1000010700002ab02ab002c02c02c02c0000000000000),
([c7,c8,c5,a0,d7,j0,c0,c6],0x1000000002d00000000000000000000),
([c7,c8,c5,a0,b0,a4H,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,E5,c0,c6],0x10000048000001000000000000000000),
([c7,c8,c5,a0,b0,y3,c0,c6],0x10000000000000000000000000000),
([c7,a4G,c5,a0,b0,j0,c0,c6],0x10000000000000000000000004d04d000),
([c7,d1,c5,a0,b0,j0,c0,c6],0x1000000000000000000000001cb001cb000),
([c7,c8,c5,a0,b0,j0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,g7,b0,n4,c0,c6],0x101e01d01a01a01e000000001dd00001e01a0000000000),
([c7,c8,c5,a0,b0,n4,c0,c6],0x101e001a01a01e0000000000001e01a0000000000),
([c7,c8,c5,a0,b0,a4l,c0,c6],0x10000000000000002ae0000000000000),
([c7,c8,c5,d8,b0,v0,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a3z,c0,c6],0x1000000000000000000007e00000000),
([c7,c8,c5,d8,b0,k8,c0,c6],0x107001001000000000000700000000000),
([c7,c8,c5,g7,b0,f5,c0,c6],0x101e04e01e4e000040000001dd0028b001e04e00004b000000),
([c7,c8,c5,a0,d3,k8,c0,c6],0x10000070000000000000001000010000),
([c7,d1,c5,a0,b0,k8,c0,c6],0x10001000007000000002a0002c02ab000010000),
([L5,c8,c5,a0,b0,k8,c0,c6],0x1002a010103ee00000000401002a0101883ed0000000000),
([c7,c8,c5,a0,b0,k8,c0,c6],0x1000000000000000002c00000000000),
([c7,c8,c5,a0,b0,a3C,c0,c6],0x100000000000000000700000000000),
([c7,c8,c5,a0,b0,a4q,c0,c6],0x100000000000000000700000000000),
([c7,c8,c5,a0,i9,f5,c0,c6],0x1001bd04b00001bd04b000002a8001bd01f01bd01bd001bd00404b01bd001bd02b80),
([c7,c8,c5,A0,b0,f5,c0,c6],0x101e006e00004000000002ea001e06e0000000000),
([c7,c8,c5,a0,b0,G2,c0,c6],0x100039001e01e0390701e0001e0003901a01e03900390001e01e001e00),
([c7,c8,c5,a0,i3,S8,c0,c6],0x1000780000780700000007801a01e078007800001e0000),
([c7,c8,c5,j7,b0,S6,c0,c6],0x10002a00002a000000004001e02a0000000000),
([c7,c8,c5,a0,b0,S6,c0,c6],0x1000400004000000004001e040000000000),
([c7,c8,c5,a0,i3,f5,c0,c6],0x1000780000780700000007801a01e078007800001e0000),
([c7,c8,c5,j7,b0,f5,c0,c6],0x100039000039000000001be001e0390000000000),
([e8,c8,c5,a0,b0,f5,c0,c6],0x100201880401e0018800000018802c9018802a01e01880000000000),
([k7,c8,c5,a0,b0,f5,c0,c6],0x10001d900001d9000000001d901a01e01d90000000000),
([c7,c8,k0,a0,b0,f5,c0,c6],0x1003b01e3b00003b00000059003b02a01e03c3b0000000000),
([c7,c8,c5,e4,b0,j0,c0,c6],0x10000000006e000000000006e000000030),
([c7,c8,a0,f3,b0,j0,c0,c6],0x107010381010700001800003810101007038100100000000),
([c7,c8,c5,B3,b0,f5,c0,c6],0x101e004e00000000000001a01e04e0000000000),
([c7,c5,a0,F4,b0,k8,c0,c6],0x100000000700000000000000000000),
([c7,c8,d8,f3,b0,f5,c0,c6],0x10700380010000001ae000100038038003800000000),
([c7,d1,c5,d3,b0,g4,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,e0,k8,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,u7,f5,c0,c6],0x100028a000028a0000000028a01a01e028a00004000000),
([i8,c8,c5,a0,e0,f5,c0,c6],0x100029e0401e0029e000000029e029e01a01e029e00001f000000),
([c7,c8,c5,b0,d6,g4,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,b0,e0,g4,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,g4,c0,c6],0x10000000000000000000000000001ba0),
([c8,c5,a0,b0,d6,f5,c0,c6],0x10001ba0001ba0100001ba010000000001ba02a01ba01ba001ba01ba0),
([c7,c5,a0,b0,r5,g4,c0,c6],0x10000001cd000000001cd00000000000000),
([c7,c8,c5,a0,d5,k8,c0,c6],0x1000000000000018a00000002ab018a00010000),
([c7,c8,c5,b0,d2,g4,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,d2,g4,c0,c6],0x10000000000000000003e00018f0000000),
([c7,c8,a0,b0,d2,f5,c0,c6],0x100018f00001000018f010018f002a018f018f0018f018f00018f0000),
([c7,c8,c5,a0,b0,Q9,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2O,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a32,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a4E,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a2Q,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a33,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,a50,c0,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,v0,a4F,c0,c6],0x100000000000003b8000000000000000),
([c7,c8,c5,a0,b0,a44,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,G1,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a49,c0,c6],0x1002c00000010000018a0002a02c0002ab0000100019c0),
([c7,c8,c5,a0,b0,a4e,c0,c6],0x1000000000000000000002ab00000000),
([c7,c8,a0,f3,b0,G1,c0,c6],0x100038000000000001000038002fb00000000),
([c7,c8,c5,b0,l0,y1,c0,c6],0x1000000000018000000000000000000),
([c7,c8,a0,b0,d2,a55,c0,c6],0x100000000000000018f0003e00018f0000000),
([c7,h9,c5,a0,b0,e5,c0,c6],0x1000000100003f000000004c0000000000),
([c7,i5,c5,a0,b0,e5,c0,c6],0x10000000000000000000000000000),
([c8,a5g,c5,a0,b0,e5,c0,c6],0x10000000000000000000000007b0000),
([c7,c8,c5,a0,b0,a3K,c0,c6],0x10704c0001000003f000004c029804c029804c029804c00010000298),
([c7,c8,c5,a0,b0,a3Q,c0,c6],0x1000000000000000000004c00000000),
([c7,d1,c5,a0,b0,x4,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,N9,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,a4B,c0,c6],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,f9,c0,c6],0x10000000010000000000000001900000),
([c7,c8,l5,a0,b0,f9,c0,c6],0x100000000100000000000000001d0000),
([e8,c8,c5,a0,b0,f9,c0,c6],0x10000000010000000000000000190000),
([c7,c8,c5,a0,b0,f9,c0,c6],0x100000000100000000000000000000),
([c7,c8,c5,a0,b0,P2,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,Q0,c0,c6],0x10000000000000000000000000000),
([c8,c5,e3,a0,b0,m7,c0,c6],0x10000000000000000000000000000),
([c7,c5,e3,a0,b0,e9,c0,c6],0x10000030000000003000000000038b0000),
([c7,c5,j8,a0,b0,e9,c0,c6],0x10000000000000000000000000000),
([c7,c5,a3Z,a0,b0,e9,c0,c6],0x106060001010000102b00000002bb00100029a00000),
([c7,c5,d8,a0,b0,e9,c0,c6],0x1000001000001000000000000000000),
([c7,c5,i6,a0,b0,e9,c0,c6],0x1000001a000000000100000000000000),
([c8,c5,a0,R2,b0,e5,c0,c6],0x10000000000000000000000000000),
([c7,c5,a0,l4,b0,e9,c0,c6],0x1000001000010300003f000000000038d0000),
([c7,c8,a0,i7,b0,e5,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,B9,b0,e5,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,f3,b0,e5,c0,c6],0x1000000100000000100000000000000),
([c7,c5,a0,e4,b0,e9,c0,c6],0x1000001000010000103f00000000000000),
([c7,c5,a0,a40,b0,e9,c0,c6],0x100000000000001003f000000003000300),
([c7,c5,a0,d7,b0,e9,c0,c6],0x100000000000010003f0000000000000),
([c7,c5,a0,d3,b0,e9,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,v3,e5,c0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,e5,c0,c6],0x10000000000000000000000001890000),
([c8,c5,a0,b0,e0,m7,c0,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,e0,e9,c0,c6],0x100000000300000000000000000000),
([c7,c8,c5,a0,d5,f9,c0,c6],0x100000000000003d000000000000000),
([c7,c8,a0,b0,s5,e5,c0,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,d2,e5,c0,c6],0x10000000000000000001ac0000000000),
([c7,c5,a0,b0,d5,e9,c0,c6],0x1000000000000000000003d00000000),
([c7,c8,a0,b0,d5,x4,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,y3,e5,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,b0,G5,e5,c0,c6],0x10000000000000000000000000000),
([c7,c8,c5,b0,g4,e5,c0,c6],0x10000000000000000001cd0000000000),
([c7,c5,a0,b0,f5,e9,c0,c6],0x101ae00003f03f00103e9003f0101000000003f001a003f003f0),
([c7,c5,a0,b0,e5,e9,c0,c6],0x10000000000000000000000000000),
([c7,j5,c8,c5,a0,b0,k3,c6],0x10000000000060006f0020006f0002000000),
([c7,j2,c8,c5,a0,b0,k3,c6],0x10000000000000000001d0000007a0000),
([c7,c8,c5,a0,e4,b0,k3,c6],0x10000000006f00000000006f000000000),
([c7,c8,c5,a0,d3,b0,k3,c6],0x100000000000000000006000000000),
([c7,c8,c5,a0,b0,d5,k3,c6],0x1000000000000003d00006f00028f00006a000),
([c7,c8,c5,a0,b0,g0,j4,c6],0x101a01d0001e000700001e0004e0301e04e00004b001e01e000),
([c7,c8,c5,a0,b0,f5,k3,c6],0x1006f01e6f00006f00000028f006f01a01e06f00004000000),
([k2,c8,c5,a0,b0,c0,d9,c6],0x100000000001bb000003ae07b0000002000000),
([j5,c8,c5,a0,b0,c0,d9,c6],0x10000000000000000000000000000),
([N6,c8,c5,a0,b0,c0,d9,c6],0x10000000000000000000000000000),
([d1,c8,c5,a0,b0,c0,d9,c6],0x10000000000000000000000000000),
([a5c,c8,c5,a0,b0,c0,d9,c6],0x1000000000000000007b00000000000),
([j2,c8,c5,a0,b0,c0,d9,c6],0x10000000000000000000000000000),
([c8,c5,e3,a0,b0,c0,d9,c6],0x10000000000001b0000000000000000),
([c8,c5,j8,a0,b0,c0,d9,c6],0x10000000000000000000000000000),
([c8,c5,F2,a0,b0,c0,d9,c6],0x10000000000000000000000000007b0),
([c8,c5,d8,a0,b0,c0,d9,c6],0x1000000100001000000000000000000),
([c8,c5,a5d,a0,b0,c0,d9,c6],0x1000001a0000000001a00000000000000),
([c8,c5,i6,a0,b0,c0,d9,c6],0x100000000000000100000000000007b0),
([c8,c5,a0,l4,b0,c0,d9,c6],0x10000000000000000000000000000),
([c8,c5,a0,e4,b0,c0,d9,c6],0x1000000000000001bb00000000000003ae0),
([c8,c5,a0,v1,b0,c0,d9,c6],0x1000000000000000000000000007b00),
([c8,c5,a0,d7,b0,c0,d9,c6],0x100000000000001001bb0000000000000),
([c8,c5,a0,a5f,b0,c0,d9,c6],0x101a000000000001a00000000003001d007b00),
([c8,c5,a0,d3,b0,c0,d9,c6],0x1000000000000000000000000007b00),
([c7,c8,c5,a0,b0,c0,a3l,c6],0x100000000000000000000000005d000),
([c7,c8,c5,a0,b0,c0,a4u,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a3n,c6],0x1000001d000004e0000000000000001fd000),
([c7,c8,c5,a0,b0,c0,a4Q,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a3q,c6],0x10000019000000000003001900002019019019000),
([c7,c8,c5,a0,b0,c0,a59,c6],0x10000000000000000000000000000),
([c7,h9,c5,a0,b0,c0,j4,c6],0x1000004000004e00000000000000029b000),
([c7,i5,c5,a0,b0,c0,j4,c6],0x10204d00000000000004e03000000004d04d000),
([c8,u8,c5,a0,b0,c0,j4,c6],0x10000000000000000000000000000),
([c8,c5,a0,i9,b0,c0,j4,c6],0x101f0002b900000000004b000000003a000000),
([c8,c5,a0,b0,e0,c0,d9,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,c0,j4,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d5,c0,d9,c6],0x1000000000000000000003d00000000),
([c7,c8,a0,b0,d2,c0,j4,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,f5,c0,d9,c6],0x1000001bb01bb000001bb001000000001bb02a001bb01bb001bb0),
([c7,c8,c5,b0,g4,c0,j4,c6],0x10000000000000000000000000000),
([d1,c5,a0,b0,e5,c0,d9,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,e5,c0,d9,c6],0x100000000000000000000000007b000),
([c8,c5,a0,b0,m7,c0,d9,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,c0,w7,d9,c6],0x1000000001a030000000000000000000),
([c7,c8,c5,a0,b0,c0,a3N,c6],0x10004c00000003f000004c02c802c804c04c02c804c00000002c8),
([c7,c8,c5,a0,b0,c0,a3R,c6],0x1000000000000000000004c00000000),
([c7,c5,a0,v1,b0,c0,m6,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,d9,m6,c6],0x10000000002f0000000000000000000),
([c5,a0,b0,e5,c0,d9,m6,c6],0x10000000000000000000000000000),
([c7,c8,c5,p3,a0,b0,a2G,c6],0x10000000001d00000000000600001da0028f00),
([c7,c5,a0,b0,c0,w7,P5,c6],0x1000000000300060000000000000000),
([c7,j2,c8,c5,a0,b0,g8,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,e4,b0,g8,c6],0x10000000001de00000000002ff0700000000),
([c7,d1,c5,a0,d3,b0,g8,c6],0x100000000000000000006000000000),
([c7,s6,c5,a0,d3,b0,g8,c6],0x100000000000000000006000000000),
([c7,c5,d8,a0,d7,b0,c6,c9],0x10018d0002b0018d018d01a01a018d018d018d00018d00001eb018d0000000),
([c7,c8,c5,d8,a0,b0,c6,j6],0x1002b002b02b01df02b002b002b0002b02b002b000002b040019000),
([c7,c8,c5,a0,p4,b0,c6,g9],0x1004000000039000002e00000000000000),
([c7,c8,c5,a0,f3,b0,c6,g9],0x10000000001be00001be000000001be0000000),
([c7,c8,c5,d8,e4,b0,c6,g9],0x100400000000000000000000000000),
([c7,c8,a0,e4,b0,c0,x3,c6],0x10001b0010000000002ad00000004c0000000),
([c7,d1,c5,a0,b0,c0,r6,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a3F,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a4o,c6],0x10000000000001b00020000000000000),
([c7,c8,c5,a0,b0,c0,a5a,c6],0x10000000000000000000000000000),
([c7,c8,a0,e4,b0,c0,r6,c6],0x1000000000000002ad00000004c0000000),
([c8,c5,a0,b0,d6,c0,p0,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,d5,c0,r6,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,d2,c0,p0,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,c0,d9,r6,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,m6,r6,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,d6,g8,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,n0,P1,c6],0x100000000000000000060000000000),
([c7,c8,c5,a0,b0,c0,a3r,c6],0x100000000000000000000000005d000),
([c7,c8,c5,a0,b0,c0,O3,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,c0,d9,O3,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,c0,x3,y2,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,x3,Q1,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a4C,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a4K,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,c0,n5,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,d2,c0,n5,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,c0,d9,F5,c6],0x10000000000000001bb0000000000000),
([c7,c5,a0,b0,c0,m6,F5,c6],0x10002c80000000000003f0000000000000),
([c7,c8,c5,a0,b0,d2,g8,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,d5,g8,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,l0,y0,c6],0x10000002ca00000000000060000000000),
([c7,c8,c5,a0,b0,d5,y0,c6],0x1000000000000003d00000000000000),
([c8,c5,a0,b0,c0,d9,a5e,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,F3,a4L,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,g0,j3,c6],0x1000000002d0000000000000001e00000),
([c7,c8,c5,a0,b0,g4,g8,c6],0x10000000000000000002ff001de00000000),
([c7,c8,c5,a0,b0,f5,g8,c6],0x10001de010001de01e00000001de02a01e01de01de01de00001e0000),
([c7,c8,c5,a0,b0,g0,c6,d4],0x10030040002d00001cc00007e001f07e00000404b0407e01cc0),
([c7,c8,c5,a0,b0,g0,c6,d0],0x100000002d000018000000000002d000000),
([c7,c8,c5,a0,b0,g0,c6,R1],0x100000002d00390018000000000002d001d0000),
([c7,c8,c5,a0,b0,g0,c6,g9],0x100000002d000018000000000002d000000),
([c7,c8,c5,a0,b0,j0,c6,g9],0x100000000000000000000000001e000),
([c7,c8,c5,d8,b0,f5,c6,g9],0x1001e3900481e00000001e00001be701e01ae03900001e001e001e00),
([c7,c8,c5,a0,b0,c0,a4s,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a4O,c6],0x100000000006e000000000000000000),
([c7,d1,c5,a0,b0,c0,k5,c6],0x100000000001f800000000000000190000),
([c7,c8,c5,a0,b0,c0,k5,c6],0x100000000001000000000000000000),
([c7,c8,c5,a0,b0,c0,a3G,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a4v,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a4R,c6],0x10000000000000000000000000000),
([c7,h9,c5,a0,b0,c0,j3,c6],0x100000000006e000000000000000000),
([c7,i5,c5,a0,b0,c0,j3,c6],0x1000000000000000000000004d00000),
([c8,c5,a0,b0,d6,c0,g8,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,c0,j3,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,d5,c0,k5,c6],0x1000001b00000003d0000000000000000),
([c7,c8,a0,b0,d2,c0,g8,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,d2,c0,j3,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,f5,c0,k5,c6],0x10000001f801f80010000001f802a001f801f801f8000001f801f800),
([c7,c8,c5,b0,g4,c0,g8,c6],0x10000000000000000000000000000),
([c7,c8,c5,b0,g4,c0,j3,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,c0,d9,k5,c6],0x100000000000000010000000000000),
([c7,c5,a0,b0,c0,m6,k5,c6],0x100000000000000010000000000000),
([c7,c8,c5,a0,b0,c0,a3s,c6],0x100000000001a0000003001900001f019019019000),
([c7,c8,c5,a0,b0,c0,P3,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,c0,a51,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,c0,d9,P3,c6],0x10000000000000000000000000000),
([c8,c5,a0,b0,c0,B4,C1,c6],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,B4,R7,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a4X,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a4p,c6],0x100000000003ec001b00010000000000000),
([c7,c8,c5,a0,b0,c0,a4i,c6],0x10000000000000000000000000000),
([c7,c8,a0,b0,d2,c0,a56,c6],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,a4M,c6],0x10000000000000000000000000000),
([c8,c5,e3,a0,b0,c0,c6,s2],0x10000000000020200690029d029d002fc02001c20200000),
([c8,c5,e3,a0,b0,c0,c6,u6],0x100000300000002d80000000000000000),
([c7,d1,c5,a0,b0,m7,c6,d4],0x100001f000000000000000000000000),
([c7,c8,c5,a0,s3,c0,c6,d4],0x1000000000002a800000000000000000),
([c7,h9,c5,a0,b0,c0,c6,d4],0x1000040000007e0500000000000000000),
([c7,i5,c5,a0,b0,c0,c6,d4],0x1001d001ab000000000002dd002000000200000),
([c8,z3,c5,a0,b0,c0,c6,d4],0x1001d0000000000000000000003dd00000),
([d1,w9,c5,a0,b0,c0,c6,d4],0x100003a00000000000000000001af001af000),
([c8,w9,c5,a0,b0,c0,c6,d4],0x1000000000000000000000001af00000),
([c8,c5,s9,a0,b0,c0,c6,d4],0x1000040000000000400000000000000),
([c8,c5,k4,a0,b0,c0,c6,d4],0x1000040000000000000001cc000000000),
([c8,c5,p3,a0,b0,c0,c6,d4],0x100003aa0000000000400000000000000),
([c8,c5,w8,a0,b0,c0,c6,d4],0x100004000000000000000000000000),
([d1,c5,e3,a0,b0,c0,c6,d4],0x100003a0000000500000000000000000),
([c8,c5,E9,a0,b0,c0,c6,d4],0x10000000000000000000000000000),
([c8,c5,g7,a0,b0,c0,c6,d4],0x100000000004b000000000000000000),
([c8,c5,a0,t7,b0,c0,c6,d4],0x10000000000000000000000000000),
([c8,c5,a0,B3,b0,c0,c6,d4],0x10000000000000000000000000000),
([c7,c8,a0,i7,b0,c0,c6,d4],0x10000000000000000000000000000),
([c7,c8,a0,f3,b0,c0,c6,d4],0x100003a00000000004b00000000000000),
([c8,e3,a0,e4,b0,c0,c6,d4],0x10000400000000001cc001b000000000000),
([c8,c5,a0,b0,e0,c0,c6,s2],0x100001f01f00000000001f0000690001f01f00000),
([c8,c5,a0,b0,q0,c0,c6,d4],0x100000004020000000000000001f0001ca00),
([c8,c5,a0,b0,w4,c0,c6,d4],0x10000000000000000000000000000),
([c8,c5,a0,b0,e0,c0,c6,u6],0x100000000300000000000000000000),
([c8,c5,a0,b0,n0,c0,c6,d4],0x10000000000000000000000000000),
([c8,c5,a0,b0,d6,c0,c6,d4],0x10000000000000000000000000000),
([c8,c5,a0,b0,u7,c0,c6,d4],0x1000040004000000004000000001f00000),
([d1,c5,a0,b0,e0,c0,c6,d4],0x10000000000000000000000000000),
([c7,c8,a0,b0,d2,c0,c6,d4],0x10000000000000000000000000000),
([c7,c8,a0,b0,v2,c0,c6,d4],0x10000000000000000000000000000),
([c8,e3,a0,b0,d5,c0,c6,d4],0x10000000000000000000000000000),
([c8,c5,a0,b0,o0,c0,c6,d4],0x1000002d800000000000000000000000),
([c7,c8,c5,b0,g4,c0,c6,d4],0x10000000000000000000000000000),
([c7,c8,c5,b0,a3E,c0,c6,d4],0x10000000000000000000000000000),
([c7,c5,a0,b0,e9,c0,c6,d4],0x100000003a003a00000000000000001af000),
([c8,c5,a0,b0,c0,w7,c6,d4],0x100000001f001f0000000000000000000),
([c8,c5,a0,b0,c0,d9,c6,d4],0x10000000000000000000000000000),
([c7,c5,e3,a0,b0,c0,c6,g6],0x100000002000020002a005000000000000),
([c7,c5,j8,a0,b0,c0,c6,g6],0x10000000000000000000000000000),
([c7,c5,d8,a0,b0,c0,c6,g6],0x10000002ba0600006000006000000000000),
([c7,c5,i6,a0,b0,c0,c6,g6],0x100000002cd00000002a002000000000000),
([c7,c5,r7,a0,b0,c0,c6,g6],0x100002a00002cd060000602a0049600000000002cd00),
([c7,c5,k4,a0,b0,c0,c6,c9],0x100000000000000000004f000000000),
([c7,c5,p8,a0,b0,c0,c6,c9],0x10030018e00018e00000202f002f018e018e002f002f0000000),
([c7,c5,k0,a0,b0,c0,c6,c9],0x100000001bc000000018e001bc00018e000000000),
([c7,c5,u5,a0,b0,c0,c6,c9],0x10019a0000019a00000002f0019a000000000000),
([c7,c5,B1,a0,b0,c0,c6,c9],0x1000000019a00000002f0019a000000000000),
([i8,c5,e3,a0,b0,c0,c6,c9],0x1000018e00018e000018e019900301aa018e018e0030199001c0200000),
([c7,c5,p3,a0,b0,c0,c6,c9],0x100000001bf00000003001bf0000000001990050),
([c7,c5,w8,a0,b0,c0,c6,c9],0x100000001bf00001bf000001bf000000000000),
([h8,c5,e3,a0,b0,c0,c6,c9],0x10019a0000019a000019a0000019a000000000000),
([c7,c5,a0,M4,b0,c0,c6,c9],0x1003002f0000201aa001aa000002f00001aa00000000),
([c7,c5,a0,t7,b0,c0,c6,c9],0x100000000000000000000000001aa000),
([c7,c5,a0,B0,b0,c0,c6,c9],0x1003d800001a01aa0001aa01aa000004f000000000000),
([c7,c5,a0,B3,b0,c0,c6,c9],0x100000000001aa00001a00000000000000),
([c7,c5,a0,M5,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,u3,b0,c0,c6,c9],0x100000000001aa000000000000000000),
([c7,c5,a0,E8,b0,c0,c6,c9],0x100000000000000000003d000000000),
([c7,c5,a0,i7,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,p4,b0,c0,c6,c9],0x10000003a02bb00002bb000004f000000000000),
([c7,c5,a0,f3,b0,c0,c6,c9],0x1000000000000004f000002bb000000000),
([c7,c5,d8,e4,b0,c0,c6,c9],0x10000001eb0000000000000000000000),
([c7,c5,a0,q7,b0,c0,c6,c9],0x100000000002a02fe000004f000000000000),
([c7,c5,a0,q9,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,e3,a0,e4,b0,c0,c6,c9],0x100000001c00001c00058001c0000001c000199000),
([c7,c5,a0,d7,b0,c0,c6,g6],0x1001ad00000000002902ba000000000000000),
([c7,c5,a0,d3,b0,c0,c6,g6],0x10000000000000000000000000000),
([c7,c5,a0,F7,b0,c0,c6,g6],0x1000000000002a07f00000000000003e806900),
([c7,c5,a0,d7,d3,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,v1,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,F0,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,N0,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,D6,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,i9,b0,c0,c6,c9],0x1003a002f0202f02f002f002f0001f02f02f0002f02f002f01f03a02f02f01f03a),
([c7,c5,a0,B2,b0,c0,c6,c9],0x100000000000000000003d0000002f000),
([c7,c5,a0,N2,b0,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,i3,b0,c0,c6,c9],0x100000000000001a01a00000000000000),
([c7,c5,a0,b0,q0,c0,c6,c9],0x10000000020000000000000001f00000),
([c7,c5,a0,b0,w5,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,w4,c0,c6,c9],0x100002ac00000002ac000002ac000000000000),
([c7,c5,a0,b0,e0,c0,c6,g6],0x10000690000000690000069000000000000),
([c7,c5,a0,b0,M6,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,n0,c0,c6,c9],0x1000000000002aa000002aa00000000001f00),
([c7,c5,a0,b0,d6,c0,c6,c9],0x100000000002f01890000018900000000002f00),
([c7,c5,a0,b0,u7,c0,c6,c9],0x100001ef00000001ef00001a01ef00000001f00000),
([i8,c5,a0,b0,e0,c0,c6,c9],0x100002f01f002f00002f0001aa01a02f000300001f00000),
([h8,c5,a0,b0,e0,c0,c6,c9],0x1002a9002a900000002a9000002a9000000000000),
([c5,a0,d3,b0,d6,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,u9,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,r0,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,d5,c0,c6,g6],0x1000000000000000000003d00000000),
([c7,c5,a0,d7,d5,c0,c6,c9],0x1000000000000000000003d00000000),
([c7,c5,a0,b0,l0,c0,c6,c9],0x100000000005000000000000000000),
([c7,c5,a0,b0,d2,c0,c6,c9],0x10000000000000000000000000000),
([c7,e3,a0,b0,d5,c0,c6,c9],0x100001c00000001c000001c00002f000000300),
([c7,a0,e4,b0,d5,c0,c6,c9],0x100001c00000001c00003d01c00004a00000000),
([c7,a0,d3,b0,d2,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,o0,c0,c6,c9],0x1000029f000000029f0000029f0000000000300),
([c7,c5,a0,b0,g0,c0,c6,c9],0x100000000000000000000000030000),
([c7,c5,a0,b0,j0,c0,c6,c9],0x1000000000000000000000000001aa00),
([c7,c5,a0,b0,v0,c0,c6,c9],0x1000000000003b8000004f000000000000),
([c7,c5,d8,b0,f5,c0,c6,c9],0x100101ae0000001a0002a0000000004f0000001a0),
([c7,c5,a0,b0,k8,c0,c6,c9],0x1001000000000000000000000002a000),
([c7,c5,d3,b0,g4,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,e5,c0,c6,g6],0x10000000000000000000000000000),
([c7,c5,a0,b0,m7,c0,c6,c9],0x1001ed000000002f01ed000001ed000000000000),
([c7,c5,a0,b0,x4,c0,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,x6,c0,c6,c9],0x10000298000001a0029800000298000000000000),
([c7,c5,a0,b0,f9,c0,c6,c9],0x100000000000001a000000000000000),
([c7,c5,a0,b0,c0,w7,c6,c9],0x10000000003006000006000000000000),
([c7,c5,a0,b0,c0,d9,c6,c9],0x10000000002f007b000007b000000000000),
([c5,a0,b0,e5,c0,d9,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,d3,b0,g8,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,x3,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,r6,c6,c9],0x10000000000000000000000000000),
([c7,a0,e4,b0,c0,p0,c6,c9],0x1001c0000000001c000001c00003800000000),
([c7,c5,a0,b0,c0,F3,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,B4,c6,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,k5,c6,c9],0x10000000000000002a0000000000000),
([c7,c5,a0,b0,c0,c6,M3,c9],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,c6,d4,g6],0x10000000002002000002000000000000),
([c7,c5,a0,b0,c0,c6,s2,c9],0x1000000002f0001e8000001e800000000001f002),
([c7,c5,a0,b0,c0,c6,u6,c9],0x100002be00002f03002be000002be000000000000),
([l6,c5,a0,b0,c0,c6,d4,c9],0x1000000001f0001ca000001ca00000000001f00),
([j9,c5,a0,b0,c0,c6,d4,c9],0x1000000001f0002dc000002dc00000000001f00),
([c5,e3,a0,b0,c0,c6,d4,c9],0x1000000003a0001ec000001ec05000001ec000000),
([c5,a0,b0,e0,c0,c6,d4,c9],0x100000002bd000002f00002bd0000002bd000000),
([c5,a0,b0,c0,j4,c6,d4,c9],0x100001af000000003a00001af0000001af000000),
([c7,c8,c5,a0,b0,c0,c6,a3v],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a3w],0x1000000000001b00000000000000000),
([c7,c5,a0,b0,c0,c6,s2,a2T],0x100001e80001e802f0001e80200001e8020000000001f002),
([c7,c8,c5,g7,b0,c0,c6,f4],0x100000000000000000000000005d000),
([c7,c8,c5,a0,s3,c0,c6,f4],0x100000000004000000000000000000),
([c7,c8,c5,a0,i3,c0,c6,f4],0x10000000000000000000000000000),
([c7,c8,c5,a0,a4y,c0,c6,f4],0x10000000000000000000000000000),
([c7,c8,c5,j7,b0,c0,c6,f4],0x10000000000000000000000000000),
([c7,c8,c5,a4x,b0,c0,c6,f4],0x10000000000000000000000000000),
([e8,c8,c5,a0,b0,c0,c6,f4],0x100000001880000000000000005d000000),
([B8,c8,c5,a0,b0,c0,c6,f4],0x10000000000000000000000000000),
([k7,c8,c5,a0,b0,c0,c6,f4],0x10000000000000000000000000000),
([a4w,c8,c5,a0,b0,c0,c6,f4],0x10000000000000000000000000000),
([c7,c8,k4,a0,b0,c0,c6,f4],0x100000000000000000000000005d000),
([c7,c8,k0,a0,b0,c0,c6,f4],0x100000000000000003c000000000000),
([c7,c8,a0,i7,b0,c0,c6,f4],0x10000000000000000000000000000),
([c7,c8,a0,f3,b0,c0,c6,f4],0x10000100000000001800000000000000),
([c8,c5,a0,b0,d6,c0,c6,f4],0x10000000000000000000000000000),
([c7,c8,a0,b0,r0,c0,c6,f4],0x10000000000000000000000000000),
([c7,c8,a0,d7,d5,c0,c6,f4],0x10000000000000000000000000000),
([c7,c8,a0,b0,l0,c0,c6,f4],0x100000000001b000000000000000000),
([c7,c8,a0,b0,d2,c0,c6,f4],0x10000000000000000000000000000),
([c7,d1,a0,b0,d5,c0,c6,f4],0x100000003d000000000000000000000),
([c7,c5,a0,b0,e9,c0,c6,f4],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,k3,c6,f4],0x100000000000000006f0000000005d000),
([c8,c5,a0,b0,c0,d9,c6,f4],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,g8,c6,f4],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,c6,g6,f4],0x100000000000000000050000000000),
([c7,a0,b0,d5,c0,c6,c9,f4],0x1000000000003d00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a2y],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,O6],0x10000000000000000000000000000),
([c7,c8,k4,a0,b0,c0,c6,O6],0x100000000000000000000000005d000),
([c7,c8,c5,a0,b0,c0,c6,N7],0x100300000000029d029d0000020100002000000),
([c7,c8,c5,a0,b0,c0,c6,O9],0x10000000000000000000000000000),
([c7,c8,k0,a0,b0,c0,c6,O9],0x100000000000000003c000000000000),
([c7,c8,c5,a0,b0,c0,c6,a2D],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a3c],0x10000000000000000000000000000),
([c7,c8,c5,a0,s3,c0,c6,q6],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,c0,c6,q6],0x10000000000000000000000000000),
([c7,c8,a0,b0,d5,c0,c6,q6],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,c6,c9,q6],0x100000002f000001ec000001ec00000000000),
([c7,c8,c5,a0,b0,c0,c6,a4z],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,c0,c6,q1],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,q1],0x10000000000000000000000000000),
([c7,c8,a0,i7,b0,c0,c6,q1],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a2Z],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a4d],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,c0,c6,m5],0x100000000003900000003900000000000),
([c7,c8,c5,j7,b0,c0,c6,m5],0x100000000002a000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,m5],0x1000000000039000000000000000000),
([c7,c8,c5,g7,b0,c0,c6,B6],0x100001d000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,B6],0x100000000004000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a4m],0x100000000001be000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a4W],0x100000000004000000000000000000),
([c7,c8,c5,g7,b0,c0,c6,i0],0x100004e000000000000000000000000),
([c7,c8,c5,a0,i3,c0,c6,i0],0x10000000000780000003b9000000000000),
([c7,c8,c5,j7,b0,c0,c6,i0],0x100000000004000000000000000000),
([e8,c8,c5,a0,b0,c0,c6,i0],0x1001fd000000001880188000018801880201fd0000000000),
([k7,c8,c5,a0,b0,c0,c6,i0],0x100000000001d90000001d9000000000000),
([c7,c8,k0,a0,b0,c0,c6,i0],0x100003b0000003b0000003c000000000000),
([c7,c8,c5,e4,b0,c0,c6,m5],0x10000000000000000000000000000),
([c7,c8,a0,f3,b0,c0,c6,m5],0x1002e001001fb000000001ae00000000000000),
([c8,c5,a0,b0,d6,c0,c6,i0],0x10000000000000001ba0000000000000),
([c7,c8,a0,b0,d2,c0,c6,i0],0x100000000000000018f03e000000000000),
([c7,c8,c5,b0,f5,c0,c6,m5],0x10000390039000001be0000002a03903900000039000),
([c7,c5,a0,b0,e9,c0,c6,i0],0x10000103f000010000003f0000000000000),
([c7,c8,c5,a0,b0,c0,c6,a2N],0x1003000000000000000202c0000000000),
([c7,c8,c5,a0,b0,c0,c6,a3y],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a2P],0x1000000000039000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a3A],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,k3,c6,i0],0x100006f0000006f0000006f000000000000),
([c8,c5,a0,b0,c0,d9,c6,i0],0x10000000000000001bb0000000000000),
([c7,c8,c5,a0,b0,c0,c6,a42],0x1000000000001b0003d00000000000000),
([c7,c8,c5,a0,b0,c0,c6,Q2],0x10000000000000000000000000000),
([c7,c8,a0,i7,b0,c0,c6,Q2],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a46],0x1000000000039000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,Q3],0x100000000001be000000000000000000),
([c7,c8,a0,f3,b0,c0,c6,Q3],0x100001000000000010038000000000000),
([c7,d1,c5,a0,b0,c0,c6,j6],0x10000000002b005000000000000190190000),
([c7,c8,c5,a0,i3,c0,c6,j6],0x10000000002b0000000000000000000),
([c7,c8,G4,a0,b0,c0,c6,j6],0x100000002002b00000000000001a901fe00000),
([R6,c8,c5,a0,b0,c0,c6,j6],0x10000000002b00000000000000190190000),
([c7,c8,c5,a0,b0,c0,c6,j6],0x10000000002b001b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a3p],0x1000000000001b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a4n],0x1000000000001b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a4J],0x1000000000001b00000000000000000),
([c7,c8,c5,g7,b0,c0,c6,d0],0x1001901900001d0001a01dd300001a0030190000190019019000),
([c7,d1,c5,a0,b0,f9,c6,d0],0x10000000100000000000000019000000),
([c7,c8,c5,a0,i9,c0,c6,d0],0x1003a000001bd00002a82000000202bf000020202b9002020),
([c7,c8,c5,a0,b0,S2,c6,d0],0x100000002c000018000000000001d000000),
([c7,h9,c5,a0,b0,c0,c6,d0],0x1001000000002c05b05b001005b0205b00002000000),
([c7,i5,c5,a0,b0,c0,c6,d0],0x1000000000005000000000004d000000),
([c7,d1,l5,a0,b0,c0,c6,d0],0x1000000010000000000000001a9000000),
([e8,d1,c5,a0,b0,c0,c6,d0],0x100000001cb00000000000000000000019),
([c7,w6,c5,a0,b0,c0,c6,d0],0x100000000000500000000000000000),
([c7,c8,c5,a0,i3,c0,c6,d0],0x10000000001002ed00000000000000000),
([c7,x2,c5,a0,b0,c0,c6,d0],0x100000000000500000000000000000),
([c7,u2,c5,a0,b0,c0,c6,d0],0x100000000000500000000000000000),
([t8,c8,c5,a0,b0,c0,c6,d0],0x100190000000190018a000002e902a019000019000190190190),
([c7,p6,c5,a0,b0,c0,c6,d0],0x100000000000500000000000000000),
([c7,c8,c5,j7,b0,c0,c6,d0],0x1000000000002ec00000000000000000),
([e8,c8,l5,a0,b0,c0,c6,d0],0x100000002000000000000000000000),
([x5,c8,c5,a0,b0,c0,c6,d0],0x1000000000001800000000000000000),
([c7,c8,c5,S4,b0,c0,c6,d0],0x10000000000000000000000000000),
([c7,S1,c5,a0,b0,c0,c6,d0],0x1000000000005000000000001d000000),
([c7,x7,c5,a0,b0,c0,c6,d0],0x100000000000500000000000000000),
([e8,c8,c5,a0,b0,c0,c6,d0],0x1000000000007d00000000000000000),
([B8,c8,c5,a0,b0,c0,c6,d0],0x1000000000007d00000000000000000),
([a58,c8,c5,a0,b0,c0,c6,d0],0x1000000000001800000000000000000),
([c7,a5b,c5,a0,b0,c0,c6,d0],0x100000000000500000000000000000),
([k7,c8,c5,a0,b0,c0,c6,d0],0x1000000000002eb000000000000190190000),
([S3,c8,c5,a0,b0,c0,c6,d0],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,d0],0x1000000000001b00000000000000000),
([e8,S0,c5,a0,b0,c0,c6,d0],0x10000000000000000000000000000),
([c7,c8,k4,a0,b0,c0,c6,d0],0x1001900000580019002000000201900001902019019000),
([c7,c8,k0,a0,b0,c0,c6,d0],0x10019000003b0000593000001bc3c03019000019000000),
([c7,c8,c5,t0,b0,c0,c6,d0],0x1001900000000018a000002fd0301900001900001900),
([c7,c8,a0,i7,b0,c0,c6,d0],0x1000000018000000000000000000000),
([c7,c8,a0,f3,b0,c0,c6,d0],0x100102b0000100003800010001a01001001000000),
([c7,c8,c5,a0,b0,c0,d4,j6],0x10000000004001fe00000001900001900001900),
([c7,c8,c5,a0,b0,c0,u6,d0],0x10000019c000000300000001900001901901903019030),
([c7,c8,c5,a0,b0,c0,c6,a2v],0x1000000000001b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a2L],0x1000000000001b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a37],0x1000000000001b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a3D],0x1000000000001b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a3e],0x1000000000001b00000000000000000),
([c7,d1,c5,a0,b0,c0,c6,l8],0x100000000000500000000000000000),
([c7,c8,l5,a0,b0,c0,c6,l8],0x100000002000000000000000000000),
([c7,c8,a39,a0,b0,c0,c6,l8],0x10000000000000000000000000000),
([e8,c8,c5,a0,b0,c0,c6,l8],0x1000000000007d00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,l8],0x1000000000001b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a3J],0x1000000000001b00000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a4h],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a4r],0x10000000000000000000000000000),
([c7,d1,c5,a0,b0,c0,c6,q8],0x10000000000000000000000000000),
([e8,c8,c5,a0,b0,c0,c6,q8],0x10000000000000000000000000000),
([B8,c8,c5,a0,b0,c0,c6,q8],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,a2A],0x10000000000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,R1],0x100000000039001b00000000000001d0000),
([c7,c8,c5,a0,b0,c0,c6,L4],0x1000000000001b00000000000000000),
([e8,c8,c5,a0,b0,c0,c6,N4],0x1000000000007d00000000000000000),
([c7,c8,c5,a0,b0,x6,c6,g9],0x10000400000039000000000000000000),
([c7,h9,c5,a0,b0,c0,c6,g9],0x100004000000390500000000000000000),
([c7,i5,c5,a0,b0,c0,c6,g9],0x100000000039005000000000004d004d0000),
([c7,c8,l5,a0,b0,c0,c6,N5],0x10000000200000000050000001a9000000),
([c7,c8,c5,a0,q0,c0,c6,d0],0x1001900190000019002000000201900001902019019000),
([c8,c5,a0,b0,d6,c0,c6,d0],0x1000000000000000101fa000000000000),
([c8,c5,a0,b0,d6,c0,c6,g9],0x100000000000000001fa000000000000),
([c7,c8,c5,a0,d5,c0,c6,j6],0x1000000000003d00000000000000000),
([c7,d1,c5,a0,d5,c0,c6,d0],0x10000500000003d00000000000000000),
([e8,c8,c5,a0,d5,c0,c6,d0],0x100007d00000007d0000200000000000030),
([c7,c8,e3,a0,d5,c0,c6,d0],0x100005c00000003000000000003000000),
([c7,c8,a0,e4,d5,c0,c6,d0],0x100005c0003d200000000000005b05b02000000),
([c7,c8,a0,b0,d2,c0,c6,d0],0x100007c0000000000010000000000000),
([c7,c8,a0,b0,d2,c0,c6,g9],0x100007c000000000000000000000000),
([c7,c8,c5,a0,j0,c0,c6,d0],0x10000000000000000000000000000),
([c7,c8,c5,b0,g4,c0,c6,d0],0x1000000000001800000000000000000),
([c7,c5,a0,b0,e9,c0,c6,d0],0x100000000000000001c0000000030000),
([c7,c8,c5,b0,g4,c0,c6,g9],0x1000000000001800000000000000000),
([c7,c8,c5,a0,b0,g8,c6,i0],0x100000000001de0000002ff000000000000),
([c7,c5,a0,b0,c0,c6,c9,q1],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,c6,c9,m5],0x100000000020000002a0000000000000),
([c7,c8,c5,a0,b0,k3,c6,d0],0x10019000006f00190028f2000003ac6f0201900001902019019000),
([c8,c5,a0,b0,c0,d9,c6,d0],0x100000000000000001ff000000000000),
([c7,c8,c5,a0,b0,g8,c6,d0],0x10000000000102ca00000000000000000),
([c7,c5,d8,a0,b0,c6,c9,g9],0x100001a00006001ae00600000600000000000),
([c7,c5,a0,b0,c0,c6,c9,j6],0x100000000000002b02b005000000003a0000),
([c7,c5,a0,b0,c0,c6,g6,d0],0x100000000000002c00050000000020000),
([c7,l5,a0,b0,c0,c6,c9,d0],0x1000000000002000000000003000000),
([e8,c5,a0,b0,c0,c6,c9,d0],0x1000000000001aa00000000000000000),
([c7,c5,a0,d5,c0,c6,c9,d0],0x1000000050000000003d000000000000),
([c7,c8,a0,d5,c0,c6,f4,d0],0x103d0000001b000000000000000000000),
([c7,c5,a0,b0,c0,c6,c9,l8],0x100000000000000005000000000000),
([c7,c5,a0,b0,c0,c6,c9,q8],0x10000000000000000000000000000),
([c7,c5,a0,b0,c0,c9,i0,g9],0x100028c00028c000000028c003900028c0000000000),
([c7,c8,c5,d8,a0,i9,b0,c0,c6],0x1000480000004b0000000000003a000000000000000),
([c7,c8,c5,a0,q7,d7,b0,c0,c6],0x100000000001df00000000000000000000000000),
([c7,c8,c5,a0,d7,b0,v0,c0,c6],0x10000000007000000000000000000000000000),
([c7,c8,c5,a0,b0,d5,c0,c6,s2],0x1000018c0000000000000000000000000000690002fc0),
([c7,c8,c5,a0,b0,j0,c0,c6,d4],0x10000007e000000000000000000000000000000),
([c7,c8,c5,a0,d7,b0,c0,c6,M8],0x10010000002b0000000000000000000000000000),
([c7,c5,a0,d7,b0,c0,c6,c9,i0],0x100001a01000000002b00000000000000000000000),
([c7,c8,c5,a0,b0,c0,c6,d4,j6],0x1000000000000000019d000000003a00000001900000),
([c8,c5,a0,b0,c0,j4,c6,d4,d0],0x10000200000190002b900000000003db00000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D7 : List StD := ([
([c7,c5,a0,i3,e9,c6],0x100000601000000000),
([k7,c5,a0,b0,e9,c6],0x10000029a01a000000000),
([c7,F8,r7,b0,c0,c6],0x10000490602a0049004902039a06939a02049),
([c7,a0,v4,b0,c0,c6],0x1001a01a02b02b03a00000003cb03a0),
([c7,c8,a0,b0,d2,a68,c0],0x100000000000000018f000000),
([c7,c8,c5,a0,p4,i3,c6],0x100000780000000000000000),
([k7,c8,c5,a0,p4,b0,c6],0x1000001d90000000000000000),
([c7,c8,c5,d8,e4,i3,c6],0x1000000000000000000000),
([c7,c8,k0,a0,a5o,b0,c6],0x1000003b0000000000000000),
([c7,d1,a0,f3,d7,b0,c6],0x1002b0000002ce02ce002ba0002ce00001cb000),
([c7,c8,d8,a0,d7,d2,c6],0x100000048000000000000000),
([c7,c8,a0,p4,d7,d5,c6],0x10000000006c000000000000),
([c7,c8,d8,e4,d7,d5,c6],0x1000000000000000000000),
([c7,c8,c5,g7,b0,g0,c6],0x101d0000000002d28b018d04e00004b02d02d000),
([c7,d1,c5,a0,b0,R3,c6],0x1000000000000000000000),
([c7,c8,c5,a0,i9,g0,c6],0x1000000480004801bd01f01bd048000404b04801bd02b80),
([c7,c8,c5,a0,i3,g0,c6],0x1000000000000000000000),
([c7,c8,c5,j7,b0,g0,c6],0x1000000000000000000000),
([e8,c8,c5,a0,b0,g0,c6],0x1000000000000000000000),
([a5T,c8,c5,a0,b0,g0,c6],0x1000000000000000002d0000),
([k7,c8,c5,a0,b0,g0,c6],0x1000000000000000000000),
([c7,c8,k0,a0,b0,g0,c6],0x1000000000038e03038e000000000),
([c7,c8,a5S,a0,b0,g0,c6],0x100000000003a80303a8000000000),
([c8,c5,a0,b0,d6,g0,c6],0x100000048000000000000000),
([c7,c8,a0,b0,d2,g0,c6],0x100000000000000000004800),
([c7,c5,a0,b0,T3,g0,c6],0x10000000000000000030000),
([c7,c8,c5,a0,b0,a5w,c6],0x100006f02d000006f01a06f002d00402d02d02d00),
([c7,c8,c5,d8,b0,R4,c6],0x1000002d02d00002d018d0000002d0000),
([c7,c8,c5,a0,d7,E5,c6],0x100000048000000000000000),
([c7,d1,c5,a0,d7,j0,c6],0x10000000000000000001cb000),
([c7,c8,c5,a0,i3,T6,c6],0x100000000000000000048000),
([c7,c8,c5,a0,b0,T6,c6],0x100000000000000000048000),
([c7,c8,c5,d8,b0,G2,c6],0x10001e00000001be701a039000001e001e00),
([c7,c8,c5,d8,i3,S8,c6],0x10000000000701a078000001e0000),
([c7,c8,c5,d8,i3,f5,c6],0x10000000000701a078000001e0000),
([c7,c8,c5,a0,g0,y3,c6],0x1000000000000000000000),
([c7,c8,c5,a0,b0,a5z,c6],0x1000002d000006f0206f0000202d02d000),
([c8,c5,a0,b0,g0,T7,c6],0x1000000000000000000000),
([c7,c8,a0,b0,g0,T8,c6],0x1000000000000000000000),
([d1,w9,c5,a0,b0,m7,c6],0x100000000000000001af00000),
([c7,d1,c5,a0,b0,N9,c6],0x1000000000000000000000),
([c7,c8,c5,a0,i3,x6,c6],0x100000078000000000000000),
([c7,C3,c5,g7,b0,c0,c6],0x10000003a000000000000198000),
([c7,h9,c5,g7,b0,c0,c6],0x10000003a000000000000198000),
([c7,T0,c5,g7,b0,c0,c6],0x104d000000000398030000004d04d000),
([c7,i5,c5,g7,b0,c0,c6],0x104d00000000028b030000004d04d000),
([c8,u8,c5,g7,b0,c0,c6],0x1000000000000000000000),
([c7,d1,l5,a0,b0,f9,c6],0x1000000000000000000000),
([e8,d1,c5,a0,b0,f9,c6],0x1000000000000000000000),
([c7,d1,c5,a0,b0,f9,c6],0x1000000000000000000000),
([c7,d1,c5,a0,b0,P2,c6],0x1000000000000000000000),
([c7,c8,c5,a0,b0,a5A,c6],0x1000000000000000000000),
([c7,d1,c5,a0,b0,Q0,c6],0x1000000000000000000000),
([c7,i5,c5,a0,i9,c0,c6],0x10000001ab0001ab01bd02001ab000200000),
([e8,c8,c5,a0,b0,S2,c6],0x1000000000000000000000),
([c7,d1,c5,a0,s3,c0,c6],0x1000000000000000000000),
([c7,h9,c5,a0,i3,c0,c6],0x100000078000000000000000),
([c7,a6d,c5,j7,b0,c0,c6],0x10000004000000000000000),
([c7,h9,c5,j7,b0,c0,c6],0x10000004000000000000000),
([e8,h9,c5,a0,b0,c0,c6],0x1000000188039d004002029b000000000198),
([k7,h9,c5,a0,b0,c0,c6],0x10000001d9000000000000000),
([c7,a6f,c5,a0,i3,c0,c6],0x100000780000000000000000),
([c7,i5,c5,a0,i3,c0,c6],0x100000780000000000000000),
([c7,a6e,c5,j7,b0,c0,c6],0x1000000000000000000000),
([c7,i5,c5,j7,b0,c0,c6],0x1000000000000000000000),
([e8,i5,c5,a0,b0,c0,c6],0x1000000000000000000000),
([k7,i5,c5,a0,b0,c0,c6],0x1000000000000000004d0000),
([e8,d1,l5,a0,b0,c0,c6],0x10000000000000000000001a9),
([c7,c8,G4,a0,i3,c0,c6],0x10000010000000000000000),
([c7,c8,l5,S4,b0,c0,c6],0x1000000000000000000000),
([R6,c8,G4,a0,b0,c0,c6],0x1000002b000000000001a901a90000),
([S3,c8,l5,a0,b0,c0,c6],0x1000000000000000000000),
([e8,S1,c5,a0,b0,c0,c6],0x1000000000000000000000),
([c7,a5s,c5,a0,b0,c0,c6],0x10000002f803c004002029b0000198029b04019803c0),
([c7,a5x,c5,a0,b0,c0,c6],0x10000002f9000000000000000),
([c7,a5y,c5,a0,b0,c0,c6],0x1000000000000000000000),
([e8,S0,l5,a0,b0,c0,c6],0x1000000000000000000000),
([d1,c5,e3,a0,b0,m7,c6],0x1000000000000000000000),
([c7,c5,u5,a0,b0,e9,c6],0x10000000002f0000000038b0000),
([h8,c5,e3,a0,b0,e9,c6],0x1000000000000000000000),
([c7,c8,a5k,a0,b0,c0,c6],0x1000001a900001d01d0201a90000201a901a9000),
([c7,h9,k0,a0,b0,c0,c6],0x10000003b000000000000000),
([c7,a5n,k0,a0,b0,c0,c6],0x10000003b000000000000000),
([c7,i5,k0,a0,b0,c0,c6],0x100000000003b0304d000000000),
([c8,c5,a5h,a0,b0,c0,c6],0x10000000000000020000000),
([c8,c5,a5i,a0,b0,c0,c6],0x1000000000000000000000),
([c7,F8,r7,a0,b0,c0,c6],0x100004929c06029c049060000490049049000029c3c90049),
([c7,c5,a0,B0,b0,e9,c6],0x100000029a0003f0000000038d0000),
([c7,c8,c5,a5K,b0,c0,c6],0x1000000000000000000000),
([c7,c5,a0,a5C,b0,c0,c6],0x100010000003f0000000000100),
([c7,s4,a0,G3,b0,c0,c6],0x10000001000289000000000000289),
([c7,c8,a0,M1,b0,c0,c6],0x1000000000000000000000),
([c7,c5,a0,v4,b0,c0,c6],0x100000000039c00002bb0000002b00),
([c7,C3,g7,k1,b0,c0,c6],0x1000000000000000000198000),
([c7,C3,a0,k1,b0,c0,c6],0x10000000001ea000000000198000),
([c7,a62,a0,C0,b0,c0,c6],0x10000000002bc000000000000),
([c7,c5,d8,x9,b0,c0,c6],0x10001eb000039b00000000000000),
([c7,e3,a0,x9,b0,c0,c6],0x10000000005801c000000001990200),
([c7,a0,v4,f3,b0,c0,c6],0x10000002b00000003a00000002b0),
([c8,c5,a0,T5,b0,c0,c6],0x1000000000000000000000),
([c8,a0,i7,T5,b0,c0,c6],0x1000000000000000000000),
([c7,c8,k0,a5p,b0,c0,c6],0x1000000000000000000000),
([c8,c5,a0,a5L,b0,c0,c6],0x1000000000000000000000),
([c8,c5,a0,T9,b0,c0,c6],0x1000000000000000000000),
([c8,a0,f3,T9,b0,c0,c6],0x100000000000004b00000000),
([c7,c5,a0,d7,d3,e9,c6],0x1000000000000000000000),
([c7,c5,a0,i3,b0,e9,c6],0x10000000001000000000000),
([c8,c5,g7,i9,b0,c0,c6],0x1002b9000000000000003a00000),
([c7,c5,r7,F7,b0,c0,c6],0x100000002a002a0000000003ca000),
([c8,k4,a0,i9,b0,c0,c6],0x100200000002b800000001f00000),
([c8,c5,a0,b0,a5l,c0,c6],0x1000000000000000000000),
([c8,c5,a0,i9,q0,c0,c6],0x100000000000000001f00000),
([c7,c5,a0,b0,w5,e9,c6],0x1000000000000000000000),
([d1,c5,a0,b0,v3,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,a60,c0,c6],0x1000000000000000000000),
([d1,c5,a0,b0,e0,m7,c6],0x1000000000000000000000),
([h8,c5,a0,b0,e0,e9,c6],0x1000000000000000000000),
([c8,c5,a0,b0,a5Z,c0,c6],0x1000000000000000000000),
([c8,c5,g7,b0,d6,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,a5q,c0,c6],0x10000000000400000000000),
([c8,c5,a65,b0,d6,c0,c6],0x1000000000000000000000),
([h9,c5,a0,b0,d6,c0,c6],0x100000000001ba00000000000),
([c8,c5,a0,b0,a5t,c0,c6],0x1000000000000000000000),
([i5,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([d1,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([w6,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([x2,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([u2,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([s6,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([p6,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([a64,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([c8,c5,j7,b0,d6,c0,c6],0x1000000000000000000000),
([x7,c5,a0,b0,d6,c0,c6],0x1000000000000000000000),
([c8,c5,a0,i9,u7,c0,c6],0x100000000000000001f00000),
([c8,k4,a0,b0,d6,c0,c6],0x1000000000000000000000),
([c8,a0,a63,b0,d6,c0,c6],0x1000000000000000000000),
([c8,a0,f3,b0,d6,c0,c6],0x10000000000000010000000),
([c8,c5,a0,d6,t9,c0,c6],0x1000000000000000000000),
([c7,c5,a0,b0,a5I,c0,c6],0x100000000007f00000000000),
([c5,a0,b0,d6,C2,c0,c6],0x1000000000000000000000),
([c5,a0,b0,d6,x8,c0,c6],0x1000000000000000000000),
([d1,c5,a0,b0,T1,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,T1,c0,c6],0x1000000000000000000000),
([c5,a0,b0,d6,P0,c0,c6],0x1000000000000000000000),
([c7,d1,c5,a0,d5,f9,c6],0x1000000000000000000000),
([c7,c8,c5,a0,a5N,c0,c6],0x1000000000000000000000),
([c7,c8,p8,a0,l0,c0,c6],0x100000000018c018c00000000000),
([c7,d1,p8,a0,d5,c0,c6],0x10000000000000000000003c),
([c7,c8,O2,a0,d5,c0,c6],0x1000000000000000000007d0),
([c7,c5,a0,b0,u9,e9,c6],0x1000000000000000000000),
([c7,d1,a0,b0,s5,c0,c6],0x1000000000000000000000),
([c7,h9,a0,b0,r0,c0,c6],0x100000000006c00000000000),
([c7,c5,a0,d7,d5,e9,c6],0x1000000000000000000000),
([c7,d1,a0,d7,d2,c0,c6],0x1000000000000000000000),
([c7,h9,a0,d7,d5,c0,c6],0x100000000006c00000000000),
([c7,h9,a0,b0,l0,c0,c6],0x10000005000028d00000000000),
([c7,h9,a0,b0,d2,c0,c6],0x1000000000018f00000000000),
([c7,c8,g7,b0,d2,c0,c6],0x1000000000000000000000),
([c7,i5,a0,b0,d2,c0,c6],0x100000000000000000001ab00),
([c7,a67,a0,b0,d2,c0,c6],0x1000000000018f00000000000),
([c7,d1,a0,b0,d2,c0,c6],0x1000000000000000000000),
([c7,w6,a0,b0,d2,c0,c6],0x1000000000000000000000),
([c7,x2,a0,b0,d2,c0,c6],0x1000000000000000000000),
([c7,u2,a0,b0,d2,c0,c6],0x1000000000000000000000),
([t8,c8,a0,b0,d2,c0,c6],0x1000000000000000000000),
([c7,s6,a0,b0,d2,c0,c6],0x1000000000000000000000),
([c7,p6,a0,b0,d2,c0,c6],0x1000000000000000000000),
([c7,a69,a0,b0,d2,c0,c6],0x1000000000000000000000),
([x5,c8,a0,b0,d2,c0,c6],0x1000000000000000000000),
([c7,c8,j7,b0,d2,c0,c6],0x1000000000000000000000),
([c7,x7,a0,b0,d2,c0,c6],0x1000000000000000000000),
([e8,c8,a0,b0,d2,c0,c6],0x10000000000400000000000),
([k7,c8,a0,b0,d2,c0,c6],0x1000000000000000000000),
([c7,d1,a0,b0,v2,c0,c6],0x10000000000000000000001),
([c8,a66,a0,b0,d2,c0,c6],0x1000000000000000000003e0),
([c8,e3,a0,b0,P6,c0,c6],0x1000000000000000000000),
([c7,a0,x9,b0,d5,c0,c6],0x1000000000000004a01c000000),
([d1,a0,b0,d6,d2,c0,c6],0x1000000000000000000000),
([c7,c8,a0,t9,d2,c0,c6],0x1000000000000000000000),
([c7,a0,b0,C2,d2,c0,c6],0x1000000000000000000000),
([c7,a0,b0,x8,d2,c0,c6],0x1000000000000000000000),
([c7,c5,a0,b0,l0,c0,g6],0x1000000000000000000000),
([c7,c8,c5,a0,S9,c0,c6],0x100000000028a00000028a00038c000),
([c7,c8,k4,a0,S9,c0,c6],0x10000000001d0000003bf00038c000),
([c7,c8,a0,b0,a5m,c0,c6],0x1000000000000000000000),
([c7,c8,a0,b0,a5j,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,a5O,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,a61,c0,c6],0x1000000000000000000000),
([d1,c5,a0,b0,n6,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,n6,c0,c6],0x1000000000000000000000),
([c8,a0,e4,b0,n6,c0,c6],0x10000000000000039e0000000),
([c8,a0,b0,d2,n6,c0,c6],0x1000000000000000000000),
([c7,c5,a0,b0,N8,c0,c9],0x100000002ef00002ef00000000300),
([c7,a0,b0,d2,B7,c0,c6],0x1000000000000000000000),
([c5,a0,b0,n6,B7,c0,c6],0x1000000000000000000000),
([c7,c5,a0,b0,g0,e9,c6],0x1000000000000000000000),
([c7,c5,a0,b0,T3,c0,c6],0x10000000000000000030000),
([c7,c8,c5,b0,a5v,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,a5U,c0,c6],0x1000000000000000000001bb0),
([c7,c8,c5,b0,a5u,c0,c6],0x1000000000000000000000),
([c7,c8,c5,b0,a5R,c0,c6],0x1000000000000000000000),
([e8,c8,c5,b0,g4,c0,c6],0x1000000000000000000000),
([k7,c8,c5,b0,g4,c0,c6],0x1000000000000000000000),
([c7,c5,a0,b0,a5D,c0,c6],0x100000000000000000003cc00),
([c7,c5,d8,b0,F9,c0,c6],0x102b00001002000000004f000001a0),
([c7,c8,k1,b0,n4,c0,c6],0x10701d01a01a0700001dd000701a00000000),
([c7,c8,k1,b0,f5,c0,c6],0x10701ea01ea70000001dd0001ea01ea001ea04b00000),
([c7,c8,C0,b0,f5,c0,c6],0x107002bc0000000002bc02bc002bc000000),
([c8,c5,a0,d6,k8,c0,c6],0x10000001000000000000000),
([d1,c5,b0,d6,g4,c0,c6],0x1000000000000000000000),
([c7,c5,b0,C2,g4,c0,c6],0x1000000000000000000000),
([c7,c5,b0,x8,g4,c0,c6],0x1000000000000000000000),
([c7,c8,a0,d2,k8,c0,c6],0x100000000000000010001000),
([c7,d1,b0,d2,g4,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,T7,c0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,a5X,c0,c6],0x1000000000000000000000),
([c7,c8,c5,a0,a5M,c0,c6],0x1000000000000000000000),
([c7,c8,c5,a0,G6,c0,c6],0x1000000000000000000000),
([c7,c8,a0,f3,G6,c0,c6],0x10000000001000002ee0000000),
([c7,c8,a0,b0,T8,c0,c6],0x1000000000000000000000),
([c7,c8,a0,b0,a5Y,c0,c6],0x1000000000000000000000),
([c7,s4,a0,b0,G1,c0,c6],0x100000000002fb000000000002fb),
([c7,c8,a0,b0,a5W,c0,c6],0x10000000000100000000000),
([c7,c8,b0,d2,y1,c0,c6],0x1000000000000000000000),
([c8,c5,b0,n6,y1,c0,c6],0x1000000000000000000000),
([c7,c5,b0,B7,y1,c0,c6],0x1000000000000000000000),
([c7,c5,a0,b0,m7,e9,c6],0x10000002f000000000001af0000),
([c7,c5,a0,b0,e9,f9,c6],0x1000000000000000000000),
([c7,c5,a0,b0,a5H,c0,c6],0x1000001000003f000000001000),
([c7,c5,a0,b0,a5P,c0,c6],0x10000000000000000030000),
([c5,a0,a5E,b0,e9,c0,c6],0x100000100000000010000000),
([c7,a0,i7,b0,e9,c0,c6],0x1000000000000000000000),
([c7,a0,a5F,b0,e9,c0,c6],0x100000100000000010000000),
([c7,a0,f3,b0,e9,c0,c6],0x100000100000000010000000),
([c5,a0,b0,d6,e9,c0,c6],0x1000000000000000000000),
([c7,a0,b0,d2,e9,c0,c6],0x1000000000000000000000),
([c7,c5,a0,a5G,e9,c0,c6],0x10000000000000000029a0000),
([c7,c5,b0,g4,e9,c0,c6],0x1000000000000000000000),
([c7,c5,a0,b0,e9,c0,T2],0x1028c000010200003f0005004c0029a0000),
([c7,h9,c5,a0,b0,k3,c6],0x10000006f0000000000001980006f),
([c7,i5,c5,a0,b0,k3,c6],0x1000004d000006f0204d0000204d04d000),
([c8,u8,c5,a0,b0,k3,c6],0x1000000000000000000000),
([d1,c5,a0,d7,b0,d9,c6],0x1000003990000000000000000),
([c8,c5,a0,i9,b0,k3,c6],0x10020000000400000001f00000),
([c8,c5,a0,b0,d6,k3,c6],0x1000000000000000000000),
([c7,c8,a0,b0,d2,k3,c6],0x1000000000000000000000),
([c8,c5,a0,b0,g0,d9,c6],0x1000000000000000000000),
([c7,c8,c5,b0,g4,k3,c6],0x1000000000000000000000),
([d1,c5,a0,b0,m7,d9,c6],0x1000000399000000000000000),
([h9,c5,a0,b0,c0,d9,c6],0x100000000001bb00000000000),
([i5,c5,a0,b0,c0,d9,c6],0x1000000000000000000000),
([c8,a0,i7,b0,c0,d9,c6],0x1000000000000000000000),
([c8,a0,B9,b0,c0,d9,c6],0x1000000000000000000000),
([c8,a0,f3,b0,c0,d9,c6],0x10000000000000010000000),
([c8,a0,a6a,b0,c0,d9,c6],0x1000001a0000000000000000),
([c8,c5,a0,b0,c0,a5B,c6],0x1000000000000000000000),
([c8,a0,b0,s5,c0,d9,c6],0x1000000000000000000000),
([c8,a0,b0,a6b,c0,d9,c6],0x1000000000000000000000),
([c8,a0,b0,d2,c0,d9,c6],0x1000000000000000000000),
([c8,c5,a0,y3,c0,d9,c6],0x1000000000000000000000),
([c8,c5,b0,G5,c0,d9,c6],0x1000000000000000000000),
([c8,c5,b0,a6c,c0,d9,c6],0x1000000000000000000000),
([c8,c5,b0,g4,c0,d9,c6],0x1000000000000000000000),
([c5,a0,b0,e9,c0,d9,c6],0x1000000000000000000000),
([c7,c5,a0,b0,c0,a5J,c6],0x100000000003f00000000000),
([c7,c5,a0,b0,c0,a5Q,c6],0x1000000000000000000000),
([c5,a0,b0,v3,c0,m6,c6],0x1000000000000000000000),
([c7,a0,b0,s5,c0,m6,c6],0x1000000000000000000000),
([c7,c5,b0,G5,c0,m6,c6],0x1000000000000000000000),
([c5,a0,b0,c0,d9,P5,c6],0x1000000000000000000000),
([c7,h9,c5,a0,b0,g8,c6],0x10000001de000000000000000),
([c7,i5,c5,a0,b0,g8,c6],0x1000000000000000000000),
([c7,c5,d8,a0,i3,c6,c9],0x100006001a06000060000000000),
([c7,s4,a0,f3,b0,c6,g9],0x10000000001d80000000000001d8),
([c7,a0,e4,b0,c0,P9,c6],0x1000000002fa00002fa002890000000),
([c7,a0,x9,b0,c0,p0,c6],0x1000000000000003801c000000),
([d1,c5,a0,b0,d6,g8,c6],0x1000000000000000000000),
([s6,c5,a0,b0,d6,g8,c6],0x1000000000000000000000),
([c8,c5,a0,b0,d6,P1,c6],0x1000000000000000000000),
([c8,a0,e4,b0,c0,y2,c6],0x10000000000000039f0000000),
([c5,a0,b0,c0,y2,Q1,c6],0x1000000000000000000000),
([c7,d1,a0,b0,d2,g8,c6],0x1000000000000000000000),
([c7,s6,a0,b0,d2,g8,c6],0x1000000000000000000000),
([c7,c8,a0,b0,d2,y0,c6],0x1000000000000000000000),
([c8,c5,a0,b0,n6,y0,c6],0x1000000000000000000000),
([c7,d1,c5,b0,g4,g8,c6],0x1000000000000000000000),
([c7,s6,c5,b0,g4,g8,c6],0x1000000000000000000000),
([c7,c8,f3,b0,f5,c6,g9],0x1001d870070001be00001d801ae01d8001d807001d8000),
([c7,c8,c5,b0,y1,y0,c6],0x1000000000000000000000),
([c5,a0,b0,c0,C1,R7,c6],0x1000000000000000000000),
([c7,c5,a0,b0,a5r,c6,s2],0x100002f00020000200000006901f002),
([c7,c5,a0,b0,e9,c6,u6],0x100002f0300000000000001af000),
([c8,a0,B5,b0,c0,c6,d4],0x1000000000000000000000),
([c8,g7,k1,b0,c0,c6,d4],0x1000000000000000000000),
([c8,a0,k1,b0,c0,c6,d4],0x1000000000000004b0000000),
([c5,a0,b0,c0,P4,c6,d4],0x100000003a0000001af00000000),
([c7,c5,T4,b0,c0,c6,G0],0x1001000000002a049049002a0000000),
([c7,a0,f3,b0,c0,c6,a5V],0x100000002b00002b000380000000),
([c7,c5,T4,b0,c0,c6,Q8],0x100000000000490000000000),
([c7,c5,a0,s3,c0,c6,c9],0x100000002f0002f02f0000000000),
([e8,l5,a0,b0,c0,c6,c9],0x1000000000000000000000),
([c7,a0,i7,b0,c0,c6,g6],0x1000000000000000000000),
([c7,a0,f3,b0,c0,c6,g6],0x10000002ba02fa00002cd000380000000),
([c7,a0,O7,b0,c0,c6,c9],0x1000000000001aa0000000000),
([c7,c5,r7,b0,c0,T2,g6],0x100002a0000002a049000049000000),
([c7,a0,b0,d5,c0,c6,G0],0x100002a00000002a00004a000000),
([c5,a0,b0,v3,c0,c6,c9],0x1000000000000000000000),
([c5,a0,b0,d6,c0,c6,g6],0x1000000000000000000000),
([c5,a0,b0,d6,c0,c6,c9],0x1000000000000000000000),
([c7,p8,a0,d5,c0,c6,c9],0x1000018e00018e000000002f000000),
([c7,a0,b0,s5,c0,c6,c9],0x1000000000000000000000),
([c7,a0,b0,d2,c0,c6,g6],0x1000000000000000000000),
([c7,a0,d7,d2,c0,c6,c9],0x1000000000000000000000),
([c7,a0,b0,d2,c0,c6,c9],0x1000000000000000000000),
([c7,a0,b0,v2,c0,c6,c9],0x1000000000002f0000000000),
([c7,a0,b0,R5,c0,c6,c9],0x1000000000000000000000),
([a0,b0,d6,d2,c0,c6,c9],0x1000000000000000000000),
([c5,a0,b0,n6,c0,c6,c9],0x1000000000000000000000),
([c7,f3,b0,f5,c0,c6,c9],0x100101ae0380038000003a000000003800),
([c5,b0,d6,g4,c0,c6,c9],0x1000000000000000000000),
([c7,b0,d2,g4,c0,c6,c9],0x1000000000000000000000),
([c5,a0,b0,c0,d9,c6,g6],0x1000000000000000000000),
([c5,a0,b0,c0,d9,c6,c9],0x1000000000000000000000),
([c5,a0,b0,d6,g8,c6,c9],0x1000000000000000000000),
([c5,a0,b0,c0,y2,c6,c9],0x1000000000000000000000),
([c7,a0,b0,d2,g8,c6,c9],0x1000000000000000000000),
([c7,c5,b0,g4,g8,c6,c9],0x1000000000000000000000),
([c5,a0,b0,c0,C1,c6,c9],0x1000000000000000000000),
([c5,g7,b0,c0,c6,d4,c9],0x1000000003a0001ca000001ca00000),
([k4,a0,b0,c0,c6,d4,c9],0x1000000001f0001ca000001ca00000),
([c5,a0,b0,k3,c6,d4,c9],0x1000000001f0001af000001af00000),
([c7,c8,a0,d5,c0,c6,N7],0x100002000000000000200000),
([c7,c5,a0,b0,c0,g6,q1],0x1000000000000000000000),
([c7,c8,k1,b0,c0,c6,B6],0x100001d00000000000000000),
([c7,c8,k1,b0,c0,c6,i0],0x100001ea00000000000000000),
([c7,c5,a0,b0,c0,g6,m5],0x10000000028c00390028c000000000),
([c7,c5,e4,b0,c0,c9,m5],0x10000000039b0000000000000),
([c7,c5,b0,f5,c0,c9,m5],0x10000003900000000000003900),
([c7,c5,a0,b0,e9,c6,j6],0x1000000000000000003a0000),
([c7,h9,a0,d5,c0,c6,d0],0x100005b000000000000200000),
([c7,c8,a0,v2,c0,c6,d0],0x100002000000000000200000),
([c7,a0,f3,b0,c6,c9,g9],0x1000000002cf00002cf001ae0000000),
([c7,c8,c5,d8,q7,d7,b0,c6],0x10000001df0000000000000000000000),
([c7,c8,c5,d8,d7,b0,v0,c6],0x100000700000000000000000000000),
([c8,c5,g7,a0,i9,b0,c0,c6],0x10000000004b000038f000000000000000),
([c7,c8,c5,a0,i9,j0,c0,c6],0x1000480000000000000000000000000),
([c7,c8,c5,k1,b0,n4,c0,c6],0x100028b000000000000000398003a00000000),
([c7,c8,c5,e4,b0,n4,c0,c6],0x1000000000000000000003a00000000),
([c8,c5,g7,b0,n4,c0,c6,d4],0x10000004b0000000000000000000000),
([c8,c5,a0,b0,n4,c0,c6,d4],0x1000000038f000000000000000000000),
([c7,c5,a0,i9,b0,c0,c6,g6],0x100000200000000000000000000000),
([c7,c8,c5,b0,n4,c0,c6,B6],0x10000000000000000000000000000),
([c7,c8,c5,b0,n4,c0,c6,i0],0x10000000000000000000000000000),
([c8,c5,g7,b0,c0,c6,d4,d0],0x100000019002b9000000003c8000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D6 : List StD := ([
([c7,c8,k1,b0,g0,c6],0x101d00000018d01ea001ea04b02d02d00),
([c7,c8,f3,b0,G2,c6],0x100038a00001a01d8001d80038a000),
([c7,T0,k1,b0,c0,c6],0x103890000003000002cc02cc00),
([c7,i5,k1,b0,c0,c6],0x103890000003000002cc02cc00),
([c7,a0,a6h,b0,c0,c6],0x10003a000000289000002b0),
([a0,v4,a6i,b0,c0,c6],0x102b00003a00003a00003a03be0),
([c7,c8,a0,a6g,c0,c6],0x100000018c000000000),
([c7,a0,d7,d2,e9,c6],0x1000000000000000),
([c7,f3,b0,F9,c0,c6],0x102b00000000000000),
([c7,v4,b0,f5,c0,c6],0x101ae0028900000003a000289003a),
([c7,s4,a0,G6,c0,c6],0x10000002ee0000000002ee),
([c7,a0,v4,b0,c6,g9],0x10000000001ae000002b0),
([c8,g7,k1,i9,b0,c0,c6],0x1000000000000000000000),
([c8,a0,k1,i9,b0,c0,c6],0x100000000000004b00000000),
([c8,c5,g7,i9,n4,c0,c6],0x10004b000000000000000000),
([c7,C3,k1,b0,n4,c0,c6],0x10001ea000000000000000019800),
([c8,k1,b0,n4,c0,c6,d4],0x10000004b000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D5 : List StD := ([
([c8,k1,i9,n4,c0,c6],0x10004b000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
def b21_D4 : List StD := []
theorem b21_I4 : LevelN false b21_T 4 b21_D4 := by intro s h; cases h
theorem b21_C5x0:lv false b21_T b21_t 4 b21_D4 b21_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I5 : LevelN false b21_T 5 b21_D5 := levelStep b21_B b21_W b21_I4 (chunks 24 b21_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C5x0
  ))
theorem b21_C6x0:lv false b21_T b21_t 5 b21_D5 b21_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I6 : LevelN false b21_T 6 b21_D6 := levelStep b21_B b21_W b21_I5 (chunks 24 b21_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C6x0
  ))
theorem b21_C7x0:lv false b21_T b21_t 6 b21_D6 b21_D7 0:=lF (by decide +kernel)
theorem b21_C7x1:lv false b21_T b21_t 6 b21_D6 b21_D7 1:=lF (by decide +kernel)
theorem b21_C7x2:lv false b21_T b21_t 6 b21_D6 b21_D7 2:=lF (by decide +kernel)
theorem b21_C7x3:lv false b21_T b21_t 6 b21_D6 b21_D7 3:=lF (by decide +kernel)
theorem b21_C7x4:lv false b21_T b21_t 6 b21_D6 b21_D7 4:=lF (by decide +kernel)
theorem b21_C7x5:lv false b21_T b21_t 6 b21_D6 b21_D7 5:=lF (by decide +kernel)
theorem b21_C7x6:lv false b21_T b21_t 6 b21_D6 b21_D7 6:=lF (by decide +kernel)
theorem b21_C7x7:lv false b21_T b21_t 6 b21_D6 b21_D7 7:=lF (by decide +kernel)
theorem b21_C7x8:lv false b21_T b21_t 6 b21_D6 b21_D7 8:=lF (by decide +kernel)
theorem b21_C7x9:lv false b21_T b21_t 6 b21_D6 b21_D7 9:=lF (by decide +kernel)
theorem b21_C7x10:lv false b21_T b21_t 6 b21_D6 b21_D7 10:=lF (by decide +kernel)
theorem b21_C7x11:lv false b21_T b21_t 6 b21_D6 b21_D7 11:=lF (by decide +kernel)
theorem b21_C7x12:lv false b21_T b21_t 6 b21_D6 b21_D7 12:=lF (by decide +kernel)
theorem b21_C7x13:lv false b21_T b21_t 6 b21_D6 b21_D7 13:=lF (by decide +kernel)
theorem b21_C7x14:lv false b21_T b21_t 6 b21_D6 b21_D7 14:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I7 : LevelN false b21_T 7 b21_D7 := levelStep b21_B b21_W b21_I6 (chunks 24 b21_D7 15 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C7x0
  · exact b21_C7x1
  · exact b21_C7x2
  · exact b21_C7x3
  · exact b21_C7x4
  · exact b21_C7x5
  · exact b21_C7x6
  · exact b21_C7x7
  · exact b21_C7x8
  · exact b21_C7x9
  · exact b21_C7x10
  · exact b21_C7x11
  · exact b21_C7x12
  · exact b21_C7x13
  · exact b21_C7x14
  ))
theorem b21_C8x0:lv false b21_T b21_t 7 b21_D7 b21_D8 0:=lF (by decide +kernel)
theorem b21_C8x1:lv false b21_T b21_t 7 b21_D7 b21_D8 1:=lF (by decide +kernel)
theorem b21_C8x2:lv false b21_T b21_t 7 b21_D7 b21_D8 2:=lF (by decide +kernel)
theorem b21_C8x3:lv false b21_T b21_t 7 b21_D7 b21_D8 3:=lF (by decide +kernel)
theorem b21_C8x4:lv false b21_T b21_t 7 b21_D7 b21_D8 4:=lF (by decide +kernel)
theorem b21_C8x5:lv false b21_T b21_t 7 b21_D7 b21_D8 5:=lF (by decide +kernel)
theorem b21_C8x6:lv false b21_T b21_t 7 b21_D7 b21_D8 6:=lF (by decide +kernel)
theorem b21_C8x7:lv false b21_T b21_t 7 b21_D7 b21_D8 7:=lF (by decide +kernel)
theorem b21_C8x8:lv false b21_T b21_t 7 b21_D7 b21_D8 8:=lF (by decide +kernel)
theorem b21_C8x9:lv false b21_T b21_t 7 b21_D7 b21_D8 9:=lF (by decide +kernel)
theorem b21_C8x10:lv false b21_T b21_t 7 b21_D7 b21_D8 10:=lF (by decide +kernel)
theorem b21_C8x11:lv false b21_T b21_t 7 b21_D7 b21_D8 11:=lF (by decide +kernel)
theorem b21_C8x12:lv false b21_T b21_t 7 b21_D7 b21_D8 12:=lF (by decide +kernel)
theorem b21_C8x13:lv false b21_T b21_t 7 b21_D7 b21_D8 13:=lF (by decide +kernel)
theorem b21_C8x14:lv false b21_T b21_t 7 b21_D7 b21_D8 14:=lF (by decide +kernel)
theorem b21_C8x15:lv false b21_T b21_t 7 b21_D7 b21_D8 15:=lF (by decide +kernel)
theorem b21_C8x16:lv false b21_T b21_t 7 b21_D7 b21_D8 16:=lF (by decide +kernel)
theorem b21_C8x17:lv false b21_T b21_t 7 b21_D7 b21_D8 17:=lF (by decide +kernel)
theorem b21_C8x18:lv false b21_T b21_t 7 b21_D7 b21_D8 18:=lF (by decide +kernel)
theorem b21_C8x19:lv false b21_T b21_t 7 b21_D7 b21_D8 19:=lF (by decide +kernel)
theorem b21_C8x20:lv false b21_T b21_t 7 b21_D7 b21_D8 20:=lF (by decide +kernel)
theorem b21_C8x21:lv false b21_T b21_t 7 b21_D7 b21_D8 21:=lF (by decide +kernel)
theorem b21_C8x22:lv false b21_T b21_t 7 b21_D7 b21_D8 22:=lF (by decide +kernel)
theorem b21_C8x23:lv false b21_T b21_t 7 b21_D7 b21_D8 23:=lF (by decide +kernel)
theorem b21_C8x24:lv false b21_T b21_t 7 b21_D7 b21_D8 24:=lF (by decide +kernel)
theorem b21_C8x25:lv false b21_T b21_t 7 b21_D7 b21_D8 25:=lF (by decide +kernel)
theorem b21_C8x26:lv false b21_T b21_t 7 b21_D7 b21_D8 26:=lF (by decide +kernel)
theorem b21_C8x27:lv false b21_T b21_t 7 b21_D7 b21_D8 27:=lF (by decide +kernel)
theorem b21_C8x28:lv false b21_T b21_t 7 b21_D7 b21_D8 28:=lF (by decide +kernel)
theorem b21_C8x29:lv false b21_T b21_t 7 b21_D7 b21_D8 29:=lF (by decide +kernel)
theorem b21_C8x30:lv false b21_T b21_t 7 b21_D7 b21_D8 30:=lF (by decide +kernel)
theorem b21_C8x31:lv false b21_T b21_t 7 b21_D7 b21_D8 31:=lF (by decide +kernel)
theorem b21_C8x32:lv false b21_T b21_t 7 b21_D7 b21_D8 32:=lF (by decide +kernel)
theorem b21_C8x33:lv false b21_T b21_t 7 b21_D7 b21_D8 33:=lF (by decide +kernel)
theorem b21_C8x34:lv false b21_T b21_t 7 b21_D7 b21_D8 34:=lF (by decide +kernel)
theorem b21_C8x35:lv false b21_T b21_t 7 b21_D7 b21_D8 35:=lF (by decide +kernel)
theorem b21_C8x36:lv false b21_T b21_t 7 b21_D7 b21_D8 36:=lF (by decide +kernel)
theorem b21_C8x37:lv false b21_T b21_t 7 b21_D7 b21_D8 37:=lF (by decide +kernel)
theorem b21_C8x38:lv false b21_T b21_t 7 b21_D7 b21_D8 38:=lF (by decide +kernel)
theorem b21_C8x39:lv false b21_T b21_t 7 b21_D7 b21_D8 39:=lF (by decide +kernel)
theorem b21_C8x40:lv false b21_T b21_t 7 b21_D7 b21_D8 40:=lF (by decide +kernel)
theorem b21_C8x41:lv false b21_T b21_t 7 b21_D7 b21_D8 41:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I8 : LevelN false b21_T 8 b21_D8 := levelStep b21_B b21_W b21_I7 (chunks 24 b21_D8 42 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C8x0
  · exact b21_C8x1
  · exact b21_C8x2
  · exact b21_C8x3
  · exact b21_C8x4
  · exact b21_C8x5
  · exact b21_C8x6
  · exact b21_C8x7
  · exact b21_C8x8
  · exact b21_C8x9
  · exact b21_C8x10
  · exact b21_C8x11
  · exact b21_C8x12
  · exact b21_C8x13
  · exact b21_C8x14
  · exact b21_C8x15
  · exact b21_C8x16
  · exact b21_C8x17
  · exact b21_C8x18
  · exact b21_C8x19
  · exact b21_C8x20
  · exact b21_C8x21
  · exact b21_C8x22
  · exact b21_C8x23
  · exact b21_C8x24
  · exact b21_C8x25
  · exact b21_C8x26
  · exact b21_C8x27
  · exact b21_C8x28
  · exact b21_C8x29
  · exact b21_C8x30
  · exact b21_C8x31
  · exact b21_C8x32
  · exact b21_C8x33
  · exact b21_C8x34
  · exact b21_C8x35
  · exact b21_C8x36
  · exact b21_C8x37
  · exact b21_C8x38
  · exact b21_C8x39
  · exact b21_C8x40
  · exact b21_C8x41
  ))
theorem b21_C9x0:lv false b21_T b21_t 8 b21_D8 b21_D9 0:=lF (by decide +kernel)
theorem b21_C9x1:lv false b21_T b21_t 8 b21_D8 b21_D9 1:=lF (by decide +kernel)
theorem b21_C9x2:lv false b21_T b21_t 8 b21_D8 b21_D9 2:=lF (by decide +kernel)
theorem b21_C9x3:lv false b21_T b21_t 8 b21_D8 b21_D9 3:=lF (by decide +kernel)
theorem b21_C9x4:lv false b21_T b21_t 8 b21_D8 b21_D9 4:=lF (by decide +kernel)
theorem b21_C9x5:lv false b21_T b21_t 8 b21_D8 b21_D9 5:=lF (by decide +kernel)
theorem b21_C9x6:lv false b21_T b21_t 8 b21_D8 b21_D9 6:=lF (by decide +kernel)
theorem b21_C9x7:lv false b21_T b21_t 8 b21_D8 b21_D9 7:=lF (by decide +kernel)
theorem b21_C9x8:lv false b21_T b21_t 8 b21_D8 b21_D9 8:=lF (by decide +kernel)
theorem b21_C9x9:lv false b21_T b21_t 8 b21_D8 b21_D9 9:=lF (by decide +kernel)
theorem b21_C9x10:lv false b21_T b21_t 8 b21_D8 b21_D9 10:=lF (by decide +kernel)
theorem b21_C9x11:lv false b21_T b21_t 8 b21_D8 b21_D9 11:=lF (by decide +kernel)
theorem b21_C9x12:lv false b21_T b21_t 8 b21_D8 b21_D9 12:=lF (by decide +kernel)
theorem b21_C9x13:lv false b21_T b21_t 8 b21_D8 b21_D9 13:=lF (by decide +kernel)
theorem b21_C9x14:lv false b21_T b21_t 8 b21_D8 b21_D9 14:=lF (by decide +kernel)
theorem b21_C9x15:lv false b21_T b21_t 8 b21_D8 b21_D9 15:=lF (by decide +kernel)
theorem b21_C9x16:lv false b21_T b21_t 8 b21_D8 b21_D9 16:=lF (by decide +kernel)
theorem b21_C9x17:lv false b21_T b21_t 8 b21_D8 b21_D9 17:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I9 : LevelN false b21_T 9 b21_D9 := levelStep b21_B b21_W b21_I8 (chunks 24 b21_D9 18 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C9x0
  · exact b21_C9x1
  · exact b21_C9x2
  · exact b21_C9x3
  · exact b21_C9x4
  · exact b21_C9x5
  · exact b21_C9x6
  · exact b21_C9x7
  · exact b21_C9x8
  · exact b21_C9x9
  · exact b21_C9x10
  · exact b21_C9x11
  · exact b21_C9x12
  · exact b21_C9x13
  · exact b21_C9x14
  · exact b21_C9x15
  · exact b21_C9x16
  · exact b21_C9x17
  ))
theorem b21_C10x0:lv false b21_T b21_t 9 b21_D9 b21_D10 0:=lF (by decide +kernel)
theorem b21_C10x1:lv false b21_T b21_t 9 b21_D9 b21_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I10 : LevelN false b21_T 10 b21_D10 := levelStep b21_B b21_W b21_I9 (chunks 24 b21_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C10x0
  · exact b21_C10x1
  ))
theorem b21_C11x0:lv false b21_T b21_t 10 b21_D10 b21_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I11 : LevelN false b21_T 11 b21_D11 := levelStep b21_B b21_W b21_I10 (chunks 24 b21_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C11x0
  ))
theorem b21_L : LowN false b21_R b21_T 12 := lowSearch b21_B b21_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b21_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b21_T
theorem graph_proper : proper graph := (baseOK_ok b21_B).prop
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
  have b := baseOK_ok b21_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b21_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b21_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282365732516001859645020826979270656 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [15, 5]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [16, 17]⟩]
theorem wfits : FanInTwo ⟨wg, 18⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = ffun x := by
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
  exact excludes b21_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b18_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_109750__k12

theorem PEqualNP.Outside.V_meta_109750__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516001859645020826979270656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516001859645020826979270656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_109750__k12.wg, 18⟩, PEqualNP.Outside.V_meta_109750__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_109750__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_109750__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
