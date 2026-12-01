import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100548__k12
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
def cvr (u : Bool) (s v : Nat) : Nat :=
  bif u then Nat.xor v (Nat.shiftLeft v s) else Nat.xor v (Nat.land v (Nat.shiftLeft v s))
def covr (u : Bool) (s : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.lor (cvr u s v) (covr u s l)
def autoKill (u : Bool) (a b z : Nat) (ka kb : Bool) (q : Nat × Nat) : Bool :=
  !(Nat.beq (Nat.land q.2 (Nat.lor (cvr u q.1 z)
    (Nat.lor (bif ka then cvr u q.1 a else 0) (bif kb then cvr u q.1 b else 0)))) q.2)
def autoOK (T : Nat) (q : Nat × Nat) : Bool :=
  Nat.beq (Nat.land q.2 (Nat.xor T (Nat.land T (Nat.shiftLeft T q.1)))) q.2 && Nat.beq (Nat.mod q.2 (2^q.1)) 0
theorem cvr_bit (u : Bool) (s v x : Nat) (h : s ≤ x) : (cvr u s v).testBit x = !(same u (x,x-s) v) := by
  have e : (Nat.shiftLeft v s).testBit x = v.testBit (x-s) := by
    change (v <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [h]
  cases u
  · change (Nat.xor v (Nat.land v (Nat.shiftLeft v s))).testBit x = _
    rw [tb_xor,tb_land,e]
    simp only [same,cond_false]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
  · change (Nat.xor v (Nat.shiftLeft v s)).testBit x = _
    rw [tb_xor,e]
    simp only [same,cond_true]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
theorem covr_bit (u : Bool) (s x : Nat) (h : s ≤ x) (l : List Nat) (hc : (covr u s l).testBit x = false) :
    l.all (same u (x,x-s)) = true := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change (Nat.lor (cvr u s v) (covr u s l)).testBit x = false at hc
    rw [tb_lor,Bool.or_eq_false_iff,cvr_bit u s v x h] at hc
    simp only [List.all_cons,Bool.and_eq_true]
    exact ⟨by simpa using hc.1,ih hc.2⟩
def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
theorem frc_eq {α : Type} (z : Nat) (k : Nat → α) : frc z k = k z := by cases z <;> rfl
def fL {α : Type} : List Nat → (List Nat → α) → α
  | [],k => k []
  | x::l,k => frc x fun x => fL l fun l => k (x::l)
theorem fL_eq {α : Type} (l : List Nat) (k : List Nat → α) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fL,frc_eq,ih]
def fR (u : Bool) (rest : List Nat) : List (Nat × Nat) → (List (Nat × Nat) → Bool) → Bool
  | [],c => c []
  | q::l,c => frc (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))) fun m =>
      bif Nat.beq m 0 then fR u rest l c else fR u rest l fun L => c ((q.1,m)::L)
def RP (u : Bool) (T : Nat) (rest : List Nat) (q : Nat × Nat) : Prop :=
  ∀ x, q.2.testBit x = true → q.1 ≤ x ∧ T.testBit x = true ∧ T.testBit (x-q.1) = false ∧ rest.all (same u (x,x-q.1)) = true
theorem auto_bits {T s m : Nat} (hT : autoOK T (s,m) = true) (x : Nat) (hx : m.testBit x = true) :
    s ≤ x ∧ T.testBit x = true ∧ T.testBit (x-s) = false := by
  simp only [autoOK,Bool.and_eq_true] at hT
  have hm := Nat.eq_of_beq_eq_true hT.1
  have hz := Nat.eq_of_beq_eq_true hT.2
  have sx : s ≤ x := by
    by_contra! hlt
    have e : (m % 2^s).testBit x = true := by
      rw [Nat.testBit_mod_two_pow]
      simp [hlt,hx]
    have hz' : m % 2^s = 0 := hz
    rw [hz',Nat.zero_testBit] at e
    exact Bool.noConfusion e
  have hb : (Nat.land m (Nat.xor T (Nat.land T (Nat.shiftLeft T s)))).testBit x = true := by rw [hm]; exact hx
  rw [tb_land,tb_xor,tb_land,hx] at hb
  have es : (Nat.shiftLeft T s).testBit x = T.testBit (x-s) := by
    change (T <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [sx]
  rw [es] at hb
  have t1 : T.testBit x = true := by
    cases h1 : T.testBit x
    · rw [h1] at hb; simp at hb
    · rfl
  refine ⟨sx,t1,?_⟩
  cases h2 : T.testBit (x-s)
  · rfl
  · rw [t1,h2] at hb; simp at hb
theorem fR_ok {u : Bool} {T : Nat} {rest : List Nat} {l : List (Nat × Nat)} {c : List (Nat × Nat) → Bool}
    (hl : ∀ q ∈ l, autoOK T q = true) (h : fR u rest l c = true) : ∃ A, c A = true ∧ ∀ q ∈ A, RP u T rest q := by
  induction l generalizing c with
  | nil => exact ⟨[],h,by simp⟩
  | cons q l ih =>
    simp only [fR,frc_eq] at h
    have hl' : ∀ q ∈ l, autoOK T q = true := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    cases hb : Nat.beq (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))) 0
    · rw [hb,cond_false] at h
      obtain ⟨A,h1,h2⟩ := ih hl' h
      refine ⟨_,h1,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · intro x hx
        change (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))).testBit x = true at hx
        rw [tb_xor,tb_land] at hx
        have m1 : q.2.testBit x = true := by
          cases h1 : q.2.testBit x
          · rw [h1] at hx; simp at hx
          · rfl
        have m2 : (covr u q.1 rest).testBit x = false := by
          cases h2 : (covr u q.1 rest).testBit x
          · rfl
          · rw [m1,h2] at hx; simp at hx
        obtain ⟨a1,a2,a3⟩ := auto_bits (s:=q.1) (m:=q.2) (hl q (by simp)) x m1
        exact ⟨a1,a2,a3,covr_bit u q.1 x a1 rest m2⟩
      · exact h2 r hr
    · rw [hb,cond_true] at h
      exact ih hl' h
theorem auto_sound {u T k rest a b o ka kb q} (lt : T < 2^128) (hT : RP u T rest q)
    (h : autoKill u a b (nb o a b) ka kb q = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨s,m⟩ := q
  simp only [autoKill,Bool.not_eq_true'] at h
  have ex : ∃ x, m.testBit x = true ∧ (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0))).testBit x = false := by
    by_contra hne
    push Not at hne
    have eq : Nat.land m (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0))) = m := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [tb_land]
      cases hx : m.testBit x
      · rfl
      · have := hne x hx
        rw [Bool.ne_false_iff] at this
        rw [this]
        rfl
    rw [eq,Nat.beq_refl] at h
    exact Bool.noConfusion h
  obtain ⟨x,hx,hc⟩ := ex
  obtain ⟨sx,t1,t2,r⟩ := hT x hx
  have x1 : x < 128 := by
    by_contra! hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) hge))
    rw [this] at t1
    exact Bool.noConfusion t1
  rw [tb_lor,tb_lor,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at hc
  obtain ⟨c2,c3,c4⟩ := hc
  apply sep_sound (p:=(x,x-s))
  · simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true']
    exact ⟨⟨⟨x1,by omega⟩,t1⟩,t2⟩
  · rw [cvr_bit u s _ x sx] at c2
    simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
    refine ⟨⟨⟨by simpa using c2,?_⟩,?_⟩,r⟩
    · cases ka
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c3
        exact Or.inr (by simpa using c3)
    · cases kb
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c4
        exact Or.inr (by simpa using c4)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (Nat × Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (Nat × Nat) := t.2.2.2
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 296 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 307 then (match t.seps[i-296]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 324 then (match t.kws[i-307]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else next.any (beqL (kidN rest a b z ka kb))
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
  | i::l,c => bif Nat.blt i 296 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 307 then (match t.seps[i-296]? with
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
    cases h1 : Nat.blt i 296
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 307
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-296]? with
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
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  A.any (autoKill u a b z kk.1 kk.2) || y.any (sep2 u a b z kk.1 kk.2) || x.any (cut2 u k a b z kk.1 kk.2) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => fR u rest t.perms fun A => fH u t rest hints fun x y h =>
  (opsOf u).all fun o => frc (nb o a b) fun z =>
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t rest A x y h a b z)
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
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (autoOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (autoOK T) = true := h.2.2.2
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
  obtain ⟨x0,hx0⟩ := allZip_ok hz p hp
  simp only [pairOK,frc_eq,fL_eq] at hx0
  obtain ⟨A,hA,hAP⟩ := fR_ok (T:=T) (fun q hq => List.all_eq_true.mp ht.p q hq) hx0
  obtain ⟨cx,cy,x,hx,hcx,hcy⟩ := fH_ok hA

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
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      exact auto_sound b.lt (hAP q hq) ha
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
      cases h1 : Nat.blt i 296
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 307
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 324
          · rw [h3,cond_false] at hi
            obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
            rw [←kid_fin,beqL_ok e]
            exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-307]? with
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
          cases hg : t.seps[i-296]? with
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
def cvrF (u : Bool) (s v : Nat) : Nat := bi u (Nat.xor v (Nat.shiftLeft v s)) (Nat.xor v (Nat.land v (Nat.shiftLeft v s)))
theorem cvrF_eq : cvrF = cvr := by
  funext u s v
  simp only [cvrF,cvr,bi_eq]
def covrF (u : Bool) (s : Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.lor (cvrF u s v) ih) l
theorem covrF_eq : covrF = covr := by
  funext u s l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.lor (cvrF u s v) (covrF u s l) = Nat.lor (cvr u s v) (covr u s l)
    rw [ih,cvrF_eq]
def autoKillF (u : Bool) (a b z : Nat) (ka kb : Bool) (q : Nat × Nat) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land q.2 (Nat.lor (cvrF u q.1 z)
    (Nat.lor (bi ka (cvrF u q.1 a) 0) (bi kb (cvrF u q.1 b) 0)))) q.2)
theorem autoKillF_eq : autoKillF = autoKill := by
  funext u a b z ka kb q
  simp only [autoKillF,autoKill,bi_eq,cvrF_eq]
  cases Nat.beq (Nat.land q.2 (Nat.lor (cvr u q.1 z)
    (Nat.lor (bif ka then cvr u q.1 a else 0) (bif kb then cvr u q.1 b else 0)))) q.2 <;> rfl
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
def fRF (u : Bool) (rest : List Nat) (l : List (Nat × Nat)) : (List (Nat × Nat) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun c => c [])
    (fun q _ ih c => frc (Nat.xor q.2 (Nat.land q.2 (covrF u q.1 rest))) fun m =>
      bi (Nat.beq m 0) (ih c) (ih fun L => c ((q.1,m)::L))) l
theorem fRF_eq : fRF = fR := by
  funext u rest l c
  induction l generalizing c with
  | nil => rfl
  | cons q l ih =>
    change frc (Nat.xor q.2 (Nat.land q.2 (covrF u q.1 rest))) (fun m =>
      bi (Nat.beq m 0) (fRF u rest l c) (fRF u rest l fun L => c ((q.1,m)::L))) = _
    simp only [fR,frc_eq,bi_eq,covrF_eq,ih]
def fHF (u : Bool) (t : Tabs) (rest : List Nat) (l : List Nat) :
    (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool) (fun c => c [] [] [])
    (fun i _ ih c => bi (Nat.blt i 296)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 307)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 296))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 296)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 307)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 296))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 296 = i - 296 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-296]? <;> rfl
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x ih) l
def hintF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bi (Nat.blt i 324) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => anyF (fun q => bn (Nat.beq q.1 key) (beqL kd q.2)) nk)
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
theorem hintF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (next.map withKey) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 324
  · have g : ¬ i < 324 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 296 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 307 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    unfold hintOK
    rw [h1,h2,h]
    simp only [cond_false,fL_eq,frc_eq,anyF_eq,bn_eq,key_any]
  · unfold hintOK
    rw [h]
    simp only [cond_true]
def kidF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (rest : List Nat) (rl : Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  bo (Nat.blt k (Nat.add (Nat.add rl (Nat.add (bl kk.1) (bl kk.2))) 0))
  (bo (anyF (autoKillF u a b z kk.1 kk.2) A) (bo (anyF (sep2F u a b z kk.1 kk.2) y) (bo (anyF (cut2F u k a b z kk.1 kk.2) x)
  (anyF (hintF u k nk t rest a b z kk.1 kk.2) hints))))
def pairF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => frc rest.length fun rl => fRF u rest t.perms fun A => fHF u t rest hints fun x y h =>
  allF (fun o => frc (nb o a b) fun z =>
    bo (anyF (fun x => Nat.beq x z) s) (bo (Nat.beq z 0) (bo (Nat.beq z full)
      (allF (kidF u k nk t rest rl A x y h a b z) keeps)))) (opsOf u)
theorem kidF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat) (a b z : Nat) :
    kidF u k (next.map withKey) t rest rest.length A x y hints a b z = kidOK u k next t rest A x y hints a b z := by
  funext kk
  have e : hintF u k (next.map withKey) t rest a b z kk.1 kk.2 = hintOK u k next t rest a b z kk.1 kk.2 := by
    funext i
    exact hintF_eq u k next t rest a b z kk.1 kk.2 i
  simp only [kidF,kidOK,bo_eq,anyF_eq,autoKillF_eq,sep2F_eq,cut2F_eq,e,Bool.or_assoc]
theorem pairF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) :
    pairF u k (next.map withKey) t s p hints = pairOK u k next t s p hints := by
  simp only [pairF,pairOK,frc_eq,fL_eq,fRF_eq,fHF_eq,allF_eq,anyF_eq,bo_eq,kidF_eq,mem1,Bool.or_assoc]
def fC {α : Type} : List CutV → (List CutV → α) → α
  | [],k => k []
  | c::l,k => frc c.1 fun d => frc c.2.1 fun L => frc c.2.2.1 fun p => fL c.2.2.2 fun P => fC l fun l => k ((d,L,p,P)::l)
theorem fC_eq {α : Type} (l : List CutV) (k : List CutV → α) : fC l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fC,frc_eq,fL_eq,ih]
def fN {α : Type} : List (List Nat) → (List (Nat × List Nat) → α) → α
  | [],k => k []
  | l::ls,k => fL l fun l => frc (keyOf l) fun q => fN ls fun r => k ((q,l)::r)
theorem fN_eq {α : Type} (l : List (List Nat)) (k : List (Nat × List Nat) → α) : fN l k = k (l.map withKey) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fN,fL_eq,frc_eq,ih,List.map_cons,withKey]
def stF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (nk : List (Nat × List Nat)) (st : StD) : Bool :=
  fL st.1 fun s => asc s && !(mem1 T s) && allZip (pairF u k nk t s) (pairs s) st.2
def levelF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  fC t.cuts fun c => fN next fun nk => allF (stF u T (c,t.2) k nk) D
theorem levelF_ok {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} {D : List StD}
    (h : levelF u T t k next D = true) : levelOK u T t k next D = true := by
  have e : ∀ s : List Nat, pairF u k (next.map withKey) t s = pairOK u k next t s := by
    intro s
    funext p hints
    exact pairF_eq u k next t s p hints
  have e2 : stF u T t k (next.map withKey) = stOK u T t k next := by
    funext st
    simp only [stF,stOK,fL_eq,e]
  simp only [levelF,fC_eq,fN_eq,allF_eq] at h
  change D.all (stF u T t k (next.map withKey)) = true at h
  rw [e2] at h
  exact h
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


def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P d : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P d f y d else frc (nth P (Nat.pred v)) fun h => rdS P d f y (h :: acc)

def w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w5 : Nat := 0xfafafafafafafafafafafafafafafafa
def w6 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w7 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w8 : Nat := 0xffccffccffccffccffccffccffccffcc
def w9 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def wa : Nat := 0xfefefefefefefefefefefefefefefefe
def wb : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def wc : Nat := 0xffeeffeeffeeffeeffeeffeeffeeffee
def wd : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def we : Nat := 0x32323232323232323232323232323232
def wf : Nat := 0xfffafffafffafffafffafffafffafffa
def wg0 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def wh : Nat := 0x33223322332233223322332233223322
def wi : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def wj : Nat := 0x54545454545454545454545454545454
def wk : Nat := 0xfffcfffcfffcfffcfffcfffcfffcfffc
def wl : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def wm : Nat := 0x55445544554455445544554455445544
def wn : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def wo : Nat := 0x55505550555055505550555055505550
def wp : Nat := 0x33303330333033303330333033303330
def wq : Nat := 0xfe00fe00fe00fe00fe00fe00fe00fe
def wr : Nat := 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def ws : Nat := 0x33323332333233323332333233323332
def wt : Nat := 0x55545554555455545554555455545554
def wu : Nat := 0xffff0000ffff0000ffff0000ffff0000
def wv : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def ww : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def wx : Nat := 0x30303030303030303030303030303030
def wy : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def wz : Nat := 0xffffccccffffccccffffccccffffcccc
def wA : Nat := 0xcccc0000cccc0000cccc0000cccc
def wB : Nat := 0x33330000333300003333000033330000
def wC : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def wD : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def wE : Nat := 0xf0f00000f0f00000f0f00000f0f0
def wF : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def wG : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def wH : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def wI : Nat := 0x3f3f00003f3f00003f3f00003f3f0000
def wJ : Nat := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def wK : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def wL : Nat := 0xffccff00ffccff00ffccff00ffccff00
def wM : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def wN : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def wO : Nat := 0xfcfcccccfcfcccccfcfcccccfcfccccc
def wP : Nat := 0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def wQ : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00
def wR : Nat := 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def wS : Nat := 0x33333030333330303333303033333030
def wT : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def wU : Nat := 0xffffffff00000000ffffffff00000000
def wV : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def wW : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def wX : Nat := 0xcccccccc00000000cccccccc
def wY : Nat := 0xf000f000f000f000f000f000f000f000
def wZ : Nat := 0xf000f000f000f000f000f000f000f0
def w10 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w11 : Nat := 0xf0f0f0f000000000f0f0f0f0
def w12 : Nat := 0xff000000ff000000ff000000ff000000
def w13 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w14 : Nat := 0xff000000ff000000ff000000ff00
def w15 : Nat := 0xff000000ff000000ff000000ff0000
def w16 : Nat := 0xff00ff0000000000ff00ff0000000000
def w17 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w18 : Nat := 0xff00ff0000000000ff00ff00
def w19 : Nat := 0xff00ff0000000000ff00ff00000000
def w1a : Nat := 0xffff000000000000ffff000000000000
def w1b : Nat := 0xffffffffffff0000ffffffffffff0000
def w1c : Nat := 0xffff000000000000ffff0000
def w1d : Nat := 0xffff000000000000ffff00000000
def w1e : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w1f : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w1g : Nat := 0x5f5f00005f5f00005f5f00005f5f0000
def w1h : Nat := 0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w1i : Nat := 0x5f5f5f5f000000005f5f5f5f00000000
def w1j : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w1k : Nat := 0xffffcc00ffffcc00ffffcc00ffffcc00
def w1l : Nat := 0x33ff000033ff000033ff000033ff0000
def w1m : Nat := 0xffffffffcc00cc00ffffffffcc00cc00
def w1n : Nat := 0xcc00cc0000000000cc00cc00
def w1o : Nat := 0xff00ff0033003300ff00ff0033003300
def w1p : Nat := 0xfffff000fffff000fffff000fffff000
def w1q : Nat := 0xfffffffff000f000fffffffff000f000
def w1r : Nat := 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w1s : Nat := 0xfffffffff0f00000fffffffff0f00000
def w1t : Nat := 0xffffffff0000f0f0ffffffff0000f0f0
def w1u : Nat := 0xc0c0c0ccccccccc0c0c0c0ccccccccc
def w1v : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def w1w : Nat := 0xffff0000fffff0f0ffff0000fffff0f0
def w1x : Nat := 0xffffffffff000000ffffffffff000000
def w1y : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w1z : Nat := 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w1A : Nat := 0xffffffff0000ff00ffffffff0000ff00
def w1B : Nat := 0xcc00cccccc00cccccc00cccccc00cccc
def w1C : Nat := 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa
def w1D : Nat := 0xcc00cccccccccc00cc00cccccccccc
def w1E : Nat := 0xf000f0f0f0f0f000f000f0f0f0f0f0
def w1F : Nat := 0xffffff00ffff0000ffffff00ffff0000
def w1G : Nat := 0xff0000ffff000000ff0000ffff0000
def w1H : Nat := 0xcccccccccc00cc00cccccccccc00cc00
def w1I : Nat := 0xffff0000ff000000ffff0000ff00
def w1J : Nat := 0xcc00cc00cccccccccc00cc00cccccccc
def w1K : Nat := 0xffff00ffffff0000ffff00ffffff0000
def w1L : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w1M : Nat := 0xcccccccccccc0000cccccccccccc
def w1N : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f0
def w1O : Nat := 0xffffff00ff00ff00ffffff00ff00ff00
def w1P : Nat := 0xff00ff00ff000000ff00ff00ff00
def w1Q : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w1R : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w1S : Nat := 0xf0f0000000000000f0f0
def w1T : Nat := 0xff00ff00ff000000ff00ff00ff000000
def w1U : Nat := 0xff00000000000000ff00
def w1V : Nat := 0xcccc0000cccccccccccc0000cccccccc
def w1W : Nat := 0xffa00000ffa00000ffa00000ffa0
def w1X : Nat := 0xffffffffffffa0a0ffffffffffffa0a0
def w1Y : Nat := 0xffffa0a000000000ffffa0a0
def w1Z : Nat := 0xffffffff5f5f0000ffffffff5f5f0000
def w20 : Nat := 0xffff0000a0a00000ffff0000a0a0
def w21 : Nat := 0xffff5f5fffff0000ffff5f5fffff0000
def w22 : Nat := 0x5f5f5f005f5f5f005f5f5f005f5f5f00
def w23 : Nat := 0xa0ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0
def w24 : Nat := 0x5f5f5f5f5f005f005f5f5f5f5f005f00
def w25 : Nat := 0xa0ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0
def w26 : Nat := 0xffffa0a0a0a0a0a0ffffa0a0a0a0a0a0
def w27 : Nat := 0xa0a0a0a0a0a00000a0a0a0a0a0a00000
def w28 : Nat := 0x5f5f5f5f5f5f00005f5f5f5f5f5f0000
def w29 : Nat := 0xa0a0a0a0ffffa0a0a0a0a0a0ffffa0a0
def w2a : Nat := 0xa0a0ffffa0a0a0a0a0a0ffffa0a0a0a0
def w2b : Nat := 0xffffffffffffcc00ffffffffffffcc00
def w2c : Nat := 0xffffcc0000000000ffffcc00
def w2d : Nat := 0xffffffff33ff0000ffffffff33ff0000
def w2e : Nat := 0xffff0000cc000000ffff0000cc00
def w2f : Nat := 0xf0f0f0f0c000c000f0f0f0f0c000c000
def w2g : Nat := 0x30f030f00000000030f030f0
def w2h : Nat := 0xffff0000cc000000ffff0000cc000000
def w2i : Nat := 0x33ff00000000000033ff0000
def w2j : Nat := 0xccffccffcc00cc00ccffccffcc00cc00
def w2k : Nat := 0x33ff33ff33ff000033ff33ff33ff0000
def w2l : Nat := 0xcc00cc00ffffcc00cc00cc00ffffcc00
def w2m : Nat := 0xfffffffffffff000fffffffffffff000
def w2n : Nat := 0xfffff00000000000fffff000
def w2o : Nat := 0xffff0000f0000000ffff0000f000
def w2p : Nat := 0xfff0fff0fff00000fff0fff0fff0000
def w2q : Nat := 0xf000f000fffff000f000f000fffff000
def w2r : Nat := 0xf0fffff0f00ff000f0fffff0f00ff00
def w2s : Nat := 0xf0ff00fff0f00000f0ff00fff0f00000
def w2t : Nat := 0xffff0f0fff000f00ffff0f0fff000f00
def w2u : Nat := 0xfff0ff0000f0f000fff0ff0000f0f0
def w2v : Nat := 0xcccc0000ccccc0c0cccc0000ccccc0c0
def w2w : Nat := 0xaaaa00aaaaaa0000aaaa00aaaaaa0000
def w2x : Nat := 0xffffffff00000000ffffffff0000
def w2y : Nat := 0x505050505050f0f0505050505050f0f0
def w2z : Nat := 0xaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0a
def w2A : Nat := 0xaaaaaaaaaaaa00aaaaaaaaaaaaaa00aa
def w2B : Nat := 0x5f5f005f5f5f00005f5f005f5f5f0000
def w2C : Nat := 0xffffccffffffcc00ffffccffffffcc00
def w2D : Nat := 0x33ff00ff33ff000033ff00ff33ff0000
def w2E : Nat := 0xffff00ffcc000000ffff00ffcc000000
def w2F : Nat := 0xaaaa22aaaaaa0000aaaa22aaaaaa
def w2G : Nat := 0xf0f030f0f0f00000f0f030f0f0f0
def w2H : Nat := 0xaaaaaaaaaaaa8800aaaaaaaaaaaa8800
def w2I : Nat := 0xf0f0f0f0f0f0c000f0f0f0f0f0f0c000
def w2J : Nat := 0x33ff000033ff30f033ff000033ff30f0
def w2K : Nat := 0xccff0000cc000000ccff0000cc00
def w2L : Nat := 0xeeaaeeaaeeaacc00eeaaeeaaeeaacc00
def w2M : Nat := 0xaaaaffaaaaaaff00aaaaffaaaaaaff00
def w2N : Nat := 0xffff00000000f0f0ffff00000000f0f0
def w2O : Nat := 0xaaaaaaaa00000000aaaaaaaa0000
def w2P : Nat := 0xf0f0f0f000000000f0f0f0f00000
def w2Q : Nat := 0xf0f000000000f0f0f0f000000000f0f0
def w2R : Nat := 0xaaaaaaaaaaaaff00aaaaaaaaaaaaff00
def w2S : Nat := 0x5f5f5f5f5f5ff0f05f5f5f5f5f5ff0f0
def w2T : Nat := 0xa0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a
def w2U : Nat := 0xffffffffffffffff0000000000000000
def w2V : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w2W : Nat := 0xcccccccc00000000cccccccc00000000
def w2X : Nat := 0xffffffffccccccccffffffffcccccccc
def w2Y : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w2Z : Nat := 0xeeeecccceeeecccceeeecccceeeecccc
def w30 : Nat := 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w31 : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def w32 : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w33 : Nat := 0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w34 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w35 : Nat := 0xffffffffcccc0000ffffffffcccc0000
def w36 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w37 : Nat := 0xff00cc00ff00cc00ff00cc00ff00cc00
def w38 : Nat := 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w39 : Nat := 0xffccffccff00ff00ffccffccff00ff00
def w3a : Nat := 0xffffccccffff0000ffffccccffff0000
def w3b : Nat := 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w3c : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w3d : Nat := 0xff00f000ff00f000ff00f000ff00f000
def w3e : Nat := 0xfcfcfcfcccccccccfcfcfcfccccccccc
def w3f : Nat := 0xfff0fff0ff00ff00fff0fff0ff00ff00
def w3g : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w3h : Nat := 0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w3i : Nat := 0xffccccccffccccccffccccccffcccccc
def w3j : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w3k : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w3l : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w3m : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w3n : Nat := 0xf0f0f0f0f000f000f0f0f0f0f000f000
def w3o : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w3p : Nat := 0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0
def w3q : Nat := 0xfaaaf000faaaf000faaaf000faaaf000
def w3r : Nat := 0xfafaf0f0aaaa0000fafaf0f0aaaa0000
def w3s : Nat := 0xffaaff00aaaa0000ffaaff00aaaa0000
def w3t : Nat := 0xcccccc00cccccc00cccccc00cccccc
def w3u : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def w3v : Nat := 0xcccccccccccccccc0000000000000000
def w3w : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def w3x : Nat := 0xff00ff00ff00ff000000000000000000
def w3y : Nat := 0xffffffffffffffffff00ff00ff00ff00
def w3z : Nat := 0xffff0000ffff00000000000000000000
def w3A : Nat := 0xffffffffffffffffffff0000ffff0000
def w3B : Nat := 0xffffffff000000000000000000000000
def w3C : Nat := 0xffffffffffffffffffffffff00000000
def w3D : Nat := 0xffffffffffffffffcc00cc00cc00cc00
def w3E : Nat := 0xffffffffffffffffcccc0000cccc0000
def w3F : Nat := 0xffffffffffffffffcccccccc00000000
def w3G : Nat := 0xffccffccffccffccff00ff00ff00ff00
def w3H : Nat := 0xffffffffccccccccffffffff00000000
def w3I : Nat := 0xf0000000f0000000f0000000f0000000
def w3J : Nat := 0xf000f00000000000f000f00000000000
def w3K : Nat := 0xfffffffffffffffff000f000f000f000
def w3L : Nat := 0xf0f0000000000000f0f0000000000000
def w3M : Nat := 0xfffffffffffffffff0f00000f0f00000
def w3N : Nat := 0xfffffffffffffffff0f0f0f000000000
def w3O : Nat := 0xfff0fff0fff0fff0ff00ff00ff00ff00
def w3P : Nat := 0xfffffffff0f0f0f0ffffffff00000000
def w3Q : Nat := 0xff00000000000000ff00000000000000
def w3R : Nat := 0xffffffffffffffffff000000ff000000
def w3S : Nat := 0xffffff0000000000ffffff0000000000
def w3T : Nat := 0xffffffffffffffffff00ff0000000000
def w3U : Nat := 0xffff0000ff000000ffff0000ff000000
def w3V : Nat := 0xffffffffffffffffffffffffff00ff00
def w3W : Nat := 0xffffff00ffffff00ffff0000ffff0000
def w3X : Nat := 0xffffffffff00ff00ffffffff00000000
def w3Y : Nat := 0xf0f0f0f0f0f0f0f0f000f000f000f000
def w3Z : Nat := 0xffff0000ffff0000ff000000ff000000
def w40 : Nat := 0xffffffff00000000ff00ff0000000000
def w41 : Nat := 0xffffffffffffffffffff000000000000
def w42 : Nat := 0xcccccccccccc0000cccccccccccc0000
def w43 : Nat := 0xffffff00ffffff00ff00ff00ff00ff00
def w44 : Nat := 0xffffffffffff0000ffffffff00000000
def w45 : Nat := 0xcccccccccccccccccccc0000cccc0000
def w46 : Nat := 0xf0f0f0f0f0f0f0f0f0f00000f0f00000
def w47 : Nat := 0xff00ff00ff00ff00ff000000ff000000
def w48 : Nat := 0xffffffff00000000ffff000000000000
def w49 : Nat := 0xffffffffff00ff00ff00ff00ff00ff00
def w4a : Nat := 0xffffffffffff0000ffff0000ffff0000
def w4b : Nat := 0xcccccccccccccccccccccccc00000000
def w4c : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f000000000
def w4d : Nat := 0xff00ff00ff00ff00ff00ff0000000000
def w4e : Nat := 0xffff0000ffff0000ffff000000000000
def w4f : Nat := 0xffffffffffffffffffffffffffff0000
def w4g : Nat := 0xffffffffffffffffffffffffcccc0000
def w4h : Nat := 0xffccff00cccc0000ffccff00cccc0000
def w4i : Nat := 0xffccff0000000000ffccff0000000000
def w4j : Nat := 0xffffffffffccff00ffffffffffccff00
def w4k : Nat := 0xffffffffffffffffffccff00ffccff00
def w4l : Nat := 0xffffffff00000000cccc000000000000
def w4m : Nat := 0xfcccf000fcccf000fcccf000fcccf000
def w4n : Nat := 0xffccff00ffccff00cccc0000cccc0000
def w4o : Nat := 0xffffffffcccc0000cccc0000cccc0000
def w4p : Nat := 0xcccc0000cccc0000cccc000000000000
def w4q : Nat := 0xffccffccccccccccff00ff0000000000
def w4r : Nat := 0xfffffffff0000000fffffffff0000000
def w4s : Nat := 0xfffffffffffffffff0000000f0000000
def w4t : Nat := 0xfffffffffffffffff000f00000000000
def w4u : Nat := 0xfffffffffffffffffffffffff000f000
def w4v : Nat := 0xfffff000f000f000fffff000f000f000
def w4w : Nat := 0xfffff000fffff000f000f000f000f000
def w4x : Nat := 0xfffffffff000f000f000f000f000f000
def w4y : Nat := 0xfffffffffffffffff0f0000000000000
def w4z : Nat := 0xfffff0f0ffff0000f0f0f0f000000000
def w4A : Nat := 0xfffff0f0f0f0f0f0ffff000000000000
def w4B : Nat := 0xffffffffffffffffff00000000000000
def w4C : Nat := 0xffffffffffffffffffffffffff000000
def w4D : Nat := 0xffffffffff000000ff000000ff000000
def w4E : Nat := 0xffffffffffffffffffffff0000000000
def w4F : Nat := 0xffffff00ffffff00ffffff0000000000
def w4G : Nat := 0xffffff00ffff0000ff00ff0000000000
def w4H : Nat := 0xfffffffffffffffff0f0f0f0f000f000
def w4I : Nat := 0xffffffffffffffffffff0000ff000000
def w4J : Nat := 0xffffffffff00ff00ffff0000ff000000
def w4K : Nat := 0xffff0000ff000000ffff000000000000
def w4L : Nat := 0xffffff00ff00ff00ffff000000000000
def w4M : Nat := 0xfffffffff0f0f0f0fffffffff000f000
def w4N : Nat := 0xffffffffffff0000ff00ff00ff000000
def w4O : Nat := 0xffffffffffff0000ffffffffff000000
def w4P : Nat := 0xcccccccccccccccccccc000000000000
def w4Q : Nat := 0xffffffffffffffffff00ff00ff000000
def w4R : Nat := 0xcccccccccccc0000cccccccc00000000
def w4S : Nat := 0xffffffffff00ff00ffffffffff000000
def w4T : Nat := 0xf0f0f0f0f000f000f000f000f000f000
def w4U : Nat := 0xffff0000ff000000ff000000ff000000
def w4V : Nat := 0xcccccccccccccccccccccccccc00cc00
def w4W : Nat := 0xcccccccccccccccccccccccccccc0000
def w4X : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000
def w4Y : Nat := 0xff00ff00ff00ff00ff00ff00ff000000
def w4Z : Nat := 0xffffffff00000000ffccff0000000000
def w50 : Nat := 0xffccff00ffccff00ffccff0000000000
def w51 : Nat := 0xffffffffff00ff00ffccff00ff00ff00
def b0_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b0_R : List Nat := [0, 1, 2]
def b0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],[(1,0x28282828282828282828282828282828),(2,0x48484848484848484848484848484848),(4,0x60606060606060606060606060606060)])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := []
def b0_P : List Nat := []
noncomputable def b0_D3 : List StD := ([
([w0,w1,w2],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D2 : List StD := []
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b0_C3x0 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 16 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_L : LowN true b0_R b0_T 4 := lowSearch b0_B b0_I3 (by decide +kernel)
def b1_T : Nat := 0xfee8fee8fee8fee8fee8fee8fee8fee8
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S1 : SliceN true b1_R b1_T (0x3333,4,[0, 2, 3]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S2 : SliceN true b1_R b1_T (0xf0f,4,[0, 1, 3]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S3 : SliceN true b1_R b1_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0x5555,4,[1, 2, 3]),(0x3333,4,[0, 2, 3]),(0xf0f,4,[0, 1, 3]),(0xff,4,[0, 1, 2])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,b1_S1,b1_S2,b1_S3,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],[(1,0x2280228022802280228022802280228),(2,0x4480448044804480448044804480448),(4,0x10601060106010601060106010601060),(8,0x16001600160016001600160016001600)])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [0,1,2,3,324]
def b1_P : List Nat := []
noncomputable def b1_D6 : List StD := ([
([w0,w1,w2,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D5 : List StD := ([
([w0,w1,w4,w2,w3],0x10000000000),
([w0,w1,w2,w5,w3],0x10000000000),
([w0,w1,w2,w3,w6],0x10000000000),
([w0,w1,w2,w7,w3],0x10000000000),
([w0,w1,w2,w3,w8],0x10000000000),
([w0,w1,w2,w3,w9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D4 : List StD := ([
([w1,w4,w2,w5,w3],0x10000000000),
([w1,w4,w2,w3,w6],0x10000000000),
([w0,w4,w2,w7,w3],0x10000000000),
([w0,w4,w2,w3,w8],0x10000000000),
([w0,w1,w2,wa,w3],0x10000000000),
([wb,w0,w1,w2,w3],0x10000000000),
([w0,w1,w2,w3,wc],0x10000000000),
([wd,w0,w1,w2,w3],0x10000000000),
([w1,w2,w5,w3,w6],0x10000000000),
([w0,w1,w5,w7,w3],0x10000000000),
([we,w0,w1,w2,w3],0x10000000000),
([w0,w1,w5,w3,w9],0x10000000000),
([w0,w1,w2,w3,wf],0x10000000000),
([wg0,w0,w1,w2,w3],0x10000000000),
([w0,w1,w2,w6,w8],0x10000000000),
([wh,w0,w1,w2,w3],0x10000000000),
([w0,w1,w2,w6,w9],0x10000000000),
([wi,w0,w1,w2,w3],0x10000000000),
([wj,w0,w1,w2,w3],0x10000000000),
([w0,w2,w7,w3,w8],0x10000000000),
([w0,w1,w7,w3,w9],0x10000000000),
([w0,w1,w2,w3,wk],0x10000000000),
([wl,w0,w1,w2,w3],0x10000000000),
([wm,w0,w1,w2,w3],0x10000000000),
([w0,w1,w2,w8,w9],0x10000000000),
([wn,w0,w1,w2,w3],0x10000000000),
([wo,w0,w1,w2,w3],0x10000000000),
([wp,w0,w1,w2,w3],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([w4,w5,w7,w3],0x1000000),
([w4,w2,w6,w8],0x1000000),
([wq,w0,w1,w2],0x1000000),
([wr,w0,w1,w3],0x1000000),
([w1,w5,w6,w9],0x1000000),
([ws,w0,w2,w3],0x1000000),
([w0,w7,w8,w9],0x1000000),
([wt,w1,w2,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D2 : List StD := []
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b1_C3x0 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 16 b1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  ))
set_option maxRecDepth 100000 in
theorem b1_C4x0 : levelOK true b1_T b1_t 3 (b1_D3.map Prod.fst) ((b1_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_C4x1 : levelOK true b1_T b1_t 3 (b1_D3.map Prod.fst) ((b1_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 16 b1_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
  · exact b1_C4x1
  ))
set_option maxRecDepth 100000 in
theorem b1_C5x0 : levelOK true b1_T b1_t 4 (b1_D4.map Prod.fst) ((b1_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := levelStep b1_B b1_W b1_I4 (chunks 16 b1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b1_C6x0 : levelOK true b1_T b1_t 5 (b1_D5.map Prod.fst) ((b1_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := levelStep b1_B b1_W b1_I5 (chunks 16 b1_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C6x0
  ))
theorem b1_L : LowN true b1_R b1_T 7 := lowSearch b1_B b1_I6 (by decide +kernel)
def b2_T : Nat := 0xfffcf880fffcf880fffcf880fffcf880
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,2,18)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xaaaaaaaa,7,[1, 2, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],[(1,0x880000008800000088000000880),(2,0xc0880000c0880000c0880000c0880),(4,0x307080003070800030708000307080),(8,0x3007800030078000300780003007800),(16,0x77c0000077c0000077c0000077c0000)])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := [0]
noncomputable def b2_D7 : List StD := ([
([w0,w1,w2,w3,wu],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D6 : List StD := []
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b2_C7x0 : levelOK true b2_T b2_t 6 (b2_D6.map Prod.fst) ((b2_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I7 : LevelN true b2_T 7 b2_D7 := levelStep b2_B b2_W b2_I6 (chunks 16 b2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C7x0
  ))
theorem b2_L : LowN true b2_R b2_T 8 := lowSearch b2_B b2_I7 (by decide +kernel)
def b3_T : Nat := 0xfffceac0fffceac0fffceac0fffceac0
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x550055,4,[1, 2, 4]) := mkSlice (w:=0) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0xaa00aa,4,[1, 2, 4]) := mkSlice (w:=1) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0x550055,4,[1, 2, 4]),(0xaa00aa,4,[1, 2, 4])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[(24,10),(24,12)],[],[(1,0x2a0000002a0000002a0000002a00),(2,0xc40c0000c40c0000c40c0000c40c0),(4,0x3040c0003040c0003040c0003040c0),(8,0x3002a0003002a0003002a0003002a00),(16,0x153c0000153c0000153c0000153c0000)])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,296,297,324]
def b3_P : List Nat := []
noncomputable def b3_D6 : List StD := ([
([w0,w1,w2,w3,wu],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([w0,wv,w1,w2,w3,wu],0x1000000000000000),
([w0,w1,w2,w7,w3,wu],0x1000000000000000),
([ww,w0,w1,w2,w3,wu],0x1000000000000000),
([wx,w0,w1,w2,w3,wu],0x1000000000000000),
([w0,wy,w1,w2,w3,wu],0x1000000000000000),
([w0,w1,w2,w3,wu,wz],0x1000000000000000),
([wA,w0,w1,w2,w3,wu],0x1000000000000000),
([wB,w0,w1,w2,w3,wu],0x1000000000000000),
([w0,w1,wC,w2,w3,wu],0x1000000000000000),
([w0,w1,w2,w3,wu,wD],0x1000000000000000),
([wE,w0,w1,w2,w3,wu],0x1000000000000000),
([wF,w0,w1,w2,w3,wu],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D4 : List StD := ([
([w0,w1,w2,wG,wu],0x10000000000),
([w0,w1,w2,w3,wH],0x10000000000),
([wI,w0,w1,w2,w3],0x10000000000),
([w0,wv,w7,w3,wu],0x10000000000),
([ww,wx,w0,w3,wu],0x10000000000),
([w0,w1,wJ,w3,wu],0x10000000000),
([wK,w0,w1,w3,wu],0x10000000000),
([w0,w1,w2,wL,wu],0x10000000000),
([w0,w1,wM,w3,wu],0x10000000000),
([wN,w0,w1,w3,wu],0x10000000000),
([wA,wB,w0,w2,w3],0x10000000000),
([w0,w2,wO,w3,wu],0x10000000000),
([wP,w0,w2,w3,wu],0x10000000000),
([w0,w1,w2,wQ,wu],0x10000000000),
([w0,wR,w2,w3,wu],0x10000000000),
([wS,w0,w2,w3,wu],0x10000000000),
([wE,wF,w0,w1,w3],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D3 : List StD := ([
([w0,w7,w3,wH],0x1000000),
([wT,w0,w3,wu],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D2 : List StD := []
theorem b3_I2 : LevelN true b3_T 2 b3_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b3_C3x0 : levelOK true b3_T b3_t 2 (b3_D2.map Prod.fst) ((b3_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := levelStep b3_B b3_W b3_I2 (chunks 16 b3_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C3x0
  ))
set_option maxRecDepth 100000 in
theorem b3_C4x0 : levelOK true b3_T b3_t 3 (b3_D3.map Prod.fst) ((b3_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_C4x1 : levelOK true b3_T b3_t 3 (b3_D3.map Prod.fst) ((b3_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 16 b3_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  · exact b3_C4x1
  ))
set_option maxRecDepth 100000 in
theorem b3_C5x0 : levelOK true b3_T b3_t 4 (b3_D4.map Prod.fst) ((b3_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 16 b3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b3_C6x0 : levelOK true b3_T b3_t 5 (b3_D5.map Prod.fst) ((b3_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 16 b3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  ))
theorem b3_L : LowN true b3_R b3_T 7 := lowSearch b3_B b3_I6 (by decide +kernel)
def b4_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b4_R : List Nat := [0, 1, 2, 3]
def b4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b4_B b0_B b0_L (by decide +kernel)
def b4_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],[(1,0x800080008000800080008000800080),(2,0xc800c800c800c800c800c800c800c80),(4,0x30803080308030803080308030803080),(8,0x7c007c007c007c007c007c007c007c00)])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D4 : List StD := ([
([w0,w1,w2,w3],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D3 : List StD := []
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b4_C4x0 : levelOK true b4_T b4_t 3 (b4_D3.map Prod.fst) ((b4_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := levelStep b4_B b4_W b4_I3 (chunks 16 b4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C4x0
  ))
theorem b4_L : LowN true b4_R b4_T 5 := lowSearch b4_B b4_I4 (by decide +kernel)
def b5_T : Nat := 0xffffffa0eca0c000ffffffa0eca0c000
def b5_R : List Nat := [0, 1, 2, 3, 4, 5]
def b5_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,5,37)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xaaaaaaaaaaaaaaaa,8,[1, 3, 2, 4, 5]) := mkSlice (w:=1) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xcccccccccccccccc,8,[0, 2, 4, 5, 3]) := mkSlice (w:=2) b5_B b2_B b2_L (by decide +kernel)
theorem b5_S2 : SliceN true b5_R b5_T (0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]) := mkSlice (w:=4) b5_B b3_B b3_L (by decide +kernel)
theorem b5_S3 : SliceN true b5_R b5_T (0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]) := mkSlice (w:=1) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S4 : SliceN true b5_R b5_T (0x22002200220022,4,[2, 4, 5]) := mkSlice (w:=1) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S5 : SliceN true b5_R b5_T (0xaaaa0000aaaa,5,[1, 2, 3, 5]) := mkSlice (w:=1) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S6 : SliceN true b5_R b5_T (0x404040404040404,4,[3, 4, 5]) := mkSlice (w:=2) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S7 : SliceN true b5_R b5_T (0xcccc0000cccc,5,[0, 2, 5, 3]) := mkSlice (w:=2) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S8 : SliceN true b5_R b5_T (0xcccccccc,5,[0, 2, 4, 3]) := mkSlice (w:=2) b5_B b4_B b4_L (by decide +kernel)
theorem b5_S9 : SliceN true b5_R b5_T (0x30003000300030,4,[0, 4, 5]) := mkSlice (w:=4) b5_B b0_B b0_L (by decide +kernel)
theorem b5_S10 : SliceN true b5_R b5_T (0xff00ff00,5,[0, 2, 4, 1]) := mkSlice (w:=8) b5_B b4_B b4_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[1, 3, 2, 4, 5]),(0xcccccccccccccccc,8,[0, 2, 4, 5, 3]),(0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]),(0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]),(0x22002200220022,4,[2, 4, 5]),(0xaaaa0000aaaa,5,[1, 2, 3, 5]),(0x404040404040404,4,[3, 4, 5]),(0xcccc0000cccc,5,[0, 2, 5, 3]),(0xcccccccc,5,[0, 2, 4, 3]),(0x30003000300030,4,[0, 4, 5]),(0xff00ff00,5,[0, 2, 4, 1])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,b5_S2,b5_S3,b5_S4,b5_S5,b5_S6,b5_S7,b5_S8,b5_S9,b5_S10,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(6,[]),(9,[]),(5,[]),(10,[]),(8,[]),(10,[(0,0,1)]),(3,[]),(2,[]),(7,[]),(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(0,[(2,0,4)]),(0,[(1,1,3)]),(1,[(1,2,4)]),(1,[(3,2,4)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(1,3,4)]),(1,[(1,2,3)]),(2,[(1,2,4)]),(2,[(2,2,4)]),(0,[(3,3,4)]),(2,[(3,2,4)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(2,[(1,1,4)]),(2,[(3,1,4)]),(7,[(0,0,1)]),(1,[(0,0,1),(1,2,3)]),(8,[(0,0,1)]),(10,[(2,0,3)]),(0,[(0,0,1),(1,4,5)]),(1,[(1,3,4)]),(0,[(0,0,1),(1,1,3)]),(0,[(0,0,1),(3,1,4)]),(0,[(0,0,1),(1,3,4)]),(5,[(0,0,2)]),(0,[(2,0,4),(1,3,4)]),(5,[(2,0,3)]),(10,[(0,0,2)]),(0,[(1,1,4),(3,3,5)]),(0,[(3,1,4),(1,3,5)]),(2,[(0,2,4),(1,2,4)]),(1,[(1,2,3),(0,0,5)]),(2,[(1,2,4),(0,1,5)]),(2,[(1,1,4),(3,2,5)]),(2,[(1,2,4),(3,1,5)]),(0,[(1,3,4),(3,2,5)]),(1,[(0,0,1),(1,2,3),(3,5,6)]),(0,[(0,0,1),(1,4,5),(1,3,4)]),(1,[(1,3,4),(1,2,3)]),(1,[(1,3,4),(1,2,5)]),(1,[(1,3,4),(3,2,5)]),(0,[(0,0,1),(3,1,4),(1,3,6)]),(2,[(0,2,4),(1,2,4),(3,5,6)])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[(14,38),(40,25),(14,22),(14,28)],[],[(1,0xa020a00000000000a020a00000),(2,0x4c00c000000000004c00c000),(4,0xa020a0c000000000a020a0c000),(8,0x5f004c00c00000005f004c00c000),(16,0x5f00002ca00000005f00002ca00000),(32,0x135f3fa000000000135f3fa000000000)])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,1,2,3,4,5,6,7,8,9,296,297,324]
def b5_P : List Nat := [42,33,11,22,10,30,49,20,57,299,298,26,28,23,16,34,13,21,47,51,52,56,45,31,25,36,37,38,46,12,14,27,39,40,43,44,18,19,48,50,53,54,55,29,32,35,41,15,17,24]
noncomputable def b5_D9 : List StD := ([
([w0,w1,w2,w3,wu,wU],0x1000000030303030505050505)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D8 : List StD := ([
([wV,w1,w2,w3,wu,wU],0x100000003e003e03e000050),
([w0,wW,w2,w3,wu,wU],0x1000000000300290290029029),
([wX,w0,w2,w3,wu,wU],0x100000003f03f003f030000),
([w0,w1,wY,w2,w3,wu,wU],0x1000000000000000000000),
([wZ,w0,w1,w2,w3,wu,wU],0x10000000000000000000030),
([w0,w1,wC,w2,w3,wu,wU],0x1000000000000000000000),
([wE,w0,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w10,w2,w3,wu,wU],0x10000000000000003000000),
([w11,w0,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2,w12,w3,wu,wU],0x10001b000000000000000000),
([w0,w1,w2,w3,wu,w13,wU],0x10000001b0000003001f000000680),
([w14,w0,w1,w2,w3,wu,wU],0x1000000069000000000000005),
([w15,w0,w1,w2,w3,wu,wU],0x10000000000000000000030),
([w0,w1,w2,w16,w3,wu,wU],0x100000000000000300000500),
([w0,w1,w2,w3,wu,wU,w17],0x100000000000300000004d004d0),
([w18,w0,w1,w2,w3,wu,wU],0x10000000000000000000030),
([w19,w0,w1,w2,w3,wu,wU],0x10000000000004e004e00000030),
([w0,w1,w2,w3,w1a,wu,wU],0x100000000000003000005000),
([w0,w1,w2,w3,wu,wU,w1b],0x10000000404040402a02a002a02a0180180018018018),
([w1c,w0,w1,w2,w3,wu,wU],0x100001e001e000000000000000),
([w1d,w0,w1,w2,w3,wu,wU],0x100000390000000006a00000030)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D7 : List StD := ([
([wV,w1,w2,w3,w1e,wu,wU],0x1000000000000000000000),
([wV,w1,w2,w3,wu,w1f,wU],0x100000001c01c01c01c00000000000),
([w1g,wV,w1,w2,w3,wu,wU],0x10000480048000000000000000),
([wV,w1,w2,w3,wu,wU,w1h],0x100000001d01d01d01d00000000000),
([w1i,wV,w1,w2,w3,wu,wU],0x1000005c0000000000000000),
([wV,wW,w2,w3,wu,wU],0x1000000000000000),
([wX,wV,w2,w3,wu,wU],0x1000000000000000),
([wV,w1,wY,w3,wu,wU],0x1000000000000000),
([wE,wV,w1,w3,wu,wU],0x1000000000000000),
([w11,wV,w1,w3,wu,wU],0x1000000000000000),
([wV,w1,w2,w3,wu,w13,wU],0x1000000000000000000000),
([w15,wV,w1,w2,w3,wu,wU],0x1000000000000000000000),
([wV,w1,w2,w3,wu,wU,w17],0x1000000000000000000000),
([w19,wV,w1,w2,w3,wu,wU],0x1000000000000000000000),
([wV,w1,w2,w3,w1a,wu,wU],0x10000000000000006000000),
([wV,w1,w2,w3,wu,wU,w1b],0x100000004040404003800380438000000),
([w1c,wV,w1,w2,w3,wu,wU],0x100001e001e060060600000000000),
([w1d,wV,w1,w2,w3,wu,wU],0x1000003900000395d00000000000),
([w1j,wW,w2,w3,wu,wU],0x10200000000000000),
([w0,wW,w2,w3,wu,w1k,wU],0x1000001f01f000000000000000),
([w1l,w0,wW,w2,w3,wu,wU],0x1000000000000000000000),
([w0,wW,w2,w3,wu,wU,w1m],0x100000000000000000000028),
([w0,w2,w3,wu,wU,w1m],0x1000035e00000002800280028),
([w1n,w0,w2,w3,wu,wU],0x1000000000000000),
([w0,wW,wC,w2,w3,wu,wU],0x1000000000000000000000),
([wE,w0,wW,w2,w3,wu,wU],0x1000000000000000000000),
([w11,w0,wW,w2,w3,wu,wU],0x1000000000000000000000),
([w0,wW,w2,wu,w13,wU],0x10000000001f00003a03a03a),
([w14,w0,wW,w2,wu,wU],0x1000000000000000),
([w0,wW,w2,w16,wu,wU],0x10000000003000000),
([w19,w0,wW,w2,wu,wU],0x1000000003b03b03b00000),
([w0,wW,w2,w3,wu,wU,w1b],0x100000000000000003c00003c03c),
([w1c,w0,wW,w2,w3,wu,wU],0x10000000000000049049000000),
([w0,w2,w1o,w3,wu,wU],0x1000000000000000),
([wX,w0,wC,w2,w3,wu,wU],0x1000000000000000000000),
([wX,wE,w0,w2,w3,wu,wU],0x1000000000000000000000),
([wX,w11,w0,w2,w3,wu,wU],0x1000000000000000000000),
([wX,w0,w2,w3,wu,wU,w1b],0x1000000000004a00004a000000),
([wX,w1c,w0,w2,w3,wu,wU],0x100000000005f00000000000),
([w0,w1,w2,w3,wu,w1p,wU],0x1000000000000000000000),
([w0,w1,w2,w3,wu,wU,w1q],0x1000000000000000000000),
([w0,w1,wY,w2,w3,wu,wU,w1b],0x10000000000000000000000000000),
([w1c,w0,w1,wY,w2,w3,wu,wU],0x10000000000000000000000000000),
([w0,w1r,w2,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,wu,wU,w1s],0x1000000000000000000000),
([w0,w1,wC,w2,w3,wu,wU,w17],0x10000000000000000000000000000),
([w19,w0,w1,wC,w2,w3,wu,wU],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w1t],0x1000000000000000000000),
([wE,w0,w1,w2,w3,wu,w13,wU],0x10000000000000000000000000000),
([wE,w0,w1,w2,w3,wu,wU,w17],0x10000000000000000000000000000),
([wE,w19,w0,w1,w2,w3,wu,wU],0x10000000000000000000000000000),
([wE,w0,w1,w2,w3,wu,wU,w1b],0x10000000000000000000000000000),
([wE,w1d,w0,w1,w2,w3,wu,wU],0x10000000000000000000000000000),
([w1u,w0,w2,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,wu,w1v,wU],0x1000000000000000000000),
([w0,w1,w2,w3,wu,w1w,wU],0x1000000000000000000000),
([w11,w0,w1,w2,w3,wu,wU,w1b],0x10000000000000000000000000000),
([w11,w1c,w0,w1,w2,w3,wu,wU],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w1x],0x1000000000000000000000),
([w0,w1y,w2,w3,wu,wU],0x1000000000000000),
([w1z,w1,w2,w3,wu,wU],0x10100000000000000),
([w0,w1,w2,w3,wu,wU,w1A],0x1000000000000000000000),
([w14,w15,w0,w1,w2,wU],0x10000000000000001b),
([w14,w0,w1,w2,wu,wU,w17],0x1000000000000000000000),
([w14,w0,w1,w2,w3,wu,wU,w1b],0x10000000000000000000000000000),
([w0,w1B,w2,w3,wu,wU],0x1000000000000000),
([w1C,w1,w2,w3,wu,wU],0x1000000000000000),
([w1D,w0,w2,w3,wu,wU],0x1000000000000000),
([w1E,w0,w1,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,wu,w1F,wU],0x1000000000000000000000),
([w0,w1,w2,w3,w1F,wU],0x1000000000000000),
([w1G,w0,w1,w2,w3,wU],0x1000000000000000),
([w0,w1H,w2,w3,wu,wU],0x1000000000000000),
([w1I,w0,w1,w2,w3,wu,wU],0x10000000000004b004b0000000),
([w18,w19,w0,w1,w2,wu],0x1000000000000000),
([w0,w1J,w2,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,wu,w1K,wU],0x1000000000000000004c0004c0),
([w1L,w1,w2,w3,wu,wU],0x1000000000000000),
([w1M,w0,w2,w3,wu,wU],0x1000000000000000),
([w1N,w0,w1,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,wu,w1O,wU],0x1000000000000000),
([w1P,w0,w1,w2,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,w1a,w1b],0x100002f00000000000),
([w1Q,w1,w2,w3,wu,wU,w1b],0x1001010100102b00003d03d003d0000000),
([w1Q,w1,w2,w3,wu,wU],0x101810101000000000000),
([w0,w1,w1R,w2,w3,wu,wU,w1b],0x100000004000000000000000000000),
([w1S,w0,w1,w2,w3,wu,wU,w1b],0x100000004000000000000000000000),
([w0,w1,w2,w1T,w3,wu,wU,w1b],0x10000000000000000000000000000),
([w1U,w0,w1,w2,w3,wu,wU,w1b],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w1b],0x1000000000000000000000),
([w1c,w1d,w0,w1,w2,w3],0x1000000000000000),
([w0,w1V,w2,w3,wu,wU],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D6 : List StD := ([
([w1g,w1,w2,w3,w1e,wu,wU],0x1000000000000000000000),
([wV,wW,w2,w1e,wu,wU],0x1000000000000000),
([w1W,wV,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w1,w2,w3,wu,w1f,wU,w1h],0x1000000000000000000000),
([wV,wW,w2,w3,wu,w1f,wU],0x1000000000000000000000),
([wX,wV,w2,w3,wu,w1f,wU],0x1000000000000000000000),
([wV,w1,w2,w3,w1f,wU,w1b],0x1000000000000000000000),
([w1c,wV,w1,w2,w3,w1f,wU],0x1000000000000000000000),
([wV,w1,w2,w3,wu,wU,w1X],0x1000000000000000000000),
([w1Y,wV,w1,w2,w3,wu,wU],0x1000000000000000000000),
([wV,w1,w2,w3,wu,wU,w1Z],0x1000000000000000000000),
([w1g,w1i,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w1g,wV,wW,w2,w3,wu,wU],0x1000000000000000000000),
([wX,w1g,wV,w2,w3,wu,wU],0x1000000000000000000000),
([w1g,wV,w1,w2,w3,wU,w1b],0x1000000000000000000000),
([wV,wW,w2,w3,wu,wU,w1h],0x1000000000000000000000),
([wX,wV,w2,w3,wu,wU,w1h],0x1000000000000000000000),
([wV,w1,w2,w3,wu,w1h,w1b],0x1000000000000000000000),
([w1d,wV,w1,w2,w3,wu,w1h],0x1000000000000000000000),
([w20,wV,w1,w2,w3,wu,wU],0x1000004f0000000000000000),
([wV,w1,w2,w3,wu,w21,wU],0x1000000000000000000000),
([w1i,wV,w1,w2,w3,wu,w1b],0x1000000000000000000000),
([wV,w2,w3,wu,wU,w1m],0x1000000000000000),
([wE,wV,wW,w3,wu,wU],0x1000000000000000),
([w11,wV,wW,w3,wu,wU],0x1000000000000000),
([wV,wW,w2,wu,w13,wU],0x1000000000000000),
([w19,wV,wW,w2,wu,wU],0x1000000000000000),
([wV,wW,w2,w3,wu,wU,w1b],0x1000000000000000000000),
([w1c,wV,wW,w2,w3,wu,wU],0x1000000000000000000000),
([wX,wE,wV,w3,wu,wU],0x1000000000000000),
([wX,w11,wV,w3,wu,wU],0x1000000000000000),
([wX,wV,w2,w3,wu,wU,w1b],0x1000000000000000000000),
([wX,w1c,wV,w2,w3,wu,wU],0x1000000000000000000000),
([wV,w1,w3,wu,w1p,wU],0x1000000000000000),
([wV,w1,w3,wu,wU,w1q],0x1000000000000000),
([wV,w1,wY,w3,wu,wU,w1b],0x1000000000000000000000),
([w1c,wV,w1,wY,w3,wu,wU],0x1000000000000000000000),
([wV,w1,w3,wu,wU,w1t],0x1000000000000000),
([wE,wV,w1,w3,wu,w13,wU],0x1000000000000000000000),
([wE,wV,w1,w3,wu,wU,w17],0x1000000000000000000000),
([wE,w19,wV,w1,w3,wu,wU],0x1000000000000000000000),
([wE,wV,w1,w3,wu,wU,w1b],0x1000000000000000000000),
([wE,w1d,wV,w1,w3,wu,wU],0x1000000000000000000000),
([wV,w1,w3,wu,w1w,wU],0x1000000000000000),
([w11,wV,w1,w3,wu,wU,w1b],0x1000000000000000000000),
([w11,w1c,wV,w1,w3,wu,wU],0x1000000000000000000000),
([w22,wV,w1,w2,w3,wu,wU],0x1000000000000000000000),
([wV,w23,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w24,wV,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w1I,wV,w1,w2,w3,wu,wU],0x1000000000000000000000),
([wV,w25,w1,w2,w3,wu,wU],0x1000000000000000000000),
([wV,w1,w2,w3,wu,w1K,wU],0x1000000000000000000000),
([wV,w1,w2,w3,wu,w26,wU],0x1000000000000000000000),
([w1,w2,w3,wu,w26,wU],0x10000000000000006),
([wV,w1,w2,wu,w1O,wU],0x10000000000600000),
([w27,w1,w2,w3,wu,wU,w1b],0x100000002b00000000000000),
([w28,wV,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w28,w1,w2,w3,wu,wU,w1b],0x10000000700000000000000),
([w28,w1,w2,w3,wu,wU],0x100007070702c002c072c00007580),
([w1S,wV,w1,w3,wu,wU,w1b],0x1000000000000000000000),
([wV,w29,w1,w2,w3,wu,wU],0x1000000000000000000000),
([wV,w1,w2,w3,wu,wU,w1b],0x1000000000000000000000),
([w1c,w1d,wV,w1,w2,w3],0x10006000000000000),
([wV,w2a,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w1j,w2,w3,wu,wU,w1m],0x10002020202000000000),
([w1j,wW,w2,wu,w13,wU],0x10202000002020000000),
([w19,w1j,wW,w2,wu,wU],0x1000020000000020020),
([w1j,wW,w2,w3,wu,wU,w1b],0x1000202002000000000000000),
([w1c,w1j,wW,w2,w3,wu,wU],0x1020020000000000000002000),
([w0,w2,w3,wu,w1k,wU,w1m],0x1000000000000000000000),
([w19,w0,wW,w2,wu,w1k,wU],0x1000000000000000000000),
([w0,wW,w2,w3,w1k,wU,w1b],0x1000000000000000000000),
([w1c,w0,wW,w2,w3,w1k,wU],0x1000000000000000000000),
([w0,wW,w2,w3,wu,wU,w2b],0x1000000000000000000000),
([w2c,w0,wW,w2,w3,wu,wU],0x1000000000000000000000),
([w0,wW,w2,w3,wu,wU,w2d],0x1000000000000000000000),
([w1l,w0,w2,w3,wu,wU,w1m],0x1000000000000000000000),
([w19,w1l,w0,wW,w2,wu,wU],0x1000000000000000000000),
([w1l,w0,wW,w2,w3,wU,w1b],0x1000000000000000000000),
([w0,wW,w2,w3,wu,w1m,w1b],0x10000000000000000000002d),
([w2e,w0,wW,w2,w3,wu,wU],0x1000000000000000000000),
([w0,wC,w2,w3,wu,wU,w1m],0x1000000000000000000000),
([wE,w0,w2,w3,wu,wU,w1m],0x1000000000000000000000),
([w0,w2f,w2,w3,wu,wU,w1m],0x1000000000000000000000),
([w2g,w0,w2,w3,wu,wU,w1m],0x1000000000000000000000),
([w14,w0,w2,wu,wU,w1m],0x1000000000000000),
([w0,w2,w3,wu,w1m,w1b],0x100000590000002d00002d),
([w0,w2,w3,w2h,wu,wU,w1m],0x1001a0000000000000000000),
([w0,w2,w3,wu,wU,w1m,w2b],0x1000001a0005a0000000000000),
([w2i,w0,w2,w3,wu,wU,w1m],0x1000000000000000000000),
([w2e,w0,w2,w3,wu,wU,w1m],0x100005b00000000000000000),
([w0,wW,w2,w3,wu,wU,w1s],0x1000000000000000000000),
([w19,w0,wW,wC,w2,wu,wU],0x1000000000000000000000),
([w0,wW,w2,w3,wu,wU,w1t],0x1000000000000000000000),
([wE,w0,wW,w2,wu,w13,wU],0x1000000000000000000000),
([wE,w19,w0,wW,w2,wu,wU],0x1000000000000000000000),
([w0,wW,w2,w3,wu,w1w,wU],0x1000000000000000000000),
([w14,w0,wW,w2,wu,wU,w1b],0x1000000000000000000000),
([w0,wW,w2,wu,w1F,wU],0x1000000000000000),
([w0,wW,w2,w1F,wU],0x10000000000),
([w0,wW,w2j,w2,wu,wU],0x1000000000000000),
([w0,wW,w2,wu,w1K,wU],0x10000000000002e002e02e),
([w1Q,wW,w2,w3,wu,wU,w1b],0x1000101001000000000000000),
([w1Q,wW,w2,w3,wu,wU],0x1001010000100000000),
([w2k,w0,wW,w2,w3,wu,wU],0x1000000000000000000000),
([w0,wW,w2,w1T,wu,wU,w1b],0x1000000000000000000000),
([w0,wW,w2l,w2,w3,wu,wU],0x1000000000000000000000),
([wX,w0,w2,w3,wu,wU,w1s],0x1000000000000000000000),
([wX,w0,w2,w3,wu,wU,w1t],0x1000000000000000000000),
([wX,w0,w2,w3,wu,w1w,wU],0x1000000000000000000000),
([wX,w1Q,w2,w3,wu,wU,w1b],0x10001000000000000000000),
([wX,w1Q,w2,w3,wu,wU],0x10000000000000100),
([w0,w1,w2,w3,w1p,wU,w1b],0x1000000000000000000000),
([w1c,w0,w1,w2,w3,w1p,wU],0x1000000000000000000000),
([w0,w1,w2,w3,wu,wU,w2m],0x1000000000000000000000),
([w2n,w0,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w2o,w0,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w2p,w0,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2q,w2,w3,wu,wU],0x1000000000000000000000),
([w2r,w0,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w1I,w0,w1,wC,w2,w3,wU],0x1000000000000000000000),
([w0,w1,w2,w2s,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2,w3,wu,w1t,w1b],0x1000000000000000000000),
([w1d,w0,w1,w2,w3,wu,w1t],0x1000000000000000000000),
([w0,w1,w2,w3,wu,w2t,wU],0x1000000000000000000000),
([wE,w1I,w0,w1,w2,w3,wU],0x1000000000000000000000),
([w2u,w0,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w0,w2v,w2,w3,wu,w1w,wU],0x1000000000000000000000),
([w0,w1,w2,w3,w1w,wU,w1b],0x1000000000000000000000),
([w1c,w0,w1,w2,w3,w1w,wU],0x1000000000000000000000),
([w1z,w1,w2,w3,wu,wU,w1b],0x1000000000000000000000),
([w0,w1,w2,w3,wu,w1A,w1b],0x1000000000000000000000),
([w14,w1Q,w1,w2,w3,wu,wU],0x1000000000000000000000),
([w2w,w1,w2,w3,wu,w1K,wU],0x1000000000000000000000),
([w1Q,w1,w2,w3,w1a,w1b],0x100100000001000000),
([w0,w1,w1R,w2,w3,w1a,w1b],0x100002f00000000000000000),
([w1S,w0,w1,w2,w3,w1a,w1b],0x100002f00000000000000000),
([w2x,w0,w1,w2,w3,w1b],0x100190000000000000),
([w2x,w0,w1,w2,w3],0x1000000001900),
([w2y,w1,w2,w3,wu,wU,w1b],0x100000002b00000000000000),
([w1Q,w1,w2,w1T,w3,wu,wU],0x101001b0010000000000000000),
([w1U,w1Q,w1,w2,w3,wu,wU],0x10100000000000000000000),
([w2z,w1,w2,w3,wu,wU,w1b],0x1000000000000000000000),
([w2A,w1,w2,w3,wu,wU,w1b],0x10001000000000000000000),
([w1Q,w1,w2,w3,wu,wU,w1b],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D5 : List StD := ([
([w1g,wW,w2,w1e,wu,wU],0x1000000000000000),
([w1W,w1g,w1,w2,w3,wU],0x1000000000000000),
([w1W,wV,wW,w2,wu,wU],0x1000000000000000),
([w1,w2,w3,w1f,w1h,w1b],0x1000000000000000),
([w28,w1,w2,w3,wu,wU],0x1000000000000000),
([w1i,w1,w2,w3,wu,w1Z],0x1000000000000000),
([w1g,w1,w2,w3,w21,wU],0x1000000000000000),
([w1g,w1i,w1,w2,w3,w1b],0x1000000000000000),
([wV,w2,w3,wu,w1h,w1m],0x1000000000000000),
([wE,wV,w3,wu,wU,w1m],0x1000000000000000),
([wV,w2f,w3,wu,wU,w1m],0x1000000000000000),
([wV,w2,w3,wu,w1m,w1b],0x1000000000000000),
([wV,wW,w3,wu,wU,w1t],0x1000000000000000),
([wE,wV,wW,wu,w13,wU],0x1000000000000000),
([wE,w19,wV,wW,wu,wU],0x1000000000000000),
([wV,wW,w3,wu,w1w,wU],0x1000000000000000),
([w22,wV,wW,w2,wu,wU],0x1000000000000000),
([wV,w25,wW,w2,wu,wU],0x1000000000000000),
([wV,wW,w2,wu,w1K,wU],0x1000000000000000),
([w28,wW,w2,w3,wu,wU],0x1000000000000000),
([wX,wV,w3,wu,wU,w1t],0x1000000000000000),
([wX,wV,w3,wu,w1w,wU],0x1000000000000000),
([wX,w28,w2,w3,wu,wU],0x1000000000000000),
([wV,w1,w3,w1p,wU,w1b],0x1000000000000000),
([w1c,wV,w1,w3,w1p,wU],0x1000000000000000),
([wV,w1,w3,wu,wU,w2m],0x1000000000000000),
([w2n,wV,w1,w3,wu,wU],0x1000000000000000),
([w2o,wV,w1,w3,wu,wU],0x1000000000000000),
([w28,w1,wY,w3,wu,wU],0x1000000000000000),
([wV,w1,w2q,w3,wu,wU],0x1000000000000000),
([wV,w1,w3,wu,w1t,w1b],0x1000000000000000),
([w1d,wV,w1,w3,wu,w1t],0x1000000000000000),
([wV,w1,w3,wu,w2t,wU],0x1000000000000000),
([wE,w1I,wV,w1,w3,wU],0x1000000000000000),
([w2u,wV,w1,w3,wu,wU],0x1000000000000000),
([wE,w28,w1,w3,wu,wU],0x1000000000000000),
([wV,w2v,w3,wu,w1w,wU],0x1000000000000000),
([wV,w1,w3,w1w,wU,w1b],0x1000000000000000),
([w1c,wV,w1,w3,w1w,wU],0x1000000000000000),
([w11,w28,w1,w3,wu,wU],0x1000000000000000),
([w2B,w1,w2,w3,wu,wU],0x1000000000000000),
([w1S,w28,w1,w3,wu,wU],0x1000000000000000),
([w1j,w2,w3,wu,w1m,w1b],0x10000002000000000),
([w1j,wW,w2,wu,w1K,wU],0x1000000000000000),
([w0,w2,w3,w1k,w1m,w1b],0x1000000000000000),
([w2c,w0,w2,w3,wu,w1m],0x1000000000000000),
([w0,w2j,w2,wu,w1k,wU],0x1000000000000000),
([w0,wW,w2,w1K,w1k,wU],0x1000000000000000),
([w0,wW,w2,wu,w2C,wU],0x1000000000000000),
([w0,w2,w3,wu,w2d,w1m],0x1000000000000000),
([w1l,w0,w2,w3,w1m,w1b],0x1000000000000000),
([w2e,w1l,w0,w2,w3,wU],0x1000000000000000),
([w2D,w0,wW,w2,wu,wU],0x1000000000000000),
([w1l,w0,wW,w2,w1K,wU],0x1000000000000000),
([w0,w2,w3,wu,w1m,w1s],0x1000000000000000),
([w0,w2,w3,wu,w1t,w1m],0x1000000000000000),
([w0,w2,wu,w2E,wU,w1m],0x1000000000000000),
([w14,w0,w2,wu,w1m,w1b],0x1000000000000000),
([w1Q,w2,w3,wu,w1m,w1b],0x10000001000000000),
([w0,w2,w1T,wu,w1m,w1b],0x1000000000000000),
([w0,w2,w3,w2h,w1m,w1b],0x1000000000000000),
([w2e,w0,w2,w3,w1m,w1b],0x1000000000000000),
([w2F,w2,w3,wu,wU,w1m],0x1000000000000000),
([w2G,w0,w3,wu,wU,w1m],0x1000000000000000),
([w2H,w2,w3,wu,wU,w1m],0x1000000000000000),
([w0,w2I,w3,wu,wU,w1m],0x1001a0000000000000),
([w2i,w2e,w0,w2,w3,wU],0x10000000000000001a),
([w0,wW,w2,w2s,wu,wU],0x1000000000000000),
([w2J,w0,w2,w3,wu,wU],0x1000000000000000),
([w14,w1Q,wW,w2,wu,wU],0x1000000000000000),
([w2K,w0,wW,w2,wu,wU],0x1000000000000000),
([w2w,wW,w2,wu,w1K,wU],0x1000000000000000),
([w1Q,wW,w2,w1T,wu,wU],0x101001000000000000),
([wW,w2L,w2,w3,wu,wU],0x1000000000000000),
([w2M,w1,w2,w3,wu,wU],0x1000000000000000),
([w2x,w1Q,w1,w2,w3,w1b],0x1000000000000000),
([w2x,w1Q,w1,w2,w3],0x100100000000),
([w2x,w0,w1,w1R,w2,w3],0x1000000000000000),
([w2z,w1,w2,w3,w1a,w1b],0x1000000000000000),
([w0,w1,w2,w3,w2N,w1b],0x100001900000000000),
([w1S,w2x,w0,w1,w2,w3],0x1000000000000000),
([w2O,w2x,w1,w2,w3,w1b],0x1000000000000000),
([w2O,w2x,w1,w2,w3],0x100100000000),
([w2P,w2x,w0,w1,w2,w3],0x100000000190000000),
([w2x,w0,w1,w2Q,w2,w3],0x100000000000019000),
([w2R,w1,w2,w3,wu,wU],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([w1W,w1g,wW,w2,wU],0x10000000000),
([wV,w3,wu,w1t,w1m],0x10000000000),
([w28,w2,w3,wu,w1m],0x10000000000),
([w2B,wW,w2,wu,wU],0x10000000000),
([w2S,w1,w3,wu,wU],0x10000000000),
([w2x,w2z,w1,w2,w3],0x10000000000),
([w2x,w2T,w1,w2,w3],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b5_C4x0 : levelOK true b5_T b5_t 3 (b5_D3.map Prod.fst) ((b5_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 16 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
set_option maxRecDepth 100000 in
theorem b5_C5x0 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C5x1 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C5x2 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C5x3 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C5x4 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C5x5 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 16 b5_D5 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  · exact b5_C5x1
  · exact b5_C5x2
  · exact b5_C5x3
  · exact b5_C5x4
  · exact b5_C5x5
  ))
set_option maxRecDepth 100000 in
theorem b5_C6x0 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C6x1 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C6x2 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C6x3 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C6x4 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C6x5 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C6x6 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C6x7 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C6x8 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C6x9 : levelOK true b5_T b5_t 5 (b5_D5.map Prod.fst) ((b5_D6.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 16 b5_D6 10 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  · exact b5_C6x1
  · exact b5_C6x2
  · exact b5_C6x3
  · exact b5_C6x4
  · exact b5_C6x5
  · exact b5_C6x6
  · exact b5_C6x7
  · exact b5_C6x8
  · exact b5_C6x9
  ))
set_option maxRecDepth 100000 in
theorem b5_C7x0 : levelOK true b5_T b5_t 6 (b5_D6.map Prod.fst) ((b5_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C7x1 : levelOK true b5_T b5_t 6 (b5_D6.map Prod.fst) ((b5_D7.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C7x2 : levelOK true b5_T b5_t 6 (b5_D6.map Prod.fst) ((b5_D7.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C7x3 : levelOK true b5_T b5_t 6 (b5_D6.map Prod.fst) ((b5_D7.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C7x4 : levelOK true b5_T b5_t 6 (b5_D6.map Prod.fst) ((b5_D7.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C7x5 : levelOK true b5_T b5_t 6 (b5_D6.map Prod.fst) ((b5_D7.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I7 : LevelN true b5_T 7 b5_D7 := levelStep b5_B b5_W b5_I6 (chunks 16 b5_D7 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C7x0
  · exact b5_C7x1
  · exact b5_C7x2
  · exact b5_C7x3
  · exact b5_C7x4
  · exact b5_C7x5
  ))
set_option maxRecDepth 100000 in
theorem b5_C8x0 : levelOK true b5_T b5_t 7 (b5_D7.map Prod.fst) ((b5_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C8x1 : levelOK true b5_T b5_t 7 (b5_D7.map Prod.fst) ((b5_D8.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I8 : LevelN true b5_T 8 b5_D8 := levelStep b5_B b5_W b5_I7 (chunks 16 b5_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C8x0
  · exact b5_C8x1
  ))
set_option maxRecDepth 100000 in
theorem b5_C9x0 : levelOK true b5_T b5_t 8 (b5_D8.map Prod.fst) ((b5_D9.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I9 : LevelN true b5_T 9 b5_D9 := levelStep b5_B b5_W b5_I8 (chunks 16 b5_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C9x0
  ))
theorem b5_L : LowN true b5_R b5_T 10 := lowSearch b5_B b5_I9 (by decide +kernel)
def b6_T : Nat := 0xffffffffffecff00fcecf000f0a00000
def b6_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b6_E : List (Nat × Nat × Nat) := [(0,20,21),(1,48,50),(2,17,21),(3,20,28),(4,5,21),(5,12,44),(6,8,72)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0x55555555555555555555555555555555,10,[1, 2, 4, 3, 5, 6]) := mkSlice (w:=0) b6_B b5_B b5_L (by decide +kernel)
def b6_Z : List SliceD := [(0x55555555555555555555555555555555,10,[1, 2, 4, 3, 5, 6])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],[(1,0x2000000020000000a00000),(2,0x4c00000c4c000000000000),(4,0x2000003020f000f0a00000),(8,0x1300ff001000f00050000000),(16,0xec00000cec0000f0a00000),(32,0x1300ff000000000c4cf00000000000),(64,0x3130fff0f4cff000000000000000000)])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D10 : List StD := ([
([w0,w1,w2,w3,wu,wU,w2U],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D9 : List StD := []
theorem b6_I9 : LevelN true b6_T 9 b6_D9 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b6_C10x0 : levelOK true b6_T b6_t 9 (b6_D9.map Prod.fst) ((b6_D10.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I10 : LevelN true b6_T 10 b6_D10 := levelStep b6_B b6_W b6_I9 (chunks 16 b6_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C10x0
  ))
theorem b6_L : LowN true b6_R b6_T 11 := lowSearch b6_B b6_I10 (by decide +kernel)
def b7_T : Nat := 0xfffafc80fffafc80fffafc80fffafc80
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,1,17)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN false b7_R b7_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b7_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b7_S1 : SliceN false b7_R b7_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b7_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b7_S2 : SliceN false b7_R b7_T (0xcc00cc,4,[0, 2, 4]) := mkSlice (w:=2) b7_B b0_B (lower_down b0_L) (by decide +kernel)
def b7_Z : List SliceD := [(0x11111111,4,[2, 3, 4]),(0xaaaa,4,[1, 2, 3]),(0xcc00cc,4,[0, 2, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN false b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,b7_S1,b7_S2,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut false b7_Z),[],[(17,6,18,7,5,20),(10,5,9,7,6,12),(17,6,18,7,3,20),(24,3,18,10,9,17)],[(1,0xa0080000a0080000a0080000a0080),(2,0xc8000000c8000000c8000000c80),(4,0x503080005030800050308000503080),(8,0x5007c0005007c0005007c0005007c00),(16,0x37a0000037a0000037a0000037a0000)])
theorem b7_W : TabsP false b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := [0,1,2,307,308,309,310,324]
def b7_P : List Nat := []
noncomputable def b7_D7 : List StD := ([
([w0,w1,w2,w3,wu],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D6 : List StD := ([
([w1,w2,w3,w6,wu],0x10000000000),
([w0,w2,w3,wu,wz],0x10000000000),
([w0,w1,w2,w3,w9,wu],0x1000000000000000),
([w0,w1,w2,w3,wu,wD],0x1000000000000000),
([w0,w1,w2,w3,wu,w13],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D5 : List StD := []
theorem b7_I5 : LevelN false b7_T 5 b7_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b7_C6x0 : levelOK false b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN false b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 16 b7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b7_C7x0 : levelOK false b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I7 : LevelN false b7_T 7 b7_D7 := levelStep b7_B b7_W b7_I6 (chunks 16 b7_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C7x0
  ))
theorem b7_L : LowN false b7_R b7_T 8 := lowSearch b7_B b7_I7 (by decide +kernel)
def b8_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b8_R : List Nat := [0, 1, 2, 3]
def b8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b8_B b0_B b0_L (by decide +kernel)
def b8_Z : List SliceD := [(0xff,4,[0, 1, 2])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],[(1,0x280028002800280028002800280028),(2,0x480048004800480048004800480048),(4,0x600060006000600060006000600060),(8,0x17001700170017001700170017001700)])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D4 : List StD := ([
([w0,w1,w2,w3],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D3 : List StD := []
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b8_C4x0 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 16 b8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C4x0
  ))
theorem b8_L : LowN true b8_R b8_T 5 := lowSearch b8_B b8_I4 (by decide +kernel)
def b9_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b9_R : List Nat := [0, 1, 2, 3]
def b9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
def b9_Z : List SliceD := []
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  intro s h; cases h
def b9_C : List (Nat × List (Nat × Nat × Nat)) := []
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[(1,0xa000a000a000a000a000a000a000a00),(2,0xc000c000c000c000c000c000c000c0),(4,0x50c050c050c050c050c050c050c050c0),(8,0x3a003a003a003a003a003a003a003a00)])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := []
noncomputable def b9_D3 : List StD := ([
([w0,w1,w2,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D2 : List StD := []
theorem b9_I2 : LevelN true b9_T 2 b9_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b9_C3x0 : levelOK true b9_T b9_t 2 (b9_D2.map Prod.fst) ((b9_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I3 : LevelN true b9_T 3 b9_D3 := levelStep b9_B b9_W b9_I2 (chunks 16 b9_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C3x0
  ))
theorem b9_L : LowN true b9_R b9_T 4 := lowSearch b9_B b9_I3 (by decide +kernel)
def b10_T : Nat := 0xf880f880f880f880f880f880f880f880
def b10_R : List Nat := [0, 1, 2, 3]
def b10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b10_B b0_B b0_L (by decide +kernel)
def b10_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],[(1,0x8800880088008800880088008800880),(2,0x8800880088008800880088008800880),(4,0x70807080708070807080708070807080),(8,0x78007800780078007800780078007800)])
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D4 : List StD := ([
([w0,w1,w2,w3],0x10000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D3 : List StD := []
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b10_C4x0 : levelOK true b10_T b10_t 3 (b10_D3.map Prod.fst) ((b10_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := levelStep b10_B b10_W b10_I3 (chunks 16 b10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C4x0
  ))
theorem b10_L : LowN true b10_R b10_T 5 := lowSearch b10_B b10_I4 (by decide +kernel)
def b11_T : Nat := 0xfffefcfcffa0c000fffefcfcffa0c000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5]
def b11_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,2,34)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN false b11_R b11_T (0xaaaaaaaaaaaaaaaa,8,[1, 3, 2, 4, 5]) := mkSlice (w:=1) b11_B b7_B b7_L (by decide +kernel)
theorem b11_S1 : SliceN false b11_R b11_T (0x5500550055005500,5,[1, 2, 5, 4]) := mkSlice (w:=8) b11_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b11_S2 : SliceN false b11_R b11_T (0x555500005555,5,[3, 1, 2, 5]) := mkSlice (w:=0) b11_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b11_S3 : SliceN false b11_R b11_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b11_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b11_S4 : SliceN false b11_R b11_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4, 5]) := mkSlice (w:=1) b11_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b11_S5 : SliceN false b11_R b11_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b11_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b11_S6 : SliceN false b11_R b11_T (0x33003300330033,5,[0, 4, 2, 5]) := mkSlice (w:=0) b11_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b11_S7 : SliceN false b11_R b11_T (0x3333000033330000,5,[0, 2, 5, 3]) := mkSlice (w:=16) b11_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b11_S8 : SliceN false b11_R b11_T (0xcccccccc,5,[0, 2, 4, 3]) := mkSlice (w:=2) b11_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b11_S9 : SliceN false b11_R b11_T (0xf0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) b11_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b11_S10 : SliceN false b11_R b11_T (0x550000005500,4,[1, 2, 5]) := mkSlice (w:=8) b11_B b0_B (lower_down b0_L) (by decide +kernel)
def b11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[1, 3, 2, 4, 5]),(0x5500550055005500,5,[1, 2, 5, 4]),(0x555500005555,5,[3, 1, 2, 5]),(0x8888888888888888,5,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,4,[1, 3, 4, 5]),(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x33003300330033,5,[0, 4, 2, 5]),(0x3333000033330000,5,[0, 2, 5, 3]),(0xcccccccc,5,[0, 2, 4, 3]),(0xf0f0f0f0,4,[0, 1, 3, 4]),(0x550000005500,4,[1, 2, 5])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN false b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,b11_S4,b11_S5,b11_S6,b11_S7,b11_S8,b11_S9,b11_S10,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(6,[]),(2,[]),(7,[]),(5,[]),(3,[]),(8,[]),(10,[]),(4,[]),(9,[]),(0,[]),(0,[(1,2,3)]),(0,[(1,2,4)]),(0,[(1,1,4)]),(0,[(1,3,4)]),(8,[(0,0,2)]),(6,[(0,0,1)]),(8,[(0,0,1)])]
def b11_t : Tabs := (b11_C.map (mkCut false b11_Z),[(21,19),(24,19),(21,7),(36,7),(24,22),(24,13),(34,7),(14,22),(24,48),(24,41),(21,13)],[(49,22,48,21,19,34),(34,13,41,14,7,36),(24,7,19,14,11,21),(14,48,13,34,7,24),(21,48,22,49,19,36),(14,48,13,34,22,24)],[(1,0x2000000a000000002000000a00000),(2,0x40c0c0000c00000040c0c0000c000),(4,0x10303000a0c0000010303000a0c000),(8,0x10000005f00c000010000005f00c000),(16,0x30200003fa00000030200003fa00000),(32,0x5e3cfc00000000005e3cfc00000000)])
theorem b11_W : TabsP false b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [0,1,2,3,4,5,6,7,8,9,307,308,324]
def b11_P : List Nat := [10,15,310,302,309,306,16,311,296,297,298,299,300,301,303,304,305,17,312,11,12,13,14]
noncomputable def b11_D9 : List StD := ([
([w0,w1,w2,w3,wu,wU],0x100000000000101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D8 : List StD := ([
([w2V,w1,w2,w3,wu,wU],0x1000000000000000),
([w0,wv,w1,w2,w3,wu,wU],0x1000050000001900000000000),
([w0,w1,w2,w7,w3,wu,wU],0x100000000000000019000000),
([w0,wW,w1,w2,w3,wu,wU],0x10000000001a0000000000001),
([w0,w1,w2,w3,w8,wu,wU],0x1000000000000001a0000000),
([w0,wy,w1,w2,w3,wu,wU],0x1000000001b0000000000000),
([w0,w1,w2,w3,wu,wz,wU],0x100000000000001b00000000),
([w0,w2W,w1,w2,w3,wu,wU],0x100000001c000000000000001),
([w0,w1,w2,w3,wu,wU,w2X],0x10000000000001c000000000),
([w0,w1,wY,w2,w3,wu,wU],0x10000001d0000000000000010),
([w0,w1,w2,w3,w9,wu,wU],0x100000000001d00000000000),
([w0,w1,wC,w2,w3,wu,wU],0x1000001e0000000000000000),
([w0,w1,w2,w3,wu,wD,wU],0x10000000001e00000000002c00),
([w0,w1,w10,w2,w3,wu,wU],0x100004000000000000000010),
([w0,w1,w2,w3,wu,wU,w2Y],0x1000300000400050000500002d00),
([w0,w1,w2,w12,w3,wu,wU],0x10001f0000000000000000100),
([w0,w1,w2,w3,wu,w13,wU],0x10000001f000000000000000),
([w0,w1,w2,w16,w3,wu,wU],0x1002800000000000000000100),
([w0,w1,w2,w3,wu,wU,w17],0x10000028000000000000002e00),
([w0,w1,w2,w3,w1a,wu,wU],0x102900000000000000000000),
([w0,w1,w2,w3,wu,wU,w1b],0x100029000003000000000002f00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D7 : List StD := ([
([w2V,w1,w2Z,w2,w3,wu,wU],0x10000000000000000200000),
([w2V,w2Z,w2,w3,wu,wU],0x100002000200000000),
([w2V,w1,w2,w30,w3,wu,wU],0x10000000000000000300000),
([w1,w2,w3,w31,wu,wU],0x1000100600000070000),
([w2V,w1,w2,w3,wu,wU,w32],0x1000000030000000000000302),
([w2V,w1,w2,w7,w3,wu,wU],0x10000000200000000000000),
([w2V,w1,w2,w3,wu,wU,w2X],0x1000000000000000000000),
([w2V,w1,wY,w2,w3,wu,wU],0x1000700001800000000000000),
([w2V,w1,w10,w2,w3,wu,wU],0x1000040000000000000000302),
([w2V,w1,w2,w3,wu,wU,w2Y],0x100000000400000002000000),
([w2V,w1,w2,w12,w3,wU],0x1000007000000060100),
([w2V,w1,w2,w16,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2,w3,wu,wU,w33],0x1000000000000000000000),
([w0,wv,w2,w7,w3,wu,wU],0x1000000000000000000000),
([w0,wW,w2,w7,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2,w34,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2,w3,wu,wU,w1m],0x1000000000000000000000),
([w0,wW,w1,w2,w3,wu,wU,w2Y],0x10000000000000000000000000000),
([w0,w1,w2,wJ,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2,w3,wu,wU,w35],0x1000000000000000000000),
([w36,w1,w2,w3,wu,wU],0x1000000000000000),
([w0,w1,wM,w2,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2,w37,wu,wU],0x1000000000000000),
([w0,w1,w2,w38,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w38,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,w39,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,w3a,wU],0x1000000000000000),
([w0,w1,w3b,w2,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2,w3,wu,wU,w1q],0x100000000000000000018000),
([w0,w2,wO,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,wu,wU,w1s],0x1000000000000000000000),
([w3c,w1,w2,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,w3d,wu,wU],0x1000000000000000),
([w0,w2,w3e,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,w3f,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,w1v,wU],0x1000000000000000),
([w3g,w1,w2,w3,wu,wU,w2Y],0x100000000400050000000000),
([w3g,w1,w2,w3,wu,wU],0x100000002a000500000),
([w0,w3h,w2,w3,wu,wU,w2Y],0x10000000040000000000000),
([w0,w3h,w2,w3,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,wu,wU,w2Y,w17],0x10000000000000000000000000000),
([w0,w2,w3,w3i,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,w3j,wu,wU],0x1000000000000000000000),
([w0,w1,w3,w3j,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,wu,wU,w1x],0x1000000000000000000000),
([w0,w1,w2,w3,wu,w1x],0x1000000000000000),
([w3k,w1,w2,w3,wu,wU],0x1000000000000000),
([w0,w1,w3l,w2,w3,wu,wU],0x100000002b00000000000000),
([w0,w1,w2,w3,w3m,wu,wU],0x1000000000000000000000),
([w0,w1H,w2,w3,wu,wU],0x1000000000000000),
([w0,w1,w3n,w2,w3,wu,wU],0x1000000000000000000000),
([w0,w1,w2,w3,wu,w3o,wU],0x1000000000000000000000),
([w1Q,w1,w2,w3,wu,wU],0x1000000000000000),
([w0,w1,w1R,w2,w3,wu,wU],0x10000300000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D6 : List StD := ([
([w2Z,w2,w3,wu,wU,w32],0x100000003000002000),
([w2V,w3p,w2Z,w2,w3,wu,wU],0x1000000000000000000000),
([w1,w2,w3q,w3,wu,wU],0x10006000000000000),
([w1,w2,w3r,w3,wu,wU],0x100000004000000020),
([w2V,w2,w3e,w3,wu,wU],0x1000000000000000),
([w1,w2,w3,w3s,wu,wU],0x1000000000000000),
([w0,w1,w2,w3,wu,w1m,w2Y],0x1000000000000000000000),
([w3g,w3h,w2,w3,wu,wU],0x10000400000000000),
([w0,w1H,w2,w3,wu,wU,w2Y],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D5 : List StD := []
theorem b11_I5 : LevelN false b11_T 5 b11_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b11_C6x0 : levelOK false b11_T b11_t 5 (b11_D5.map Prod.fst) ((b11_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN false b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 16 b11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b11_C7x0 : levelOK false b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_C7x1 : levelOK false b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_C7x2 : levelOK false b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_C7x3 : levelOK false b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN false b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 16 b11_D7 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  · exact b11_C7x1
  · exact b11_C7x2
  · exact b11_C7x3
  ))
set_option maxRecDepth 100000 in
theorem b11_C8x0 : levelOK false b11_T b11_t 7 (b11_D7.map Prod.fst) ((b11_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_C8x1 : levelOK false b11_T b11_t 7 (b11_D7.map Prod.fst) ((b11_D8.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN false b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 16 b11_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  · exact b11_C8x1
  ))
set_option maxRecDepth 100000 in
theorem b11_C9x0 : levelOK false b11_T b11_t 8 (b11_D8.map Prod.fst) ((b11_D9.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I9 : LevelN false b11_T 9 b11_D9 := levelStep b11_B b11_W b11_I8 (chunks 16 b11_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C9x0
  ))
theorem b11_L : LowN false b11_R b11_T 10 := lowSearch b11_B b11_I9 (by decide +kernel)
def b12_T : Nat := 0xffa0c000ffa0c000ffa0c000ffa0c000
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b12_B b4_B b4_L (by decide +kernel)
def b12_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],[(1,0xa0000000a0000000a0000000a00000),(2,0xc0000000c0000000c0000000c000),(4,0xa0c00000a0c00000a0c00000a0c000),(8,0x5f00c0005f00c0005f00c0005f00c000),(16,0x3fa000003fa000003fa000003fa00000)])
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0]
noncomputable def b12_D5 : List StD := ([
([w0,w1,w2,w3,wu],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D4 : List StD := []
theorem b12_I4 : LevelN true b12_T 4 b12_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b12_C5x0 : levelOK true b12_T b12_t 4 (b12_D4.map Prod.fst) ((b12_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN true b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 16 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
theorem b12_L : LowN true b12_R b12_T 6 := lowSearch b12_B b12_I5 (by decide +kernel)
def b13_T : Nat := 0xfffefcc0fffefcc0fffefcc0fffefcc0
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x55555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) b13_B b1_B b1_L (by decide +kernel)
def b13_Z : List SliceD := [(0x55555555,7,[1, 2, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],[(1,0x20000000200000002000000020000),(2,0x40cc000040cc000040cc000040cc0),(4,0x1030c0001030c0001030c0001030c0),(8,0x1003c0001003c0001003c0001003c00),(16,0x33e0000033e0000033e0000033e0000)])
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [0]
noncomputable def b13_D7 : List StD := ([
([w0,w1,w2,w3,wu],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D6 : List StD := []
theorem b13_I6 : LevelN true b13_T 6 b13_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b13_C7x0 : levelOK true b13_T b13_t 6 (b13_D6.map Prod.fst) ((b13_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I7 : LevelN true b13_T 7 b13_D7 := levelStep b13_B b13_W b13_I6 (chunks 16 b13_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C7x0
  ))
theorem b13_L : LowN true b13_R b13_T 8 := lowSearch b13_B b13_I7 (by decide +kernel)
def b14_T : Nat := 0xfff8f000fff8f000fff8f000fff8f000
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b14_B b0_B b0_L (by decide +kernel)
def b14_Z : List SliceD := [(0x11111111,4,[2, 3, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],[(1,0x80000000800000008000000080000),(2,0x80000000800000008000000080000),(4,0x70f0000070f0000070f0000070f000),(8,0x700f0000700f0000700f0000700f000),(16,0xff800000ff800000ff800000ff80000)])
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D5 : List StD := ([
([w0,w1,w2,w3,wu],0x100001010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D4 : List StD := []
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b14_C5x0 : levelOK true b14_T b14_t 4 (b14_D4.map Prod.fst) ((b14_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I5 : LevelN true b14_T 5 b14_D5 := levelStep b14_B b14_W b14_I4 (chunks 16 b14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C5x0
  ))
theorem b14_L : LowN true b14_R b14_T 6 := lowSearch b14_B b14_I5 (by decide +kernel)
def b15_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b15_B b4_B b4_L (by decide +kernel)
theorem b15_S1 : SliceN true b15_R b15_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b15_B b0_B b0_L (by decide +kernel)
theorem b15_S2 : SliceN true b15_R b15_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b15_B b0_B b0_L (by decide +kernel)
def b15_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,b15_S1,b15_S2,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[(21,13)],[],[(1,0x200000002000000020000000200000),(2,0x40c0000040c0000040c0000040c000),(4,0xe0c00000e0c00000e0c00000e0c000),(8,0x1f00c0001f00c0001f00c0001f00c000),(16,0x3fe000003fe000003fe000003fe00000)])
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := [0,1,2,296,324]
def b15_P : List Nat := []
noncomputable def b15_D6 : List StD := ([
([w0,w1,w2,w3,wu],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D5 : List StD := ([
([w0,w1,w2,w12,w3,wu],0x1000000000000000),
([w0,w1,w2,w3,wu,w13],0x1000000000000000),
([w14,w0,w1,w2,w3,wu],0x1000000000000000),
([w15,w0,w1,w2,w3,wu],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D4 : List StD := ([
([w3t,w0,w2,w3,wu],0x10000000000),
([w3u,w0,w1,w3,wu],0x10000000000),
([w0,w1y,w2,w3,wu],0x10000000000),
([w0,w1,w3l,w3,wu],0x10000000000),
([w14,w15,w0,w1,w2],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D3 : List StD := []
theorem b15_I3 : LevelN true b15_T 3 b15_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b15_C4x0 : levelOK true b15_T b15_t 3 (b15_D3.map Prod.fst) ((b15_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := levelStep b15_B b15_W b15_I3 (chunks 16 b15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C4x0
  ))
set_option maxRecDepth 100000 in
theorem b15_C5x0 : levelOK true b15_T b15_t 4 (b15_D4.map Prod.fst) ((b15_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 16 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b15_C6x0 : levelOK true b15_T b15_t 5 (b15_D5.map Prod.fst) ((b15_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I6 : LevelN true b15_T 6 b15_D6 := levelStep b15_B b15_W b15_I5 (chunks 16 b15_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C6x0
  ))
theorem b15_L : LowN true b15_R b15_T 7 := lowSearch b15_B b15_I6 (by decide +kernel)
def b16_T : Nat := 0xffffffe8ffffffe8ffffffe8ffffffe8
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0xff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) b16_B b8_B b8_L (by decide +kernel)
def b16_Z : List SliceD := [(0xff00ff,5,[0, 1, 2, 4])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],[(1,0x28000000280000002800000028),(2,0x48000000480000004800000048),(4,0x60000000600000006000000060),(8,0x1700000017000000170000001700),(16,0x170000001700000017000000170000)])
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := [0]
noncomputable def b16_D5 : List StD := ([
([w0,w1,w2,w3,wu],0x101010101010010100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D4 : List StD := []
theorem b16_I4 : LevelN true b16_T 4 b16_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b16_C5x0 : levelOK true b16_T b16_t 4 (b16_D4.map Prod.fst) ((b16_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I5 : LevelN true b16_T 5 b16_D5 := levelStep b16_B b16_W b16_I4 (chunks 16 b16_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C5x0
  ))
theorem b16_L : LowN true b16_R b16_T 6 := lowSearch b16_B b16_I5 (by decide +kernel)
def b17_T : Nat := 0xfff8f888fff8f888fff8f888fff8f888
def b17_R : List Nat := [0, 1, 2, 3, 4]
def b17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,4,20)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b17_B b0_B b0_L (by decide +kernel)
def b17_Z : List SliceD := [(0x11111111,4,[2, 3, 4])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],[(1,0x80888000808880008088800080888),(2,0x80888000808880008088800080888),(4,0x707000007070000070700000707000),(8,0x7007000070070000700700007007000),(16,0x7700000077000000770000007700000)])
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := [0]
noncomputable def b17_D5 : List StD := ([
([w0,w1,w2,w3,wu],0x100000000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D4 : List StD := []
theorem b17_I4 : LevelN true b17_T 4 b17_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b17_C5x0 : levelOK true b17_T b17_t 4 (b17_D4.map Prod.fst) ((b17_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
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
def b18_Z : List SliceD := []
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  intro s h; cases h
def b18_C : List (Nat × List (Nat × Nat × Nat)) := []
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],[(1,0x2000000020000000200000002000000),(2,0x4cc000004cc000004cc000004cc0000),(4,0x1000f0001000f0001000f0001000f000),(8,0x3200f0003200f0003200f0003200f000),(16,0xecc00000ecc00000ecc00000ecc0000)])
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := []
def b18_P : List Nat := []
noncomputable def b18_D4 : List StD := ([
([w0,w1,w2,w3,wu],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D3 : List StD := []
theorem b18_I3 : LevelN true b18_T 3 b18_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b18_C4x0 : levelOK true b18_T b18_t 3 (b18_D3.map Prod.fst) ((b18_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I4 : LevelN true b18_T 4 b18_D4 := levelStep b18_B b18_W b18_I3 (chunks 16 b18_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C4x0
  ))
theorem b18_L : LowN true b18_R b18_T 5 := lowSearch b18_B b18_I4 (by decide +kernel)
def b19_T : Nat := 0xffffffffffecff00fcecf000f0a00000
def b19_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b19_E : List (Nat × Nat × Nat) := [(0,20,21),(1,48,50),(2,17,21),(3,20,28),(4,5,21),(5,12,44),(6,8,72)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN false b19_R b19_T (0x55555555555555555555555555555555,10,[1, 2, 4, 3, 5, 6]) := mkSlice (w:=0) b19_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b19_S1 : SliceN false b19_R b19_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 5, 2, 4, 6]) := mkSlice (w:=1) b19_B b11_B b11_L (by decide +kernel)
theorem b19_S2 : SliceN false b19_R b19_T (0x1111000011110000111100001111,5,[2, 3, 5, 6]) := mkSlice (w:=0) b19_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b19_S3 : SliceN false b19_R b19_T (0x44444444444444444444444444444444,8,[2, 3, 4, 5, 6]) := mkSlice (w:=2) b19_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b19_S4 : SliceN false b19_R b19_T (0x50505050505050505050505050505050,8,[1, 4, 5, 6, 3]) := mkSlice (w:=4) b19_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b19_S5 : SliceN false b19_R b19_T (0x20202020202020202020202020202020,5,[3, 5, 6, 4]) := mkSlice (w:=5) b19_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b19_S6 : SliceN false b19_R b19_T (0x50005000500050005000500050005,5,[1, 4, 5, 6]) := mkSlice (w:=0) b19_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b19_S7 : SliceN false b19_R b19_T (0x55550000555500005555000055550000,7,[2, 1, 5, 3, 6]) := mkSlice (w:=16) b19_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b19_S8 : SliceN false b19_R b19_T (0x2222000022220000222200002222,5,[2, 3, 5, 6]) := mkSlice (w:=1) b19_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b19_S9 : SliceN false b19_R b19_T (0x555555550000000055555555,6,[1, 2, 4, 3, 6]) := mkSlice (w:=0) b19_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b19_S10 : SliceN false b19_R b19_T (0xaaaaaaaaaaaaaaaa,6,[1, 3, 5, 2, 4]) := mkSlice (w:=1) b19_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b19_S11 : SliceN false b19_R b19_T (0x30303030303030303030303030303030,7,[0, 5, 6, 4, 3]) := mkSlice (w:=4) b19_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b19_S12 : SliceN false b19_R b19_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,8,[0, 3, 5, 6, 4]) := mkSlice (w:=6) b19_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b19_S13 : SliceN false b19_R b19_T (0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 2, 5, 6, 4]) := mkSlice (w:=2) b19_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b19_S14 : SliceN false b19_R b19_T (0x44004400440044004400440044004400,5,[2, 4, 5, 6]) := mkSlice (w:=10) b19_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b19_S15 : SliceN false b19_R b19_T (0x4444000044440000444400004444,5,[2, 3, 5, 6]) := mkSlice (w:=2) b19_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b19_S16 : SliceN false b19_R b19_T (0xcccccccccccccccc,7,[0, 3, 2, 5, 4]) := mkSlice (w:=2) b19_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b19_S17 : SliceN false b19_R b19_T (0x1010000010100000101000001010,4,[3, 5, 6]) := mkSlice (w:=4) b19_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b19_S18 : SliceN false b19_R b19_T (0xf0f00000f0f00000f0f00000f0f00000,6,[1, 5, 6, 0, 3]) := mkSlice (w:=20) b19_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b19_S19 : SliceN false b19_R b19_T (0xff000000ff000000ff000000ff0000,6,[0, 2, 1, 5, 6]) := mkSlice (w:=16) b19_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b19_S20 : SliceN false b19_R b19_T (0x5500550055005500,5,[1, 4, 5, 2]) := mkSlice (w:=8) b19_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b19_S21 : SliceN false b19_R b19_T (0xffffffff00000000,5,[0, 1, 3, 2, 4]) := mkSlice (w:=32) b19_B b18_B (lower_down b18_L) (by decide +kernel)
def b19_Z : List SliceD := [(0x55555555555555555555555555555555,10,[1, 2, 4, 3, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 5, 2, 4, 6]),(0x1111000011110000111100001111,5,[2, 3, 5, 6]),(0x44444444444444444444444444444444,8,[2, 3, 4, 5, 6]),(0x50505050505050505050505050505050,8,[1, 4, 5, 6, 3]),(0x20202020202020202020202020202020,5,[3, 5, 6, 4]),(0x50005000500050005000500050005,5,[1, 4, 5, 6]),(0x55550000555500005555000055550000,7,[2, 1, 5, 3, 6]),(0x2222000022220000222200002222,5,[2, 3, 5, 6]),(0x555555550000000055555555,6,[1, 2, 4, 3, 6]),(0xaaaaaaaaaaaaaaaa,6,[1, 3, 5, 2, 4]),(0x30303030303030303030303030303030,7,[0, 5, 6, 4, 3]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,8,[0, 3, 5, 6, 4]),(0xcc00cc00cc00cc00cc00cc00cc00cc,6,[0, 2, 5, 6, 4]),(0x44004400440044004400440044004400,5,[2, 4, 5, 6]),(0x4444000044440000444400004444,5,[2, 3, 5, 6]),(0xcccccccccccccccc,7,[0, 3, 2, 5, 4]),(0x1010000010100000101000001010,4,[3, 5, 6]),(0xf0f00000f0f00000f0f00000f0f00000,6,[1, 5, 6, 0, 3]),(0xff000000ff000000ff000000ff0000,6,[0, 2, 1, 5, 6]),(0x5500550055005500,5,[1, 4, 5, 2]),(0xffffffff00000000,5,[0, 1, 3, 2, 4])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN false b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,b19_S1,b19_S2,b19_S3,b19_S4,b19_S5,b19_S6,b19_S7,b19_S8,b19_S9,b19_S10,b19_S11,b19_S12,b19_S13,b19_S14,b19_S15,b19_S16,b19_S17,b19_S18,b19_S19,b19_S20,b19_S21,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(2,[]),(14,[]),(19,[]),(16,[]),(20,[]),(11,[]),(7,[]),(9,[]),(6,[(0,0,1)]),(17,[]),(0,[]),(1,[]),(12,[]),(1,[(0,0,1)]),(3,[]),(1,[(0,0,4)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(0,0,5)]),(1,[(0,1,3)]),(0,[(0,1,3)]),(4,[]),(1,[(0,3,4)]),(18,[]),(1,[(0,2,3)]),(1,[(0,3,5)]),(0,[(0,2,3)]),(1,[(0,1,4)]),(13,[]),(1,[(1,1,4)]),(12,[(1,1,4)]),(0,[(0,3,4)]),(1,[(0,1,2)]),(4,[(0,2,4)]),(0,[(1,3,4)]),(1,[(1,1,2)]),(12,[(1,1,2)]),(0,[(0,3,5)]),(1,[(0,1,5)]),(4,[(0,3,4)]),(0,[(1,3,5)]),(1,[(1,1,5)]),(12,[(1,1,3)]),(0,[(0,2,4)]),(1,[(0,2,4)]),(15,[]),(1,[(1,2,4)]),(12,[(1,2,4)]),(0,[(0,2,5)]),(1,[(0,4,5)]),(1,[(1,4,5)]),(12,[(1,3,4)]),(0,[(0,4,5)]),(1,[(0,2,5)]),(4,[(0,2,3)]),(0,[(1,4,5)]),(1,[(1,2,5)]),(12,[(1,2,3)]),(1,[(0,0,1),(1,2,5)]),(1,[(0,0,4),(1,1,6)]),(1,[(0,0,4),(1,2,6)]),(3,[(1,2,3)]),(21,[]),(1,[(0,0,4),(1,5,6)]),(3,[(1,2,4)]),(3,[(0,1,3)]),(11,[(1,1,4)]),(1,[(0,0,4),(1,2,5)]),(0,[(0,0,2),(1,3,6)]),(20,[(0,0,1)]),(0,[(0,0,2),(1,4,6)]),(0,[(0,0,2),(1,5,6)]),(0,[(0,0,2),(0,1,3)]),(8,[]),(4,[(0,0,1)]),(1,[(0,0,4),(0,3,4)]),(1,[(0,0,4),(0,2,3)]),(1,[(0,0,4),(0,3,5)]),(0,[(0,0,2),(0,2,3)]),(0,[(0,0,2),(0,3,4)]),(11,[(0,1,4)]),(0,[(0,0,2),(1,3,4)]),(1,[(0,0,4),(1,1,2)]),(10,[(0,0,4)]),(0,[(0,0,2),(0,3,5)]),(11,[(0,2,4)]),(0,[(0,0,2),(1,3,5)]),(1,[(0,0,4),(1,1,5)]),(0,[(0,0,2),(0,4,5)]),(1,[(0,0,4),(0,2,5)]),(11,[(0,1,2)]),(0,[(0,0,2),(1,4,5)]),(1,[(0,0,2),(1,5,6)]),(3,[(1,3,4)]),(1,[(0,0,2),(1,2,5)]),(1,[(0,0,5),(1,2,6)]),(1,[(0,1,3),(1,2,6)]),(0,[(0,1,3),(1,4,6)]),(1,[(0,1,3),(1,5,6)]),(0,[(0,1,3),(1,5,6)]),(1,[(0,1,3),(1,1,2)]),(0,[(0,1,3),(1,3,4)]),(16,[(0,1,2)]),(0,[(0,1,3),(0,3,5)]),(0,[(0,1,3),(0,2,4)]),(1,[(0,1,3),(0,2,5)]),(1,[(0,1,3),(1,2,5)]),(0,[(0,1,3),(1,4,5)]),(1,[(0,3,4),(1,1,6)]),(1,[(0,3,4),(1,2,6)]),(1,[(0,3,4),(1,5,6)]),(16,[(0,2,4)]),(1,[(0,3,4),(0,2,5)]),(4,[(1,2,3)]),(1,[(0,3,4),(1,2,5)]),(1,[(0,2,3),(1,5,6)]),(16,[(0,2,3)]),(1,[(0,2,3),(1,2,4)]),(1,[(0,2,3),(0,4,5)]),(1,[(0,2,3),(1,4,5)]),(1,[(0,2,3),(1,2,5)]),(1,[(0,3,5),(1,2,6)]),(1,[(0,3,5),(0,2,4)]),(1,[(0,3,5),(1,2,4)]),(1,[(0,1,4),(1,2,6)]),(0,[(0,2,3),(1,4,6)]),(1,[(0,1,4),(1,5,6)]),(0,[(0,2,3),(1,5,6)]),(1,[(0,1,4),(0,2,5)]),(0,[(0,2,3),(1,4,5)]),(1,[(0,1,4),(1,2,5)]),(1,[(1,1,4),(0,0,6)]),(1,[(1,1,4),(0,3,6)]),(1,[(1,1,4),(0,2,6)]),(1,[(0,1,2),(1,5,6)]),(0,[(0,3,4),(1,5,6)]),(4,[(0,2,4),(1,3,5)]),(1,[(0,1,2),(1,1,2)]),(1,[(0,1,2),(1,2,5)]),(0,[(1,3,4),(0,1,6)]),(1,[(1,1,2),(0,2,4)]),(16,[(0,3,4)]),(7,[(1,2,3)]),(12,[(1,1,2),(1,2,3)]),(1,[(0,1,5),(1,4,6)]),(0,[(0,3,5),(1,4,6)]),(1,[(0,1,5),(1,2,6)]),(4,[(0,3,4),(1,2,5)]),(0,[(0,3,5),(0,2,4)]),(0,[(1,3,5),(0,1,6)]),(0,[(1,3,5),(0,2,4)]),(1,[(1,1,5),(0,2,4)]),(7,[(1,3,4)]),(18,[(1,2,4)]),(4,[(1,3,4),(1,2,3)]),(1,[(1,1,5),(0,2,6)]),(4,[(1,3,4),(0,2,5)]),(1,[(0,2,4),(1,1,6)]),(0,[(0,2,4),(1,5,6)]),(1,[(0,2,4),(1,5,6)]),(1,[(0,2,4),(1,2,5)]),(1,[(1,2,4),(0,0,6)]),(1,[(1,2,4),(0,3,6)]),(1,[(1,2,4),(0,2,5)]),(7,[(1,2,4)]),(1,[(1,2,4),(1,2,5)]),(0,[(0,2,5),(1,4,6)]),(1,[(0,4,5),(1,2,6)]),(1,[(1,4,5),(0,0,6)]),(1,[(1,4,5),(1,2,5)]),(1,[(1,4,5),(0,2,6)]),(1,[(0,2,5),(1,1,6)]),(4,[(0,2,3),(1,4,5)]),(0,[(0,4,5),(1,3,6)]),(1,[(0,2,5),(1,4,6)]),(1,[(1,2,5),(0,0,6)]),(0,[(1,4,5),(0,0,6)]),(1,[(1,2,5),(0,3,6)]),(0,[(1,4,5),(0,3,6)]),(1,[(1,2,5),(0,1,6)]),(4,[(1,2,3),(0,4,5)]),(0,[(1,4,5),(0,2,6)]),(1,[(1,2,5),(0,4,6)]),(1,[(1,2,5),(1,4,6)]),(14,[(1,2,3)]),(11,[(1,1,2)]),(1,[(0,0,4),(1,2,6),(1,2,5)]),(1,[(0,0,4),(1,2,6),(1,5,7)]),(1,[(0,0,4),(1,5,6),(1,2,5)]),(1,[(0,0,4),(1,1,6),(1,5,6)]),(11,[(1,2,4)]),(1,[(0,0,4),(1,1,6),(0,2,7)]),(1,[(0,0,4),(1,1,6),(1,2,5)]),(1,[(0,0,4),(1,2,6),(1,5,6)]),(1,[(0,0,4),(1,5,6),(0,2,7)]),(5,[]),(0,[(0,0,2),(0,1,3),(1,5,7)]),(0,[(0,0,2),(0,1,3),(1,3,4)]),(0,[(0,0,2),(0,1,3),(1,4,5)]),(4,[(0,0,1),(0,2,3)]),(1,[(0,0,4),(0,3,4),(0,2,5)]),(4,[(0,0,1),(1,2,3)]),(1,[(0,0,4),(0,3,4),(1,2,5)]),(1,[(0,0,4),(0,2,3),(1,5,7)]),(1,[(0,0,4),(0,3,5),(1,2,7)]),(0,[(0,0,2),(0,2,3),(1,4,7)]),(0,[(0,0,2),(0,2,3),(1,5,7)]),(0,[(0,0,2),(0,3,4),(1,5,7)]),(11,[(0,1,4),(1,2,5)]),(0,[(0,0,2),(1,3,4),(0,1,7)]),(0,[(0,0,2),(0,3,5),(1,6,7)]),(0,[(0,0,2),(0,3,5),(1,4,7)]),(11,[(0,2,4),(1,1,5)]),(0,[(0,0,2),(1,3,5),(0,1,7)]),(9,[(0,0,2)]),(1,[(0,0,4),(1,1,5),(0,2,7)]),(1,[(0,0,4),(0,2,5),(1,6,7)]),(0,[(0,0,2),(0,4,5),(1,6,7)]),(1,[(0,0,4),(0,2,5),(1,1,7)]),(0,[(0,0,2),(0,4,5),(1,3,7)]),(11,[(0,1,2),(1,4,5)]),(1,[(0,0,4),(1,2,5),(0,6,7)]),(1,[(0,0,4),(1,2,5),(0,1,7)]),(8,[(0,0,2)]),(0,[(0,1,3),(1,4,6),(1,5,6)]),(1,[(0,1,3),(1,2,6),(1,2,5)]),(0,[(0,1,3),(1,4,6),(1,4,5)]),(4,[(1,2,4),(1,3,5)]),(1,[(0,1,3),(1,2,6),(1,5,7)]),(1,[(0,1,3),(1,5,6),(1,2,5)]),(0,[(0,1,3),(1,5,6),(1,4,5)]),(12,[(1,1,3),(1,2,3)]),(16,[(0,1,2),(0,2,4)]),(1,[(0,1,3),(1,1,2),(1,2,5)]),(0,[(0,1,3),(0,3,5),(1,4,7)]),(0,[(0,1,3),(0,2,4),(1,5,7)]),(1,[(0,1,3),(0,2,5),(1,6,7)]),(1,[(0,1,3),(0,2,5),(1,1,7)]),(0,[(0,1,3),(1,4,5),(0,0,7)]),(0,[(0,1,3),(1,4,5),(0,3,7)]),(18,[(1,1,4)]),(1,[(0,3,4),(0,2,5),(1,1,7)]),(1,[(0,2,3),(0,4,5),(1,6,7)]),(1,[(0,3,5),(0,2,4),(1,6,7)]),(0,[(0,2,3),(1,4,6),(1,4,5)]),(1,[(0,1,4),(1,2,6),(1,2,5)]),(0,[(0,2,3),(1,4,6),(1,5,7)]),(1,[(0,1,4),(1,2,6),(1,5,7)]),(1,[(0,1,4),(0,2,5),(1,6,7)]),(1,[(0,1,4),(0,2,5),(1,1,7)]),(1,[(0,1,2),(1,2,5),(0,0,7)]),(20,[(0,0,2)]),(1,[(1,1,2),(1,2,5),(0,0,7)]),(0,[(0,3,5),(1,4,6),(0,2,4)]),(0,[(0,3,5),(1,4,6),(0,2,7)]),(0,[(0,3,5),(0,2,4),(1,6,7)]),(4,[(1,3,4),(1,2,3),(0,2,5)]),(1,[(1,2,4),(0,0,6),(0,2,5)]),(1,[(1,2,4),(0,0,6),(1,2,5)]),(7,[(0,2,4)]),(1,[(1,2,4),(0,3,6),(0,2,5)]),(1,[(1,2,4),(0,3,6),(1,2,5)]),(1,[(1,2,4),(0,2,5),(1,1,7)]),(1,[(1,4,5),(0,0,6),(1,2,5)]),(1,[(1,4,5),(1,2,5),(0,2,6)]),(1,[(0,2,5),(1,1,6),(0,3,7)]),(1,[(0,2,5),(1,1,6),(0,4,7)]),(1,[(1,2,5),(0,0,6),(0,3,6)]),(1,[(1,2,5),(0,0,6),(0,1,6)]),(0,[(1,4,5),(0,0,6),(0,3,6)]),(7,[(1,2,4),(0,1,5)]),(1,[(1,2,5),(0,0,6),(1,4,6)]),(1,[(1,2,5),(0,1,6),(0,4,6)]),(1,[(1,2,5),(1,4,6),(0,0,7)]),(1,[(1,2,5),(1,4,6),(0,3,7)]),(1,[(1,2,5),(1,4,6),(0,1,7)]),(1,[(0,0,4),(1,1,6),(1,5,6),(1,2,5)]),(1,[(0,0,4),(1,1,6),(1,5,6),(0,2,8)]),(11,[(1,2,4),(0,1,5)]),(1,[(0,0,4),(1,1,6),(1,2,5),(0,7,8)]),(1,[(0,0,4),(1,2,6),(1,5,6),(1,2,5)]),(1,[(0,0,4),(1,2,6),(1,5,6),(0,2,8)]),(4,[(0,0,1),(0,2,3),(1,5,6)]),(1,[(0,0,4),(0,3,4),(0,2,5),(1,6,8)]),(4,[(0,0,1),(0,2,3),(1,4,6)]),(1,[(0,0,4),(0,3,4),(0,2,5),(1,1,8)]),(1,[(0,0,4),(1,2,5),(0,6,7),(0,1,7)]),(0,[(0,1,3),(1,4,6),(1,5,6),(1,4,5)]),(0,[(0,1,3),(1,4,5),(0,0,7),(0,3,7)]),(1,[(1,2,4),(0,0,6),(0,2,5),(1,1,8)]),(9,[(0,1,2)]),(1,[(1,2,4),(0,3,6),(0,2,5),(1,1,8)]),(1,[(1,2,5),(0,0,6),(1,4,6),(0,3,8)]),(1,[(1,2,5),(0,0,6),(1,4,6),(0,1,8)]),(1,[(0,0,4),(1,1,6),(1,5,6),(1,2,5),(0,7,9)])]
def b19_t : Tabs := (b19_C.map (mkCut false b19_Z),[(21,15),(28,52),(50,27),(82,27),(21,39),(21,71),(72,43),(28,84),(21,27),(21,57),(28,22)],[(28,81,27,21,84,72),(44,27,43,21,15,50),(28,39,52,44,15,21),(82,57,81,50,22,72),(50,81,52,82,22,96),(72,39,71,44,43,96),(21,43,27,44,39,50),(96,15,71,44,39,72),(50,15,39,21,27,44),(28,71,84,72,15,21),(50,84,52,82,22,96),(82,52,81,50,22,96),(44,81,43,21,39,72),(82,57,81,50,27,72),(28,71,22,72,15,82),(44,81,43,21,15,96),(28,81,27,21,22,72)],[(1,0x2000000020000000a00000),(2,0x4c00000c4c000000000000),(4,0x2000003020f000f0a00000),(8,0x1300ff001000f00050000000),(16,0xec00000cec0000f0a00000),(32,0x1300ff000000000c4cf00000000000),(64,0x3130fff0f4cff000000000000000000)])
theorem b19_W : TabsP false b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_d : List Nat := [0,1,2,3,4,5,6,7,307,8,9,10,324]
def b19_P : List Nat := [309,63,310,67,302,24,312,297,70,308,48,29,43,12,13,313,114,58,37,74,300,303,252,191,316,16,186,112,15,305,52,103,22,142,91,56,323,81,173,311,46,165,55,11,304,176,57,301,86,172,62,98,146,177,144,202,34,82,42,100,296,233,200,212,213,148,36,47,21,126,31,44,215,221,283,285,269,68,76,163,228,315,180,241,153,75,299,23,159,179,17,27,35,41,49,224,271,60,196,211,217,227,231,155,318,143,162,69,73,87,89,92,94,33,19,314,102,45,50,54,20,108,110,111,320,128,28,130,136,137,167,14,32,38,279,187,188,189,192,201,84,218,219,220,133,226,230,235,158,160,168,154,245,169,253,254,255,270,61,64,66,71,72,85,30,51,97,99,101,107,317,319,113,125,127,131,321,135,147,149,40,322,174,183,18,25,26,298,53,295,277,278,280,281,282,284,286,287,288,289,290,291,292,293,294,185,190,306,193,194,195,197,198,199,203,204,205,206,207,208,209,210,214,216,222,223,225,229,232,234,236,237,238,239,240,242,243,244,246,247,248,249,250,251,256,257,258,259,260,261,262,263,264,265,266,267,268,272,273,274,275,276,59,65,77,78,79,80,83,88,90,93,95,96,104,105,106,109,115,116,117,118,119,120,121,122,123,124,129,132,134,138,139,140,141,145,150,151,152,156,157,161,164,166,170,171,175,178,181,182,184,39]
noncomputable def b19_D11 : List StD := ([
([w0,w1,w2,w3,wu,wU,w2U],0x100000001f01f01f01f01f01f01f01f01f05c05c05c05c1e05c05c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D10 : List StD := ([
([w0,wW,w1,w2,w3,wu,wU,w2U],0x1000000000000003d0000000028c028c03d028c0001e),
([w0,wy,w1,w2,w3,wu,wU,w2U],0x1000000000003d03d03d03d000000003a03a03d03d3a003d01e),
([w0,wy,w2,w3,wu,wU,w2U],0x100000000000000001bb01bb01bb03a01bb03a),
([w0,w2W,w1,w2,w3,wu,wU,w2U],0x10000000000003d003d000000002f9003d03d2f90001e),
([w0,w3v,w1,w2,w3,wu,wU,w2U],0x1000000000003d0000000001f0001eb03d01eb0001e),
([w0,w1,wY,w2,w3,wu,wU,w2U],0x100000000001f0000001f01f001f001f018d018d018d01f9018d01e1f901f),
([w0,w1,wC,w2,w3,wu,wU,w2U],0x100000004900490060600001f01f001f0001b801b804901b80490490),
([w0,w1,w10,w2,w3,wu,wU,w2U],0x10000000049000000001f01f01f01f001f02fa004902fa04901e049),
([w0,w1,w3w,w2,w3,wu,wU,w2U],0x100000004900000000000000002fb04902fb04901e0),
([w0,w1,w2,w12,w3,wu,wU,w2U],0x10000007d00000000001c01c001c0001bc01bc01bc01ff01e1ff01bc0),
([w0,w1,w2,w3,wu,w13,wU,w2U],0x100000000007d018f018f00000000018f0005c002cd00),
([w0,w1,w2,w16,w3,wu,wU,w2U],0x100000182fc0000007907900001c01c001c01c01c028d0028d01ea01e1ea028d01c),
([w0,w1,w2,w3,wu,wU,w17,w2U],0x1000000000182fc002b002b02b00000002b001bd01bd01bd018b01bd0),
([w0,w1,w2,w3x,w3,wu,wU,w2U],0x100001af000000002ed00049000003d00028e028e04f801e028e0),
([w0,w1,w2,w3,wu,wU,w2U,w3y],0x1000000001af00001d01d01d00000001d01be001be01be07b01be0),
([w0,w1,w2,w3,w1a,wu,wU,w2U],0x10002d000000000000059059000590019800198019801981ee01980),
([w0,w1,w2,w3,wu,wU,w1b,w2U],0x10000002d000001b001b001b01b001b001b061b005c00018c00),
([w0,w1,w2,w3,w3z,wu,wU,w2U],0x100680000000000000000000001bf01bf01bf01ef01bf0),
([w0,w1,w2,w3,wu,wU,w2U,w3A],0x1000006800000003f03f003f0000003f05c00002ce00),
([w0,w1,w2,w3,wu,w3B,wU,w2U],0x105000000000005b04905b00003d0000001e02fd01f802fd0),
([w0,w1,w2,w3,wu,wU,w2U,w3C],0x10005000000002a02a02a02a02a0000002a04c04c04c04c04c5f04c04c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D9 : List StD := ([
([w0,w1,w2,w3,wu,wU,w1m,w2U],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w2U,w3D],0x10000000000000000000000000000),
([w0,wW,w1,w2,w3,wu,wU,w2U,w3C],0x10000000000000000000000000002a00000048f02a005f),
([w0,w1,w2,w3,wL,wu,wU,w2U],0x1000000000000000000000000001ca00),
([w0,w1,w2,w3,wu,wU,w35,w2U],0x100000002020200000006b00000001e006b02bf00),
([w0,w1,w2,w3,wu,wU,w2U,w3E],0x100000001a001a00000000000001e00049802c800),
([w0,wy,w1,w2,w16,w3,wu,wU,w2U],0x1000001800000000000000002c9000000790000003a02c900),
([w0,wy,w1,w2,w3,wu,wU,w17,w2U],0x1001a000000018000400404040040002b01a0020002b000000000),
([w0,wy,w1,w2,w3,wu,wU,w2U,w3y],0x1000000000001d0001d00000000000001d000000000),
([w0,wy,w1,w2,w3,wu,wU,w2U,w3C],0x10000000001a000002a00000000000002a00000019e02a00),
([w0,wy,w2,w3,wL,wu,wU,w2U],0x1019000190000000000000000001dc01dc01dc03a01ca00),
([w0,wy,w2,w3,wu,wU,w35,w2U],0x1000000010101000000000000002ca002ca02bf00),
([w0,wy,w2,w3,wu,wU,w2U,w3E],0x100000001a001a00000000000002cb0002cb02c800),
([w0,wy,wY,w2,w3,wu,wU,w2U],0x1030000000000000000000001dd01dd0001dd03a0),
([w0,wy,wC,w2,w3,wu,wU,w2U],0x1037000580300000060600600000000001ae02c000),
([w0,wy,wC,w2,w3,wU,w2U],0x100000006060000000019f019f019f001ae0),
([w0,wy,w10,w2,w3,wu,wU,w2U],0x100000100000000000000000001ae0499003a0),
([w0,wy,w3w,w2,w3,wu,wU,w2U],0x1000001900000000000000000001ae049a003a0),
([w0,wy,w2,w12,w3,wu,wU,w2U],0x101a70000000000000000000000049b003a00),
([w0,wy,w2,w16,w3,wu,wU,w2U],0x100000180000004e04e0000000004e000003a049c0),
([w0,wy,w2,w3,wu,wU,w17,w2U],0x101901001901a010001800419010103001a0401000407a07a07a07a049d07a07a),
([w0,wy,w2,w3x,w3,wu,wU,w2U],0x100001af0000000069000001000069002cc0003a02cc029d),
([w0,wy,w2,w3,wu,wU,w2U,w3y],0x1000000001af0005801d01d05800000001d01de0001de049e01de0),
([w0,wy,w2,w3,w1a,wu,wU,w2U],0x10000000010000000000000000002c00),
([w0,wy,w2,w3,w3z,wu,wU,w2U],0x100000000190000000000000000002c00),
([w0,wy,w2,w3,wu,w3B,wU,w2U],0x105000000019001a004b00303000001904b0003a01df01df49f0191df0),
([w0,wy,w2,w3,wu,wU,w2U,w3C],0x1000500000010702a02a02a0702a0000002a01e80001e8019e019e1e80),
([w0,w1,w2,w3,w39,wu,wU,w2U],0x1000300000000000000000000001e000),
([w0,w1,w2,w3,wu,wU,w2U,w3F],0x10000000100100000000000001e0001e902c4a800),
([w0,w2W,w1,w2,w3,wu,w13,wU,w2U],0x10000000000000000000000000000000000002cd),
([w0,w2W,w1,w2,w3,wu,wU,w17,w2U],0x100100002800000040004040004000100000400000000018b),
([w0,w2W,w1,w2,w3,wu,wU,w2U,w3y],0x1000000000001d00000000000000001d0000000007b),
([w0,w2W,w1,w2,w3,wu,wU,w1b,w2U],0x1000000001c0280000000006b006b000000300000002c00018c),
([w0,w2W,w1,w2,w3,wu,wU,w2U,w3A],0x100000001c000000000000000000000000002c0002ce),
([w0,w2W,w1,w2,w3,wu,wU,w2U,w3C],0x100000001c0010000000000000000002a0000004a90005f),
([w0,w1,w2,w3,w3G,wu,wU,w2U],0x10002800000000000000000000001e000),
([w0,w1,w2,w3,wu,wU,w3H,w2U],0x1000000000000000000000001e001e904aa00),
([w0,w3v,w1,w2,w16,w3,wu,wU,w2U],0x10000000000000000500000000000790000001eb0001ea),
([w0,w3v,w1,w2,w3,wu,wU,w1b,w2U],0x1000000001c00000000500000000002801b0000002c00018c),
([w0,w1,w3I,w2,w3,wu,wU,w2U],0x101a7000000000000000000000000001e0),
([w0,w1,w3J,w2,w3,wu,wU,w2U],0x10000000000000000000000000001e0),
([w0,w1,wY,w2,w3,wu,wU,w1q,w2U],0x101ec00000002b02b0000002b00000000000002b0000006c02cf0),
([w0,w1,w2,w3,wu,wU,w1q,w2U],0x10202002030102802b02b00404040002b02b02b0402b0406c06c06c06c02cf06c06c),
([w0,w1,wY,w2,w3,wu,wU,w2U,w3K],0x10031ec00000001aa0000001d00000000000001d0000007c02d80),
([w0,w1,w2,w3,wu,wU,w2U,w3K],0x10039039058003901d02e0001d01d01d0001d01d01d01d001d07c007c07c02d807c07c),
([w0,w1,wY,wC,w3,wu,wU,w2U],0x1030000000005d0000001f01f00000000018d00),
([w0,w1,wY,w2,w3,wu,wU,w17,w2U],0x10000000000000000002b0000000000000002d90018b0),
([w0,w1,wY,w2,wu,wU,w17,w2U],0x10480100030104004001aa002b00000404002b0001ed01ed02b1ed02d90),
([w0,w1,wY,w2,w3x,wu,wU,w2U],0x104800000000002e000001c01c0000000004ab00),
([w0,w1,wY,w2,w3,wu,wU,w2U,w3y],0x1003000000000000000028000000000000000007b0),
([w0,w1,wY,w2,w3,w1a,wu,wU,w2U],0x100000000100000000390100000000000590000004ac01ee0),
([w0,w1,wY,w2,w3,w3z,wu,wU,w2U],0x10000000000000000020000000000000000001ef0),
([w0,w1,wY,w2,w3,wu,w3B,wU,w2U],0x1050000000000000300020301a000001f03000480001f900001f84ad0),
([w0,w1,wY,w2,w3,wu,wU,w2U,w3C],0x100050000048010000002a021ec03902070000000002a01fa0001fa02da02a1fa05f2da0),
([w0,w1,w2,w3,wQ,wu,wU,w2U],0x10000000000000005d0006000000004ae00),
([w0,w1,w3L,w2,w3,wu,wU,w2U],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w1s,w2U],0x1060200601b01b02db06020601b0603e0001b01b01b0601b001fb0601fb0601fb01b0),
([w0,w1,w2,w3,wu,wU,w2U,w3M],0x100602dc03f03f060605801d9060000003f03f03f0603f00601fc01fc0601fc03f0),
([w0,w1,wC,w10,w3,wu,wU,w2U],0x10000000000003e0000000000000000),
([w0,w1,wC,w2,w3,wu,wU,w17,w2U],0x1073c0000001fd00002b0002b001d9002000001f004300000000000),
([w0,w1,wC,w2,w3,wu,wU,w2U,w3y],0x1003700000001fd0001d001d0005802db00001f0001d5800000000000),
([w0,w1,wC,w2,w3,wu,w3B,wU,w2U],0x1053c000003c0003005b005b05b0303c02063c001a00001f3c04b30000002dd05b02dd05b05b0),
([w0,w1,wC,w2,w3,wu,wU,w2U,w3C],0x100053c01000700000290029006202dc02007007000700001b80002904af02904c290),
([w0,w1,w2,w3,w3f,wu,wU,w2U],0x100030000000000000000000000000),
([w0,w1,w10,w2,w3,wu,w1v,wU,w2U],0x10000000000003e000000000000000000000000),
([w0,w1,w10,w2,w3,wu,wU,w2U,w3N],0x100000000000003e00000000000000000000000),
([w0,w1,w2,w3,wu,wU,w2U,w3N],0x10000000001002902902900000002a02901e0002904b80290),
([w0,w1,w10,w2,w3,wu,w13,wU,w2U],0x10000000000003e000000000000000000000000),
([w0,w1,w10,w2,w3,wu,wU,w17,w2U],0x104b901000000000003e000100000001f00100000000000),
([w0,w1,w10,w2,w3,wu,wU,w2U,w3y],0x100000000000003e00000000000000000000000),
([w0,w1,w10,w2,w3,wu,wU,w1b,w2U],0x100000000000003e0000000300000000000004ba000),
([w0,w1,w10,w2,w3,w3z,wu,wU,w2U],0x1006800000000000000000000000000000004bb000),
([w0,w1,w10,w2,w3,wu,wU,w2U,w3A],0x10000068000000003e000000000000000000004bc03f00),
([w0,w1,w10,w2,w3,wu,wU,w2U,w3C],0x10000000001000029000000000000000000004bd000),
([w0,w1,w2,w3,w3O,wu,wU,w2U],0x100030000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w3P,w2U],0x10000000000002902900000000001e002904be0290),
([w0,w1,w3w,w2,w3,w1a,wu,wU,w2U],0x10002d00000000000000000300000000000004bf000),
([w0,w1,w3w,w2,w3,wu,wU,w1b,w2U],0x10000002d000001b000000000300000000000004c801b00),
([w0,w1,w2,w3Q,w3,wu,wU,w2U],0x1000000000000000000000000001e00),
([w0,w1,w2,w12,w3,wu,wU,w1x,w2U],0x10707000000007d028000000000000000000000002de00),
([w0,w1,w2,w3,wu,wU,w1x,w2U],0x102020000028020200000001c01c01c001c0018e018e018e018e02de018e0),
([w0,w1,w2,w12,w3,wu,wU,w2U,w3R],0x1001a7000000007d000280000000000000000000002df00),
([w0,w1,w2,w3,wu,wU,w2U,w3R],0x100000000000000000000001fe0001fe02df01fe0),
([w0,w1,w2,w12,w3,wu,wU,w17,w2U],0x10000000000000200000000000000000000018b00),
([w0,w1,w2,w12,w3,wu,wU,w2U,w3y],0x100300000000000280000000000000000000007b00),
([w0,w1,w2,w12,w3,wu,w3B,wU,w2U],0x10500000000000201a000000005b1a0001c01a0000001ff0001f84c900),
([w0,w1,w2,w12,w3,wu,wU,w2U,w3C],0x10005000070007d07007000000007070007000028800028802e805f2e802880),
([w0,w1y,w2,w3,wu,wU,w2U],0x100000000000000000004ca00),
([w0,w1,w3l,w2,w3,wu,wU,w2U],0x102e900000018f018f0006060000000000000000),
([w0,w1,w3l,w3,wu,wU,w2U],0x10000000606000000000002a900),
([w0,w1,w2,w3,wu,w3S,wU,w2U],0x10000000000060000000000000004cb00),
([w0,w1,w2,w3,wu,w13,wU,w2U,w3C],0x10000000000000007d00002e900000000000004c0000),
([w0,w1,w2,w16,w3,wu,wU,w2U,w3T],0x10000000001800000000000000000000000002ea00),
([w0,w1,w2,w3,wu,wU,w2U,w3T],0x1000000000180028a028a028a000000001c028900028902ea02890),
([w0,w1,w2,w16,w3,wu,wU,w17,w2U],0x10000000000000000000000000000000004cc018b00),
([w0,w1,w2,w16,w3,wu,wU,w2U,w3y],0x100000000000000000000000000000000007b00),
([w0,w1,w2,w16,w3,w3z,wu,wU,w2U],0x10000000000000000000790000000000000001ef00),
([w0,w1,w2,w16,w3,wu,wU,w2U,w3C],0x10000000001800000007900000290000000000004cd05f00),
([w0,w1,w3n,w2,w3,wu,wU,w17,w2U],0x1000003000000003e000002b002b00000100000000000),
([w0,w1,w3n,w2,w3,wu,wU,w2U],0x1010303000003e00002b00000404000000004ce00),
([w0,w1,w2,wu,wU,w17,w2U,w3y],0x10000180000000000201fd0000000000000),
([w0,w1,w2,w3,w1a,wu,wU,w17,w2U],0x104a0100002d010000000000100040100590010000000004cf00),
([w0,w1,w2,w3,wu,wU,w17,w1b,w2U],0x10020202000002d02d000000003020000406b02800000018c00001da0),
([w0,w1,w2,w3,w3U,wu,wU,w17,w2U],0x10000002d00020000180000300040300001a00000000000),
([w0,w1,w2,w3,w3U,wu,wU,w2U],0x107002d000000000000000000000002c00),
([w0,w1,w2,w3,wu,wU,w17,w2U,w3A],0x100000000000000000030000400000000000000),
([w0,w1,w2,w3,wu,wU,w17,w2U,w3C],0x10000000100702101800018004001010010420001010000000000),
([w0,w1,w2,w3,wu,w17,w2U,w3C],0x100002100018000010006f0010001a006f0000000),
([w0,w1,w2,w3,wu,wU,w2U,w3V],0x1000000000000020700000000000000),
([w0,w1,w2,w3,w3W,wU,w2U],0x1000000006000000000004d800),
([w0,w1,w2,w3,wu,wU,w3X,w2U],0x10000010100000018a0218a00000000006d06d06d02eb06d0),
([w0,w1,w2,w3,wu,w3X,w2U],0x10000000018a0000000006d06d02eb06d0),
([w0,w1,w2,w3x,w3,w1a,wu,wU,w2U],0x100004a0002e000001001000002ed000000690059000002ec001ee02ec0),
([w0,w1,w3Y,w2,w3,wu,wU,w2U,w3y],0x10030058000000000000002800000005800000000000),
([w0,w1,w3Y,w2,w3,wu,wU,w2U],0x1039030300001d00001d0000001d01d000000004d900),
([w0,w1,w2,w3,w1a,wu,wU,w2U,w3y],0x10000002d0000002e0000300001d000000000000004db04da0),
([w0,w1,w2,w3,wu,wU,w1b,w2U,w3y],0x100000000002d000000300000000000000000001ad0),
([w0,w1,w2,w3,wu,wU,w2U,w3y,w3A],0x10000000068000000000302b8000000000000000000),
([w0,w1,w2,w3,w3Z,wu,wU,w2U,w3y],0x10000000000002e00005800000000000000000000),
([w0,w1,w2,w3,w3Z,wu,wU,w2U],0x100680000000000000000000000002c00),
([w0,w1,w2,w3,wu,wU,w2U,w3y,w3C],0x1000000000002e000001d803901d8000000000000000000),
([w0,w1,w2,w3,wu,w40,wU,w2U,w3y],0x10000000000002e000030001d00000000000007b0000),
([w0,w1,w2,w3,wu,w40,wU,w2U],0x1000000001800304dd0003030000000001e004dc00),
([w0,w1,w2,w3,w1a,wu,w1O,wU,w2U],0x1004a0002d002ee0000000000000000000000000002c00),
([w0,w1,w2,w3,wu,w1O,wU,w2U],0x1000000000000000000000000002ad00),
([w0,w1,w2,w3,w1a,wu,wU,w2U,w41],0x10000002d0000000002ee00000000000000000002c00),
([w0,w1,w2,w3,wu,wU,w2U,w41],0x10000002d0104a01000000005900059001b90001b901b92ae01b90),
([w0,w1,w2,w3,w1a,wu,wU,w2U,w3C],0x10000002d00000001000000029000000000000004de00),
([w0,w42,w2,w3,wu,wU,w2U],0x100000000000000000001db00),
([w0,w1,w1R,w2,w3,wu,wU,w2U],0x10370000001b01b000601b00001b01b0001b00000000),
([w0,w1,w1R,w3,wu,wU,w2U],0x100000006060001b01b001b01b00001a800),
([w0,w1,w2,w1T,w3,wu,wU,w2U],0x10280000000000000001c01c0000000001e00),
([w0,w1,w2,w3,wu,w3B,wU,w1b,w2U],0x1005000000000030030003001b0000006b000000018c004df00),
([w0,w1,w2,w3,wu,wU,w1b,w2U,w3C],0x1000005002d0002d00028020000700000000000004c0004e805a0),
([w0,w1,w2,w3,wu,w43,wU,w2U],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w44,w2U],0x10000000000000000000000028b0028b02af028b0),
([w0,w45,w2,w3,wu,wU,w2U],0x100000000000000000002ba00),
([w0,w1,w46,w2,w3,wu,wU,w2U],0x103c70000003f00003f0600003f03f00000000000),
([w0,w1,w2,w47,w3,wu,wU,w2U],0x10280000000000000001c01c0000000001e00),
([w0,w1,w2,w3,wu,wU,w2U,w3A,w3C],0x1000000068000002800000700000000000004c00004e905a0),
([w0,w1,w2,w3,wu,w48,wU,w2U],0x100000000000600006000004a04a000004ea00),
([w0,w1,w2,w3,wu,wU,w49,w2U],0x1000000300000004f030000000001e0006a00),
([w0,w1,w2,wu,wU,w49,w2U],0x10000000004f04f00000006a002ef06a2ef0),
([w0,w1,w2,w3,wU,w4a,w2U],0x1000000000600000000004eb00),
([w0,w4b,w1,w2,w3,wu,wU,w2U,w3C],0x1000000028001000000000000000000290000005e01e9005f),
([w0,w4b,w2,w3,wu,wU,w2U,w3C],0x100050000280020702a02a02a0702a00000702a06e0006e05e05e6e05e),
([w0,w4b,w2,w3,wu,wU,w2U],0x106e0000000000000006e06e06e05e00),
([w0,w1,w4c,w2,w3,wu,wU,w2U,w3C],0x100050000001002900000000000000000000004ec02900),
([w0,w1,w4c,w2,w3,wu,wU,w2U],0x100000002903e0002900000000000000000),
([w0,w1,w2,w4d,w3,wu,wU,w2U,w3C],0x1000500001802e01807000280004ed000002902800000001ba0001ba01ab05f1ab01ba0),
([w0,w1,w2,w4d,w3,wu,wU,w2U],0x101ba0002e018000000000001c01c000000001ab01e00),
([w0,w1,w2,w3,wu,wU,w2U,w3C,w3V],0x10000000000001800001020000000000000000000),
([w0,w1,w2,w3,w4e,wu,wU,w2U,w3C],0x1000502d00000000010000001029000000000000002f804ee0),
([w0,w1,w2,w3,w4e,wu,wU,w2U],0x1006802d00004a010000000000000000002f800),
([w0,w1,w2,w3,wu,wU,w2U,w3C,w4f],0x10000005002d000280002007060000000000004c000004ef05a0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D8 : List StD := ([
([w0,w1,w2,w3,wu,w1m,w2U,w3C],0x10000000000000000000000000039e06f0),
([w0,w1,w2,w3,wu,w35,w2U,w3C],0x10000000000000000000000000029803b0),
([w0,w1,w2,w3,wu,wU,w2U,w4g],0x10000000000000000000000000029903b0),
([w0,w1,w2,w3,wu,wU,w3E,w3C],0x10000000001a0000000000000000029a03b0),
([w0,w1,w2,w3,w4h,wu,wU,w2U],0x10000000000000000000004e0000004e0),
([w0,w2,w3,wL,wu,wU,w2U,w3E],0x10000000019019003a8001900000000000019001939f0),
([w0,wy,w2,wL,wu,wU,w17,w2U],0x1001900000001800040040401900400040000000),
([w0,wy,w2,wL,wu,wU,w2U,w3y],0x10000000000038000380000000380000000),
([w0,wy,w2,w3,w4i,wL,wu,wU,w2U],0x10000000000000000000000000000000001ca029b00),
([w0,wy,w2,w3,w4i,wu,wU,w2U],0x10000000018000004e0000000000003a029b04e0),
([w0,wy,w2,w3,wu,wU,w4j,w2U],0x100190000000000004040190040000000000),
([w0,wy,w2,w3,wu,wU,w2U,w4k],0x1000000000000003800000000000000),
([w0,wy,w2,w3,wL,wu,wU,w2U,w3C],0x10005000000190000190000000000000000000003a900),
([w0,w2,w3,wu,wU,w35,w2U,w3E],0x1000000000000019000000000000003aa0),
([w0,wy,w2,w3,wu,w35,w2U,w3C],0x100000000019000003b00000000000029803b0),
([w0,wy,w2,w3,wu,wU,w2U,w4g],0x1000000000000003b00000000000029903b0),
([w0,wy,w2,w3,wu,wU,w3E,w3C],0x100050000001a000003b00000000000029a03b0),
([w0,wy,w2,w3,wu,w4l,wU,w2U],0x10500000000000004b00000000003a003ab04b0),
([w0,w2,w4m,w3,wu,wU,w2U],0x104d0000004d04d000000001cb01cb0001cb0),
([w0,wy,w2,w3,wu,wU,w1q,w2U],0x101010000000000000004040040003a000040),
([w0,wy,w2,w3,wu,wU,w2U,w3K],0x10010390000001000000003800038000000038193ac0),
([w0,wy,wY,wC,w3,wU,w2U],0x10300000000000000000000),
([w0,wy,wY,w2,wu,wU,w17,w2U],0x10480100000000010000004000040000043ad00),
([w0,wy,wY,w2,w3,wu,wU,w2U,w3C],0x1000500000010000005d010390100000000004d0000003ae019e0),
([w0,wy,wC,w10,w3,wu,wU,w2U],0x10000000000003e0000000000000000),
([w0,wy,wC,w10,w3,wU,w2U],0x1000000000000000000000),
([w0,wy,wC,w2,w3,wU,w17,w2U],0x101010010004000000000040040400000000),
([w0,wy,wC,w2,w3,wU,w2U,w3y],0x1003100001003800000000380003803800000000),
([w0,wy,wC,w2,w3,w3B,wU,w2U],0x1053c00000307f007f0300063c000004b3c007f000029c029c07f07f0),
([w0,wy,wC,w2,w3,wU,w2U,w3C],0x100053c0100100780006000003b03b03b00780019f0003af0780780),
([w0,wy,w2,w3,w3f,wu,wU,w2U],0x10000000000000000000000000000),
([w0,wy,w2,w3,wu,wU,w2U,w3N],0x1000000000000000000000000003b80780),
([w0,wy,w2,w3,w3O,wu,wU,w2U],0x10000000000000000000000000000),
([w0,wy,w2,w3,wu,wU,w3P,w2U],0x100000000019000000000000000003b90780),
([w0,wy,w2,w3,wu,wU,w1x,w2U],0x1007000000000000000000000003ba000),
([w0,wy,w2,w3,wu,wU,w2U,w3R],0x100000000000000000000000003bb000),
([w0,wy,w2,w3,w4h,wu,wU,w2U],0x10000000000000000000004e0000004e0),
([w0,wy,w2,w3,wu,wU,w2U,w3T],0x1000000000180003bd0000000000000003bc0),
([w0,wy,w3n,w2,w3,wu,wU,w2U],0x1000000003e0001000000004004000003be00),
([w0,wy,w2,wu,wU,w17,w2U,w3y],0x100001800000001000010000000000000),
([w0,wy,w2,w3,wu,w17,w2U,w3C],0x10001900001800000001010101a019001900000190190190),
([w0,wy,w2,w3,wu,wU,w2U,w3V],0x100000000000000100000000000000),
([w0,wy,w2,w3,w4n,wu,wU,w2U],0x1000001000000000000100006900000069029d),
([w0,w2,w3,w4n,wu,wU,w2U],0x100000100000006900690001cc001cc001cc),
([w0,wy,w2,w3,wu,wU,w3X,w2U],0x1000000000000018900001010000001880001880),
([w0,wy,w2,w3,wu,w3X,w2U],0x10000000018900001000189001880001880188),
([w0,wy,w3Y,w2,w3,wu,wU,w2U],0x1000001003800000100000003800000003bf00),
([w0,wy,w2,w3,wu,w40,wU,w2U],0x10000000018000000300000000003a003c801990),
([w0,wy,w2,w3,wu,w1O,wU,w2U],0x1000000000000000000000000002c00),
([w0,wy,w2,w3,wu,wU,w2U,w41],0x1000000000000000000000000002c00),
([w0,wy,w2,w3,wu,w43,wU,w2U],0x10000000000000000000000000000),
([w0,wy,w2,w3,wu,wU,w44,w2U],0x100000000019000000000000000002c00),
([w0,wy,w2,w3,wu,wU,w4o,w2U],0x10050000000000004b0000001904b000001cd04b0),
([w0,w2,w3,wu,wU,w4o,w2U],0x10050000001901901a004b04b0303000029e01cd01cd29e),
([w0,wy,w2,w3,wu,wU,w49,w2U],0x100000000001a0000303000000003a00029f00),
([w0,wy,w2,wu,wU,w49,w2U],0x1000001a0003019a030000019a0029f002a802a80),
([w0,w4p,w2,w3,wu,wU,w2U,w3C],0x100050000001000003b0000000000003c903b0),
([w0,wy,w4c,w2,w3,wu,wU,w2U],0x10000000000000000000000000000),
([w0,wy,w2,w4d,w3,wu,wU,w2U,w3C],0x1000500001800180000000000000000000000003ca000),
([w0,w1,w2,w3,wu,wU,w3F,w3A],0x1000000000000000000000000002c00),
([w0,w2W,w1,w3l,w3,wu,wU,w2U],0x1000000000000000000006000000002a9),
([w0,w2W,w1,w1R,w3,wu,wU,w2U],0x1000002800000001b001b00000301b000001c80001a8),
([w0,w1,w2,w3,wu,w3H,w1b,w2U],0x1000000000000000000000000002c00),
([w0,w1,w2,w3,w4q,wu,wU,w2U],0x100000000000000000000000001e000),
([w0,w3v,w1,w1R,w3,wu,wU,w2U],0x1000000000005000000002806000001c80001a8),
([w0,w1,w2,w3,wu,wU,w4r,w2U],0x1020200000000000000000000000000),
([w0,w1,w2,w3,wu,w4r,w2U],0x10200000000000000000000),
([w0,w1,w2,w3,wu,wU,w2U,w4s],0x100201a70000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w4s],0x101a700000000000000000000),
([w0,w1,w2,w3,wu,wU,w2U,w4t],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w4t],0x1000000000000000000000),
([w0,w1,w2,w3,wu,wU,w1q,w2U,w3K],0x1002003000000000000000005d000000000000003cb0),
([w0,w1,wY,w2,w3,wu,w1q,w2U,w3C],0x10000000000000005d00000000000006f0000001ce02aa0),
([w0,w1,w2,w3,wu,w1q,w2U,w3C],0x10005000018000000000200010000001ce02aa01ce0),
([w0,w1,w2,w3,wu,wU,w2U,w4u],0x100000001a9000000000200010000001a903cc01a90),
([w0,w1,wY,w2,w3,wu,wU,w3K,w3C],0x100050000001aa0000005d00000000000003cd0000001cf02ab0),
([w0,w1,wC,w3,wu,wU,w2U,w3K],0x1000000000000000000038000000000),
([w0,w1,w2,wu,wU,w17,w2U,w3K],0x1004802e001000000000000000100000000),
([w0,w1,w2,w3,wu,wU,w3K,w3C],0x10003900002e01d801000000039000390000001cf02ab01cf0),
([w0,w1,wY,wC,wu,wU,w17,w2U],0x107e0000000000000000004000000000),
([w0,w1,wY,wC,w3,wu,wU,w2U,w3C],0x10005000000000000000000000000000000000),
([w0,w1,wY,w2,wu,w17,w2U,w3C],0x100480480000000001aa000010001006f0000003ce0),
([w0,w1,wY,w2,wu,wU,w3X,w2U],0x100480000000002e00000001c000000002ac00),
([w0,w1,wY,w2,wu,w3X,w2U],0x10480000002e00001c01c00000002ac00),
([w0,w1,w2,w3,wu,w4v,wU,w2U],0x1003900000000000000000000000000),
([w0,w1,wY,w2,wu,w1O,wU,w2U],0x10000000000000000000000000002ad0),
([w0,w1,wY,w2,w3,wu,wU,w2U,w41],0x100000000000000003903900000000000590000003cf02ae0),
([w0,w1,w2,w3,wu,w4w,wU,w2U],0x100020000000000000000000000000),
([w0,w1,wY,w2,w3,wu,wU,w44,w2U],0x100000000000000000202000000000000000002af0),
([w0,w1,w2,w3,wu,wU,w4x,w2U],0x100500000000000030004800300001e3d800000),
([w0,w1,wY,w2,wu,wU,w49,w2U],0x100000000003000201a000003000000006a3d90),
([w0,w4b,wY,w2,w3,wu,wU,w2U,w3C],0x1000500000010000005d0203902000000000070000003da05e0),
([w0,w1,wY,w2,w4d,wu,wU,w2U,w3C],0x10005000000480000003e01802e0180029000000000000003db01ab0),
([w0,w1,w2,w3,wu,wU,w2U,w4y],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,w1s,w17,w2U],0x1001ac00000200001ac000000001ac000000000),
([w0,w1,w2,w3,wu,wU,w3M,w3y],0x10000000001d900000000002b8000000000),
([w0,w1,wC,w3,wu,wU,w2U,w3N],0x10000000000000000000000000000),
([w0,w1,wC,w2,w3,wu,w17,w2U,w3C],0x10003c000000000006f001ac000000000100000000000),
([w0,w1,wC,w2,wu,wU,w49,w2U],0x1003c000004f03004f03c01a0200000019a300003dc004f04f04f0),
([w0,w1,w2,w3,wu,wU,w3N,w3y],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,w4z,wU,w2U],0x1000000000000000000000000003dd00),
([w0,w1,w2,w3,wu,w4A,wU,w2U],0x1000000000000000000000000003de00),
([w0,w1,w2,w3,wu,wU,w2U,w4B],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,w1x,w2U,w3C],0x10005000018000000000200070000002b903df02b90),
([w0,w1,w2,w3,wu,wU,w2U,w4C],0x1000000000000000000000000003e903e80),
([w0,w1,w2,w3,wu,wU,w4D,w2U],0x100000000000000000001a00001e3ea00000),
([w0,w1,w2,w12,wu,wU,w49,w2U],0x100000000020000004f1a00001a00000006a3eb00),
([w0,w1y,w2,w3,wu,wU,w2U,w3C],0x10000000000000000000000000000),
([w0,w1,w3l,w3,wu,wU,w2U,w3C],0x100000000000600000000000000000),
([w0,w1,w2,w3,wu,wU,w2U,w4E],0x10000000000000000000000000000),
([w0,w4b,w2,w3,wu,w13,wU,w2U],0x1000000000000000000000000002c00),
([w0,w1,w2,w3,wu,w4F,wU,w2U],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,w4G,wU,w2U],0x10000000000000000000000000000),
([w0,w4b,w2,w16,w3,wu,wU,w2U],0x100000182f000000000000000000003ec05e04e0),
([w0,w1,w2,w3,wu,wU,w2U,w4H],0x1001a9000000000003e0000001000000000),
([w0,w1,w3Y,w2,wu,wU,w17,w2U],0x100000000000000000001000000000),
([w0,w42,w2,w3,wu,wU,w17,w2U],0x10202000000000040000040000001db00001da0),
([w0,w1,w1R,w3,wu,wU,w17,w2U],0x102020000000000000001b0280000000000),
([w0,w1,w2,w1T,wu,wU,w17,w2U],0x1020200000000000000001c0000000000),
([w0,w1,w2,w3,wu,wU,w1x,w2U],0x100200000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w2U,w4I],0x10000000000000000000000000000),
([w0,w45,w2,w3,wu,wU,w17,w2U],0x100190000000000400000400040002ba00001da0),
([w0,w1,w2,w3,wu,wU,w4J,w2U],0x10000000000000000000000000000),
([w0,w4b,w2,w3,wu,wU,w17,w2U],0x102f02f00002000182f000404004004040400005e002f02f0404),
([w0,w4b,w2,w3,wu,w17,w2U,w3C],0x1002f02f02000182f0000100001000010000002f02bb02f02bb),
([w0,w1,w2,w3,w1a,wu,w3X,w2U],0x100004a0002e000000018a000001890000002bc002bc0),
([w0,w1,w2,w3,w4K,wu,w3X,w2U],0x100004a0002e000000018a000001890000002bd002bd0),
([w0,w1,w2,w3,wu,w4L,wU,w2U],0x100000002e000000000000000000003ed0),
([w0,w1,w2,w3,wu,wU,w4M,w2U],0x10200000000002000000001000000000),
([w0,w42,w2,w3,wu,wU,w2U,w3y],0x1000000000003800000000000000001ad0),
([w0,w1,w1R,w3,wu,wU,w2U,w3y],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w4N,w2U],0x10000000000000000000000000001ad0),
([w0,w45,w2,w3,wu,wU,w2U,w3y],0x1000000000003800000000000000001ad0),
([w0,w1,w2,w47,wu,wU,w2U,w3y],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w2U,w3R],0x10000000000000000000000000000),
([w0,w1,w2,w3,wu,wU,w4O,w2U],0x1000000000000000000000000002c00),
([w0,w4b,w2,w3,wu,wU,w2U,w3y],0x100000000000380000000000000002f0380),
([w0,w1,w2,w3,wu,w40,w2U,w3C],0x10000000000003ee0000000000000000),
([w0,w1,w2,w3,wu,wU,w2U,w3T],0x10000000000000000000000000000),
([w0,w4P,w2,w3,wu,wU,w2U,w41],0x10000000100000000000000000002c00),
([w0,w42,w2,w3,wu,w3B,wU,w2U],0x105000000001a0000000006b0000001db003ef01990),
([w0,w42,w2,w3,wu,wU,w2U,w3C],0x100050000002000000000000000003f805a0),
([w0,w1,w1R,w3,wu,w3B,wU,w2U],0x10500000000300001b000001b0000001a8003fa03f90),
([w0,w1,w1R,w3,wu,wU,w2U,w3C],0x1000502d0000020060000000000000003fb05a0),
([w0,w1,w2,w3,wu,wU,w2U,w4Q],0x10000000000000000000000000000),
([w0,w1,w2,wu,wU,w49,w1b,w2U],0x1000300000000030000000000003fc0000),
([w0,w4b,w2,w3,wu,wU,w1b,w2U],0x1000000002802000000000000000002c00),
([w0,w4R,w2,w3,wu,wU,w44,w2U],0x10000000002f000000000000000002c00),
([w0,w45,w2,w3,wu,wU,w2U,w3C],0x100000000019000000000000000003fd05a0),
([w0,w1,w2,w3,wu,wU,w4S,w2U],0x100200000000000000001c0000000000),
([w0,w4b,w2,w3,wu,wU,w2U,w3A],0x100000002800000000000000000002c00),
([w0,w1,w2,w3,wu,w48,w2U,w3C],0x1000000000000000000000000003fe00),
([w0,w1,w2,w3,wu,wU,w2U,w41],0x1000000000000000000000000002c00),
([w0,w1,w4T,w2,wu,wU,w49,w2U],0x100000000003000201a000003000000006a3ff0),
([w0,w1,w2,w4U,wu,wU,w49,w2U],0x100000000020000004f1a00001a00000006a48800),
([w0,w4b,w4c,w2,w3,wu,wU,w2U],0x10000010000000002f0000000000048903b00),
([w0,w4b,w2,w4d,w3,wu,wU,w2U],0x1052f0002e0182f070028000000000007000002be019d019d02be019d),
([w0,w4b,w2,w3,wu,wU,w2U,w3V],0x10000000000010000000000000002f02f0),
([w0,w4b,w2,w3,wu,wU,w2U,w4f],0x100000002800200700000000000000048a01c90),
([w0,w1,w2,w4d,w3,w4e,wu,wU,w2U],0x10500000001800004a00000000000000000000048b000),
([w0,w4V,w2,w3,wu,wU,w2U,w3C],0x10000000000000000000000000000),
([w0,w4W,w2,w3,wu,wU,w2U,w3C],0x1000500000020000000000000000048c05a0),
([w0,w1,w4X,w3,wu,wU,w2U,w3C],0x1000502d00000200600000000000000048d05a0),
([w0,w1,w2,w4Y,wu,wU,w2U,w3C],0x10005000000200600000000000000048e05a0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D7 : List StD := ([
([w0,w2,w3,wL,wu,wU,w3E,w3C],0x1000500000019000019000000000000002ff0),
([w0,w2,w3,wL,wu,w4l,wU,w2U],0x1050000004a000000000000000000003880),
([w0,wy,w2,w3,wu,w4Z,w2U],0x100000000028f000000000000),
([w0,wy,w2,w3,w50,wu,wU,w2U],0x10500000001800000000000000000038900),
([w0,w2,w3,wu,w35,w3E,w3C],0x100000000019000003b00000038a03b),
([w0,w2,w3,wu,w4l,w35,w2U],0x1000000000000004b00000038b0199),
([w0,wy,w2,wu,wU,w51,w2U],0x1000000000019a00000000000),
([w0,wC,w4m,w3,wU,w2U],0x104d0004d04d0000000000),
([w0,w2,w4m,wu,wU,w17,w2U],0x100100000004d0000000000004),
([w0,wy,wC,w3,wU,w2U,w3K],0x10003900010000003800380000000),
([w0,wy,wY,wC,wU,w17,w2U],0x107e010000010000040004000000),
([w0,wy,wY,wC,w3,wU,w2U,w3C],0x100050001000000390000000004d0000000),
([w0,wy,wC,w3,wU,w2U,w3N],0x1000000000000000000000),
([w0,wC,w2,w3,wU,w4o,w2U],0x10053c0000019b019b00300000000038c019b019b),
([w0,wy,wC,w2,wU,w49,w2U],0x1003c0019c0300000000019c00038d0019c019c0),
([w0,w4p,w2,w4d,w3,wu,wU,w2U],0x1050000180004a0000000000000000038e000),
([w0,w1,w2,w3,wu,w1q,w3K,w3C],0x10000000000000005d00000000000038f0),
([w0,w1,wC,wu,wU,w17,w2U,w3K],0x1007e02e00000000000000000100000000),
([w0,w1,wC,w3,wu,wU,w3K,w3C],0x1000000000000000000039000000000),
([w0,w1,w2,wu,w17,w3K,w3C],0x1002e04800000000100010000000),
([w0,w1,wY,wC,wu,w17,w2U,w3C],0x10007e00000000000000001000000000),
([w0,w4b,wY,w2,w4d,wu,wU,w2U],0x1050000480000002e018000000000700000398019d0),
([w0,w4b,w3l,w3,wu,wU,w2U],0x100000000000000000002f00),
([w0,w4b,w2,w3,wu,w40,w2U],0x100002f0000000000000002f028f0),
([w0,w42,w2,wu,wU,w49,w2U],0x1000000000000000003990001990),
([w0,w1,w1R,wu,wU,w49,w2U],0x10000000000000000039b00039a0),
([w0,w4b,w1R,w3,wu,wU,w2U],0x1000002000000000000001c800),
([w0,w4b,w4X,w3,wu,wU,w2U],0x10000020000000000000039c01c90),
([w0,w4b,w2,w4Y,wu,wU,w2U],0x10000020000000000000039d01c90)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
noncomputable def b19_D6 : List StD := ([
([w0,w2,w3,w50,wu,wU,w3E],0x1050000000180000000000002fe0),
([w0,wC,w4m,wU,w17,w2U],0x100100004d000000000),
([w0,w1,wC,wu,w17,w3K,w3C],0x10007e0000000000010000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
def b19_D5 : List StD := []
theorem b19_I5 : LevelN false b19_T 5 b19_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b19_C6x0 : levelOK false b19_T b19_t 5 (b19_D5.map Prod.fst) ((b19_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I6 : LevelN false b19_T 6 b19_D6 := levelStep b19_B b19_W b19_I5 (chunks 16 b19_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b19_C7x0 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C7x1 : levelOK false b19_T b19_t 6 (b19_D6.map Prod.fst) ((b19_D7.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I7 : LevelN false b19_T 7 b19_D7 := levelStep b19_B b19_W b19_I6 (chunks 16 b19_D7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C7x0
  · exact b19_C7x1
  ))
set_option maxRecDepth 100000 in
theorem b19_C8x0 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x1 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x2 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x3 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x4 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x5 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x6 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x7 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x8 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x9 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C8x10 : levelOK false b19_T b19_t 7 (b19_D7.map Prod.fst) ((b19_D8.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I8 : LevelN false b19_T 8 b19_D8 := levelStep b19_B b19_W b19_I7 (chunks 16 b19_D8 11 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C8x0
  · exact b19_C8x1
  · exact b19_C8x2
  · exact b19_C8x3
  · exact b19_C8x4
  · exact b19_C8x5
  · exact b19_C8x6
  · exact b19_C8x7
  · exact b19_C8x8
  · exact b19_C8x9
  · exact b19_C8x10
  ))
set_option maxRecDepth 100000 in
theorem b19_C9x0 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x1 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x2 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x3 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x4 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x5 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x6 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x7 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x8 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C9x9 : levelOK false b19_T b19_t 8 (b19_D8.map Prod.fst) ((b19_D9.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I9 : LevelN false b19_T 9 b19_D9 := levelStep b19_B b19_W b19_I8 (chunks 16 b19_D9 10 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C9x0
  · exact b19_C9x1
  · exact b19_C9x2
  · exact b19_C9x3
  · exact b19_C9x4
  · exact b19_C9x5
  · exact b19_C9x6
  · exact b19_C9x7
  · exact b19_C9x8
  · exact b19_C9x9
  ))
set_option maxRecDepth 100000 in
theorem b19_C10x0 : levelOK false b19_T b19_t 9 (b19_D9.map Prod.fst) ((b19_D10.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_C10x1 : levelOK false b19_T b19_t 9 (b19_D9.map Prod.fst) ((b19_D10.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I10 : LevelN false b19_T 10 b19_D10 := levelStep b19_B b19_W b19_I9 (chunks 16 b19_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C10x0
  · exact b19_C10x1
  ))
set_option maxRecDepth 100000 in
theorem b19_C11x0 : levelOK false b19_T b19_t 10 (b19_D10.map Prod.fst) ((b19_D11.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I11 : LevelN false b19_T 11 b19_D11 := levelStep b19_B b19_W b19_I10 (chunks 16 b19_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C11x0
  ))
theorem b19_L : LowN false b19_R b19_T 12 := lowSearch b19_B b19_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b19_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b19_T
theorem graph_proper : proper graph := (baseOK_ok b19_B).prop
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
  have b := baseOK_ok b19_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b19_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b19_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282366920915489168660652286692818944 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 2]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.and, [9, 6]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [16, 17]⟩]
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
  exact excludes b19_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b6_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_100548__k12

theorem PEqualNP.Outside.V_meta_100548__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920915489168660652286692818944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920915489168660652286692818944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_100548__k12.wg, 18⟩, PEqualNP.Outside.V_meta_100548__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_100548__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_100548__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
