import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86135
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

def hiM : Nat → Nat
  | 0 => 0x22222222222222222222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f000f000f000f000f0
  | 3 => 0x0000ff000000ff000000ff000000ff00
  | _ => 0x00000000ffff000000000000ffff0000
def loM : Nat → Nat
  | 0 => 0x44444444444444444444444444444444
  | 1 => 0x30303030303030303030303030303030
  | 2 => 0x0f000f000f000f000f000f000f000f00
  | 3 => 0x00ff000000ff000000ff000000ff0000
  | _ => 0x0000ffff000000000000ffff00000000
def keM : Nat → Nat
  | 0 => 0x99999999999999999999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00ff00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ffff0000ffff0000ff
  | _ => 0xffff00000000ffffffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 128 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 128 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def sigL (l : List Nat) (r : Row) : Row := l.foldr (fun i r => sig i r) r
theorem sigL_surj (l : List Nat) (hl : ∀ i ∈ l, i < 5) : Function.Surjective (sigL l) := by
  induction l with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons i l ih =>
    have hi : i < 5 := hl i (by simp)
    have ih' := ih (fun j hj => hl j (by simp [hj]))
    intro r
    obtain ⟨r', hr'⟩ := ih' (sig i r)
    exact ⟨r', by change sig i (sigL l r') = r; rw [hr', (swap_facts ⟨i, hi⟩ r).2]⟩
theorem permN_ok (l : List Nat) (hl : ∀ i ∈ l, i < 5) (v : Nat) : W (permN l v) = rename (sigL l) (W v) := by
  induction l generalizing v with
  | nil =>
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    have hi : i < 5 := hl i (by simp)
    have ih' := ih (fun j hj => hl j (by simp [hj])) (swapN i v)
    change W (permN l (swapN i v)) = _
    rw [ih', swap_ok i hi v]
    apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]; rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  obtain ⟨hl, heq⟩ := hT
  intro k' hk run
  have r2 := live_rename run (sigL l) (sigL_surj l hl)
  rw [←permN_ok l hl T, Nat.eq_of_beq_eq_true heq] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigL l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, permN_ok l hl]
  rw [this]
  exact r2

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
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (List Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.2
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 500 then (match t.seps[i]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 2500 then (match t.cuts[i-500]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 5000 then (match t.kws[i-2500]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-5000]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2) ||
  next.any (beqL (kidN rest a b z kk.1 kk.2))
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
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
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (symOK T) = true := h.2.2.2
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
  obtain ⟨x,hx⟩ := allZip_ok hz p hp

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
    rcases hk with (hk | hk) | hk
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
      cases h1 : Nat.blt i 500
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 2500
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 5000
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-5000]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some l =>
              rw [hg] at hi
              obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
              rw [←kid_fin]
              apply perm_sound l (List.all_eq_true.mp ht.p l (List.mem_of_getElem? hg))
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset := by
                rw [←beqL_ok e]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-2500]? with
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
          cases hg : t.cuts[i-500]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
      · rw [h1,cond_true] at hi
        cases hg : t.seps[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
    · obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hk
      rw [←kid_fin, beqL_ok e]
      exact hn s hs'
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w5 : Nat := 0xffffffff00000000ffffffff00000000
def w6 : Nat := 0x88888888888888888888888888888888
def w7 : Nat := 0xffffffffffff0000ffffffffffff0000
def w8 : Nat := 0x22222222222222222222222222222222
def w9 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w10 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w11 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w12 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w13 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w14 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def w15 : Nat := 0xffff8888ffff8888ffff8888ffff8888
def w16 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w17 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w18 : Nat := 0xff88ff88ff88ff88ff88ff88ff88ff88
def w19 : Nat := 0xffccffccffccffccffccffccffccffcc
def w20 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w21 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w22 : Nat := 0xffff000000000000ffff00000000
def w23 : Nat := 0xfafafafafafafafafafafafafafafafa
def w24 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w25 : Nat := 0x880088008800880088008800880088
def w26 : Nat := 0x70707070707070707070707070707070
def w27 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w28 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w29 : Nat := 0xfff00000fff00000fff00000fff0
def w30 : Nat := 0x44444444444444444444444444444444
def w31 : Nat := 0x77770000777700007777000077770000
def w32 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w33 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w34 : Nat := 0xaaaa8888aaaa8888aaaa8888aaaa8888
def w35 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w36 : Nat := 0xeeee0000eeee0000eeee0000eeee0000
def w37 : Nat := 0xfff00000fff00000fff00000fff00000
def w38 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w39 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w40 : Nat := 0x8888000088880000888800008888
def w41 : Nat := 0x77707770777077707770777077707770
def w42 : Nat := 0xfafafafafafa0000fafafafafafa0000
def w43 : Nat := 0xff330000ff330000ff330000ff330000
def w44 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def w45 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w46 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w47 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w48 : Nat := 0x222a222a222a222a222a222a222a222a
def w49 : Nat := 0x80808080808080808080808080808080
def w50 : Nat := 0x88808880888088808880888088808880
def w51 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w52 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w53 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w54 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc0000
def w55 : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w56 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w57 : Nat := 0xffccffccffcc0000ffccffccffcc0000
def w58 : Nat := 0xffff0088ffff0088ffff0088ffff0088
def w59 : Nat := 0xffff00ccffff00ccffff00ccffff00cc
def w60 : Nat := 0xffffaa88ffffaa88ffffaa88ffffaa88
def w61 : Nat := 0xffffccccffffccccffffccccffffcccc
def w62 : Nat := 0xeeee000000000000eeee
def w63 : Nat := 0xcccc0000cccc0000cccc0000cccc
def w64 : Nat := 0xeeee000000000000eeee00000000
def w65 : Nat := 0xf8f80000f8f80000f8f80000f8f8
def w66 : Nat := 0xfafa0000fafa0000fafa0000fafa
def w67 : Nat := 0xa000a000a000a000a000a000a000a
def w68 : Nat := 0x220022002200220022002200220022
def w69 : Nat := 0x2200220022aaaa002200220022aaaa
def w70 : Nat := 0x440044004400440044004400440044
def w71 : Nat := 0xae00ae00ae00ae00ae00ae00ae00ae
def w72 : Nat := 0xee00aa00ee00aa00ee00aa00ee00aa
def w73 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def w74 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def w75 : Nat := 0xfe00fe00fe00fe00fe00fe00fe00fe
def w76 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa
def w77 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w78 : Nat := 0x222222aa222222aa222222aa222222aa
def w79 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w80 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w81 : Nat := 0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def w82 : Nat := 0x32323232323200003232323232320000
def w83 : Nat := 0x32323232323232323232323232323232
def w84 : Nat := 0x33223322332233223322332233223322
def w85 : Nat := 0x33303330333033303330333033303330
def w86 : Nat := 0x33307770333077703330777033307770
def w87 : Nat := 0x33323332333233323332333233323332
def w88 : Nat := 0x33330000333300003333000033330000
def w89 : Nat := 0x66666666666666666666666666666666
def w90 : Nat := 0x77007700770077007700770077007700
def w91 : Nat := 0x777f777f777f0000777f777f777f0000
def w92 : Nat := 0x8888aaaa8888aaaa8888aaaa8888aaaa
def w93 : Nat := 0xa0eca0eca0eca0eca0eca0eca0eca0ec
def w94 : Nat := 0xaa88aa88aa880000aa88aa88aa880000
def w95 : Nat := 0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w96 : Nat := 0xaaaa2222aaaa2222aaaa2222aaaa2222
def w97 : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w98 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w99 : Nat := 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w100 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w101 : Nat := 0xbbb0bbb0bbb0bbb0bbb0bbb0bbb0bbb0
def w102 : Nat := 0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w103 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def w104 : Nat := 0xeee0eee0eee0eee0eee0eee0eee0eee0
def w105 : Nat := 0xeeee0000eeeeeeeeeeee0000eeeeeeee
def w106 : Nat := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w107 : Nat := 0xeeeeeeeeeeee0000eeeeeeeeeeee0000
def w108 : Nat := 0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w109 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w110 : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w111 : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w112 : Nat := 0xf5f50000f5f50000f5f50000f5f50000
def w113 : Nat := 0xfafac8c8fafac8c8fafac8c8fafac8c8
def w114 : Nat := 0xfafaf8f8fafaf8f8fafaf8f8fafaf8f8
def w115 : Nat := 0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w116 : Nat := 0xfefefefefefeccccfefefefefefecccc
def w117 : Nat := 0xfefefefefefefefefefefefefefefefe
def w118 : Nat := 0xff08ff08ff08ff08ff08ff08ff08ff08
def w119 : Nat := 0xff88ffccff88ffccff88ffccff88ffcc
def w120 : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w121 : Nat := 0xffaaff88ffaaff88ffaaff88ffaaff88
def w122 : Nat := 0xffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8
def w123 : Nat := 0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w124 : Nat := 0xfffafffafffafffafffafffafffafffa
def w125 : Nat := 0xffff00aaffff00aaffff00aaffff00aa
def w126 : Nat := 0xffff2222ffff2222ffff2222ffff2222
def w127 : Nat := 0xffffa8a8ffffa8a8ffffa8a8ffffa8a8
def w128 : Nat := 0xffffaaa0ffffaaa0ffffaaa0ffffaaa0
def s1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by intro s hs; cases hs
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[(3,1),(3,2),(5,1),(5,4),(6,2),(6,4)],[],[])
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGood s1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s1_D3 : List StD := [
([w0,w1,w2],[[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
def s1_D2 : List StD := []
theorem s1_I2 : LevelN true s1_T 2 s1_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C3x0 : levelOK true s1_T s1_t 2 (s1_D2.map Prod.fst) ((s1_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := levelStep s1_B s1_W s1_I2 (chunks 32 s1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C3x0
  ))
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_I3 (by decide +kernel)
def s2_T : Nat := 0xe880e880e880e880e880e880e880e880
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s2_B s1_B s1_L (by decide +kernel)
theorem s2_S1 : SliceN true s2_R s2_T (0xf0f0000000000000f0f0,4,[0,1,3]) := mkSlice (w:=4) s2_B s1_B s1_L (by decide +kernel)
theorem s2_S2 : SliceN true s2_R s2_T (0xcccc000000000000cccc,4,[0,2,3]) := mkSlice (w:=2) s2_B s1_B s1_L (by decide +kernel)
theorem s2_S3 : SliceN true s2_R s2_T (0xaaaa000000000000aaaa,4,[1,2,3]) := mkSlice (w:=1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(0xff00000000000000ff00,4,[0,1,2]),(0xf0f0000000000000f0f0,4,[0,1,3]),(0xcccc000000000000cccc,4,[0,2,3]),(0xaaaa000000000000aaaa,4,[1,2,3])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_S0,s2_S1,s2_S2,s2_S3,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[(14,6),(14,12),(14,10),(13,12),(11,3),(7,3),(7,5),(11,10),(13,5),(13,9),(7,6),(11,9)],[],[[1,2,0,1],[2],[0],[0,1],[0,2],[0,2,1],[1],[1,2,0,1,0],[2,1],[2,1,0]])
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGood s2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s2_D6 : List StD := [
([w0,w1,w2,w3],[[1,3,500,6,502],[5006,2,7,501,5,502],[5008,0,10,503,4,502],[5003,9,11,501,2,500],[5005,8,6,503,0,500],[5000,4,5,503,0,501]])]
noncomputable def s2_D5 : List StD := [
([w6,w0,w1,w2,w3],[[500],[502],[2,5,501,5000],[0,5001,4,503,5007],[500,502],[2,5,3,502],[0,5001,4,3,502],[9,5002,2,1,500],[8,5004,0,1,500],[4,5,0,2]])]
noncomputable def s2_D4 : List StD := [
([w49,w0,w1,w2,w3],[[10],[6],[5],[0,503,5009],[1,7,3],[2,3,7],[0,3,4],[9,1,2],[8,1,0],[4,2,0]]),
([w77,w0,w1,w2,w3],[[7],[1,6],[2,5],[0,4],[1,6],[2,3,5],[0,3,4],[11,1],[6,1],[5,2]]),
([w6,w20,w1,w2,w3],[[3,501,7],[6],[2,501,7],[0,7,4],[1,500,3],[5],[0,3,8],[1,2],[8,1,0],[4,2,0]])]
noncomputable def s2_D3 : List StD := [
([w81,w1,w2,w3],[[1,6],[2,3,7],[0,3,10],[9,1,2],[6,1],[5,2]]),
([w6,w20,w28,w3],[[3,501,7],[1,501,6],[0,7,4],[1,500,3],[0,3,8],[4,1,0]])]
def s2_D2 : List StD := []
theorem s2_I2 : LevelN true s2_T 2 s2_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C3x0 : levelOK true s2_T s2_t 2 (s2_D2.map Prod.fst) ((s2_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := levelStep s2_B s2_W s2_I2 (chunks 32 s2_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C3x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C4x0 : levelOK true s2_T s2_t 3 (s2_D3.map Prod.fst) ((s2_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I4 : LevelN true s2_T 4 s2_D4 := levelStep s2_B s2_W s2_I3 (chunks 32 s2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C5x0 : levelOK true s2_T s2_t 4 (s2_D4.map Prod.fst) ((s2_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I5 : LevelN true s2_T 5 s2_D5 := levelStep s2_B s2_W s2_I4 (chunks 32 s2_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_C6x0 : levelOK true s2_T s2_t 5 (s2_D5.map Prod.fst) ((s2_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s2_I6 : LevelN true s2_T 6 s2_D6 := levelStep s2_B s2_W s2_I5 (chunks 32 s2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C6x0
  ))
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_I6 (by decide +kernel)
def s3_T : Nat := 0xe8e8e880e8e8e880e8e8e880e8e8e880
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_S0 : SliceN true s3_R s3_T (0xffff000000000000ffff,7,[0,1,2,3]) := mkSlice (w:=0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(0xffff000000000000ffff,7,[0,1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_S0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[])
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGood s3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s3_D7 : List StD := [
([w0,w1,w2,w3,w4],[[500],[500],[500],[500],[500],[500],[500],[500],[500],[500]])]
def s3_D6 : List StD := []
theorem s3_I6 : LevelN true s3_T 6 s3_D6 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_C7x0 : levelOK true s3_T s3_t 6 (s3_D6.map Prod.fst) ((s3_D7.drop (0*32)).take 32) = true := by decide +kernel
theorem s3_I7 : LevelN true s3_T 7 s3_D7 := levelStep s3_B s3_W s3_I6 (chunks 32 s3_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C7x0
  ))
theorem s3_L : LowN true s3_R s3_T 8 := lowSearch s3_B s3_I7 (by decide +kernel)
def s4_T : Nat := 0xe8a8e880e8a8e880e8a8e880e8a8e880
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_S0 : SliceN true s4_R s4_T (0xffff000000000000ffff,7,[0,1,2,3]) := mkSlice (w:=0) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(0xffff000000000000ffff,7,[0,1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_S0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[])
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGood s4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s4_D7 : List StD := [
([w0,w1,w2,w3,w4],[[500],[500],[500],[500],[500],[500],[500],[500],[500],[500]])]
def s4_D6 : List StD := []
theorem s4_I6 : LevelN true s4_T 6 s4_D6 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C7x0 : levelOK true s4_T s4_t 6 (s4_D6.map Prod.fst) ((s4_D7.drop (0*32)).take 32) = true := by decide +kernel
theorem s4_I7 : LevelN true s4_T 7 s4_D7 := levelStep s4_B s4_W s4_I6 (chunks 32 s4_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C7x0
  ))
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_I7 (by decide +kernel)
def s5_T : Nat := 0xa880a880a880a880a880a880a880a880
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_S0 : SliceN true s5_R s5_T (0xaaaa000000000000aaaa,4,[1,2,3]) := mkSlice (w:=1) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(0xaaaa000000000000aaaa,4,[1,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_S0,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[(7,3),(7,5),(11,3),(11,9),(13,5),(13,9)],[],[])
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGood s5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s5_D4 : List StD := [
([w0,w1,w2,w3],[[500],[500],[500],[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
def s5_D3 : List StD := []
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_C4x0 : levelOK true s5_T s5_t 3 (s5_D3.map Prod.fst) ((s5_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := levelStep s5_B s5_W s5_I3 (chunks 32 s5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s5_C4x0
  ))
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_I4 (by decide +kernel)
def s6_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_S0 : SliceN true s6_R s6_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(0xff00000000000000ff00,4,[0,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_S0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[(5,4),(3,1),(3,2),(5,1),(14,10),(14,12),(14,6)],[],[])
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGood s6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s6_D4 : List StD := [
([w0,w1,w2,w3],[[5,0,1,2],[4,2,3,0],[6,0,500],[3,1,4,5],[500],[500]])]
def s6_D3 : List StD := []
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s6_C4x0 : levelOK true s6_T s6_t 3 (s6_D3.map Prod.fst) ((s6_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s6_I4 : LevelN true s6_T 4 s6_D4 := levelStep s6_B s6_W s6_I3 (chunks 32 s6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s6_C4x0
  ))
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_I4 (by decide +kernel)
def s7_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_S0 : SliceN true s7_R s7_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_S0,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[(6,2),(6,4),(3,1),(3,2),(5,1),(5,4),(9,1)],[],[])
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGood s7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s7_D4 : List StD := [
([w0,w1,w2,w3],[[1,5,2,3],[0,3,4,5],[500],[4,2,0,1],[6,1,500],[6,0,500]])]
def s7_D3 : List StD := []
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C4x0 : levelOK true s7_T s7_t 3 (s7_D3.map Prod.fst) ((s7_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := levelStep s7_B s7_W s7_I3 (chunks 32 s7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C4x0
  ))
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_I4 (by decide +kernel)
def s8_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by intro s hs; cases hs
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[(6,4),(3,1),(3,2),(6,2),(9,1),(3,10),(6,10),(6,12),(9,0),(9,12)],[],[])
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGood s8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s8_D3 : List StD := [
([w0,w1,w2,w3],[[0,1],[2,9,3],[2,5,8],[1,0],[0,7,4],[3,6,4]])]
def s8_D2 : List StD := []
theorem s8_I2 : LevelN true s8_T 2 s8_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s8_C3x0 : levelOK true s8_T s8_t 2 (s8_D2.map Prod.fst) ((s8_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s8_I3 : LevelN true s8_T 3 s8_D3 := levelStep s8_B s8_W s8_I2 (chunks 32 s8_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s8_C3x0
  ))
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_I3 (by decide +kernel)
def s9_T : Nat := 0xe8a8c880e8a8c880e8a8c880e8a8c880
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_S0 : SliceN true s9_R s9_T (0xffff000000000000ffff,5,[1,0,2,3]) := mkSlice (w:=0) s9_B s5_B s5_L (by decide +kernel)
theorem s9_S1 : SliceN true s9_R s9_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s9_B s6_B s6_L (by decide +kernel)
theorem s9_S2 : SliceN true s9_R s9_T (0xff00ff0000000000ff00ff,5,[0,1,2,4]) := mkSlice (w:=0) s9_B s5_B s5_L (by decide +kernel)
theorem s9_S3 : SliceN true s9_R s9_T (0xff00ff0000000000ff00ff00,5,[1,0,2,4]) := mkSlice (w:=8) s9_B s6_B s6_L (by decide +kernel)
theorem s9_S4 : SliceN true s9_R s9_T (0xcccccccc00000000cccccccc,5,[0,2,3,4]) := mkSlice (w:=2) s9_B s7_B s7_L (by decide +kernel)
theorem s9_S5 : SliceN true s9_R s9_T (0xaaaaaaaa00000000aaaaaaaa,5,[1,2,4,3]) := mkSlice (w:=1) s9_B s7_B s7_L (by decide +kernel)
theorem s9_S6 : SliceN true s9_R s9_T (0xff00000000000000ff000000,4,[0,1,2]) := mkSlice (w:=24) s9_B s1_B s1_L (by decide +kernel)
theorem s9_S7 : SliceN true s9_R s9_T (0xcccc000000000000cccc,4,[0,2,3]) := mkSlice (w:=2) s9_B s1_B s1_L (by decide +kernel)
theorem s9_S8 : SliceN true s9_R s9_T (0xaa00aa0000000000aa00aa,4,[1,2,4]) := mkSlice (w:=1) s9_B s1_B s1_L (by decide +kernel)
theorem s9_S9 : SliceN true s9_R s9_T (0xf0f0f0f000000000f0f0f0f0,4,[0,1,3,4]) := mkSlice (w:=4) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(0xffff000000000000ffff,5,[1,0,2,3]),(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xff00ff0000000000ff00ff,5,[0,1,2,4]),(0xff00ff0000000000ff00ff00,5,[1,0,2,4]),(0xcccccccc00000000cccccccc,5,[0,2,3,4]),(0xaaaaaaaa00000000aaaaaaaa,5,[1,2,4,3]),(0xff00000000000000ff000000,4,[0,1,2]),(0xcccc000000000000cccc,4,[0,2,3]),(0xaa00aa0000000000aa00aa,4,[1,2,4]),(0xf0f0f0f000000000f0f0f0f0,4,[0,1,3,4])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_S0,s9_S1,s9_S2,s9_S3,s9_S4,s9_S5,s9_S6,s9_S7,s9_S8,s9_S9,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(0,[]),(1,[]),(4,[]),(2,[]),(3,[]),(9,[]),(8,[]),(7,[]),(2,[(0,0,3)]),(2,[(2,0,3)]),(3,[(0,1,3)]),(3,[(2,1,3)]),(0,[(0,1,0)]),(2,[(0,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(4,[(2,0,3)]),(6,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[(14,6),(19,3),(14,12),(14,10),(11,3),(21,20),(21,5),(11,10),(11,9),(21,17),(7,5),(29,13),(19,18),(7,6),(19,17),(29,28),(7,3),(11,13),(19,22),(30,22),(30,26),(30,28),(14,13),(21,25),(23,6),(7,1)],[],[[0,3]])
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGood s9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s9_D7 : List StD := [
([w0,w1,w2,w3,w4],[[2,5,503,10,500],[3,7,500,5],[504,0,505,4],[501,7,502,1,5],[5000,9,8,503,2],[504,5000,10,505,0,2],[501,6,502,1],[504,4,505,0],[501,1,502,6],[501,1,502,11]])]
noncomputable def s9_D6 : List StD := [
([w6,w0,w1,w2,w3,w4],[[503],[500],[3,16,506],[0,504,4,505],[6,501,1,502],[503,500],[3,9,5,500],[0,5,4,15],[500,513,508,5],[9,5000,3,2,503],[503,514,507,2],[6,2,1,21],[4,9,0,3],[1,3,6,9],[1,0,11,19]]),
([w20,w0,w1,w2,w3,w4],[[506],[2,10,503,5000],[500],[0,504,505,507],[1,501,6,502],[2,10,7,500],[500,506,3],[0,12,4,7],[500,7,12],[8,3,2,5000],[507,0,5000,2],[6,2,1,21],[4,515,0,3],[1,3,6,20],[1,0,11,19]]),
([w45,w0,w1,w2,w3,w4],[[506,500,7],[2,506,503,5000,8],[500],[0,504,4,505],[6,501,1,502],[2,5,10,13],[3,506,500],[0,5,4,15],[500,13,5],[8,3,2,506],[507,0,5000,2],[6,2,1,21],[4,516,0,3],[1,3,6,20],[1,0,11,19]]),
([w52,w0,w1,w2,w3],[[501,502],[501,1,6],[501,6,1],[501,11,1],[500,508,2],[500,7,13],[509,0,511,4],[508,8,2],[509,508,10,2],[509,4,511,0]]),
([w10,w0,w1,w2,w3],[[501],[502,1,6],[502,6,1],[502,11,1],[500,5,12],[500,12,5],[510,0,512,4],[9,8,517,2],[510,507,0,518],[510,4,512,0]])]
noncomputable def s9_D5 : List StD := [
([w49,w0,w1,w2,w3,w4],[[13],[10],[16],[0,505,504],[1,502,501],[2,7,5],[3,5,7],[5,7],[7,5],[9,2,3],[14,2],[2,1,6],[4,3,0],[3,9],[0,11,1]]),
([w26,w0,w1,w2,w3,w4],[[7,5],[10,8,2],[3],[4,0],[1,6],[2,7,5],[7,5],[5,7],[7,5],[8,2],[14,2],[2,1,6],[4,0],[1,6],[0,11,1]]),
([w6,w20,w1,w2,w3,w4],[[5,503],[10],[3,18,7],[0,7,4],[7,1,6],[2,22,5],[9],[5,15],[1,5,6],[2,3],[507,2],[2,1,6],[4,3,0],[3,6,1],[0,11,1]]),
([w80,w0,w1,w2,w3,w4],[[5],[2,10,8],[3,9],[0,4],[501,1,502],[2,8],[3,9],[0,4],[13,1,24],[9,2,3],[14,2],[2,1,6],[4,3,0],[3,9],[0,11,1]]),
([w20,w0,w1,w2,w120,w4],[[15],[2,10],[23],[504],[1,6],[2,10],[18,3,7],[0,7,4],[7,1,12],[8,2],[14,2],[2,1,6],[4,3,0],[3,6,1],[0,6,1]]),
([w20,w0,w28,w1,w3,w4],[[5],[3,503,9],[9,17,8],[0,23,9],[1,9,6],[3,18,7],[7,8],[0,7,4],[7,1,12],[2],[4,3,0],[3,20],[14,0,8],[8,1,6],[0,11,1]]),
([w45,w0,w28,w1,w3,w4],[[7],[16],[9,8,17],[0,4],[6,1],[5,13],[5,8,13],[5,4,0],[13,5],[2],[4,3,0],[3,20],[14,0,8],[8,1,6],[0,11,1]]),
([w10,w0,w28,w1,w2,w3],[[7],[1,5000,502],[6,1],[1,6],[0,4],[5,24],[5,8,12],[12,5],[5,4,0],[2],[3],[4,0],[17,9,8],[14,0,8],[4,0]]),
([w32,w0,w1,w2,w3,w4],[[5],[2,10],[3,9],[0,505,504],[1,6],[2,10],[3,9],[0,7,4],[7,1,12],[9,2,3],[10,2],[2,1,6],[4,3,0],[3,9],[0,11,1]]),
([w10,w46,w0,w1,w2,w3],[[6,1],[7],[2,10],[1,6],[0,4],[5,12],[8],[3],[0,4],[2,10],[12,5],[5,4,0],[9,2,25],[10,2],[4,0]])]
noncomputable def s9_D4 : List StD := [
([w6,w20,w28,w3,w4],[[5,17,7],[2,18,10],[0,7,4],[7,1,6],[2,22,5],[5,15],[1,5,6],[4,2,0],[2,21],[0,11,1]]),
([w93,w0,w1,w2,w4],[[7,4,5],[2,10],[3,0,4],[0,1,19],[2,10],[3,16],[7,1,12],[8,2],[2,1,6],[3,6,1]])]
def s9_D3 : List StD := []
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_C4x0 : levelOK true s9_T s9_t 3 (s9_D3.map Prod.fst) ((s9_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s9_I4 : LevelN true s9_T 4 s9_D4 := levelStep s9_B s9_W s9_I3 (chunks 32 s9_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_C5x0 : levelOK true s9_T s9_t 4 (s9_D4.map Prod.fst) ((s9_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s9_I5 : LevelN true s9_T 5 s9_D5 := levelStep s9_B s9_W s9_I4 (chunks 32 s9_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_C6x0 : levelOK true s9_T s9_t 5 (s9_D5.map Prod.fst) ((s9_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s9_I6 : LevelN true s9_T 6 s9_D6 := levelStep s9_B s9_W s9_I5 (chunks 32 s9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C6x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_C7x0 : levelOK true s9_T s9_t 6 (s9_D6.map Prod.fst) ((s9_D7.drop (0*32)).take 32) = true := by decide +kernel
theorem s9_I7 : LevelN true s9_T 7 s9_D7 := levelStep s9_B s9_W s9_I6 (chunks 32 s9_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C7x0
  ))
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_I7 (by decide +kernel)
def s10_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_S0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[(5,4),(6,2),(6,4),(10,2),(3,1),(3,2),(5,1),(9,1),(9,8),(10,8)],[],[])
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGood s10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s10_D4 : List StD := [
([w0,w1,w2,w3],[[2,0,4,5],[1,5,6,0],[3,0,7,8],[6,4,1,2],[7,2,3,9],[3,1,500]])]
def s10_D3 : List StD := []
theorem s10_I3 : LevelN true s10_T 3 s10_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_C4x0 : levelOK true s10_T s10_t 3 (s10_D3.map Prod.fst) ((s10_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s10_I4 : LevelN true s10_T 4 s10_D4 := levelStep s10_B s10_W s10_I3 (chunks 32 s10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s10_C4x0
  ))
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_I4 (by decide +kernel)
def s11_T : Nat := 0xeee8eac8eee8eac8eee8eac8eee8eac8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_S0 : SliceN true s11_R s11_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s11_B s10_B s10_L (by decide +kernel)
theorem s11_S1 : SliceN true s11_R s11_T (0xff00ff0000000000ff00ff,5,[1,0,2,4]) := mkSlice (w:=0) s11_B s6_B s6_L (by decide +kernel)
theorem s11_S2 : SliceN true s11_R s11_T (0xf0f0f0f000000000f0f0f0f,5,[0,1,3,4]) := mkSlice (w:=0) s11_B s6_B s6_L (by decide +kernel)
theorem s11_S3 : SliceN true s11_R s11_T (0xff00000000000000ff0000,4,[0,1,2]) := mkSlice (w:=16) s11_B s1_B s1_L (by decide +kernel)
theorem s11_S4 : SliceN true s11_R s11_T (0xf0f0000000000000f0f0000,4,[0,1,3]) := mkSlice (w:=16) s11_B s1_B s1_L (by decide +kernel)
theorem s11_S5 : SliceN true s11_R s11_T (0xffff000000000000ffff,4,[0,1,2,3]) := mkSlice (w:=0) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceD := [(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xff00ff0000000000ff00ff,5,[1,0,2,4]),(0xf0f0f0f000000000f0f0f0f,5,[0,1,3,4]),(0xff00000000000000ff0000,4,[0,1,2]),(0xf0f0000000000000f0f0000,4,[0,1,3]),(0xffff000000000000ffff,4,[0,1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_S0,s11_S1,s11_S2,s11_S3,s11_S4,s11_S5,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(5,[]),(4,[]),(3,[]),(0,[(1,2,3)]),(1,[(0,2,3)]),(2,[(0,2,3)]),(2,[(0,1,3)]),(2,[(3,0,3)]),(1,[(0,1,3)]),(1,[(3,0,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[(6,2),(26,18),(26,10),(6,4),(21,5),(9,8),(21,17),(9,1),(3,1),(3,2),(13,5),(14,12),(13,12),(26,24),(14,10),(6,5),(21,20),(11,10),(7,5),(19,17),(19,18),(3,0),(11,2),(21,28),(6,12),(9,5),(14,4),(22,18),(25,17),(9,12),(22,20),(3,5),(3,18),(6,0),(7,2),(11,1),(21,4),(25,24)],[],[[0,2]])
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGood s11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s11_D7 : List StD := [
([w0,w1,w2,w3,w4],[[3,5,8,9,5000],[502,0,6,12,5000],[500,1,5000,7,5],[2,5,501,4,5000],[502,6,0,3,5000],[500,7,5000,1,11],[5000,4,3,501,2],[500,1,10,14,502],[502,0,501,4,6,504],[500,7,501,2,1,505]])]
noncomputable def s11_D6 : List StD := [
([w6,w0,w1,w2,w3,w4],[[9],[5000,8],[0,502,5000],[1,500,5000],[2,503,501],[5000,15,3,5],[0,5,6,12],[1,16,7,5],[2,5,4,16],[6,13,0,3],[7,3,1,11],[4,3,2,13],[1,0,10,14],[2,0,4,6],[4,7,2,1]]),
([w0,w1,w9,w2,w3,w4],[[5000,15,9,8],[5000,5],[0,9,6,5000],[1,9,7,17],[2,9,4,20],[3],[6,8,0,18],[7,8,1],[4,8,2,19],[502,0,5000],[5000,500,1],[503,2,501],[1,0,10,14],[2,0,4,6],[4,7,2,1]]),
([w8,w0,w1,w2,w3,w4],[[5],[8],[0,502,6,5000],[1,500,7,5000],[2,503,4,501],[3,9,5000,21],[0,9,6,5000],[1,9,7,17],[2,9,4,20],[6,13,0,3],[7,3,1,11],[4,3,2,13],[1,0,10,14],[2,0,4,6],[4,7,2,1]]),
([w0,w1,w2,w23,w3,w4],[[3,12,8,5000],[502,5000,12],[502],[1,16,7,12],[2,12,4,16],[6,8,5000,3,502],[5000,13,3],[7,3,1,11],[4,3,2,13],[502,5000,0],[1,6,10,5000,502],[2,502,6,504,4],[1,500,7],[2,504,4],[4,7,2,1]]),
([w13,w0,w1,w2,w3,w4],[[5,9],[500],[6,502,0,5000],[500,1],[2,505,5000],[11,5,9],[0,5,6,12],[500,7,5],[2,5,4,16],[6,13,0,11],[7,500,11],[4,11,2,13],[7,0,10,14],[2,0,4,6],[4,7,2,28]]),
([w0,w1,w2,w24,w3,w4],[[3,5,18,9],[0,5,5000,12,502],[5,9,5000],[1,9,7,5],[2,5,4,16],[502,5000,3],[502],[7,3,1,11],[4,3,2,30],[502,5000,6],[1,0,10,14],[2,0,4,27],[7,500,1,5000],[504,2],[4,7,2,1]]),
([w11,w0,w1,w2,w3,w4],[[500],[3,8,5000],[0,502,6],[500,7],[2,505,4],[3,5,8,17],[0,5,6,12],[1,500,5],[2,5,4,37],[6,8,0,3],[500,1,11],[4,3,2,13],[1,0,14,500],[2,0,4,6],[4,500,1,505,2]]),
([w52,w0,w1,w2,w3,w4],[[501],[3,503,5000,19],[0,502,6,504],[1,500,28,505],[503,4],[3,5,8,9],[0,5,6,12],[1,9,7,5],[501,503],[6,8,0,3],[7,3,1,11],[503,2,501],[1,0,10,14],[2,0,501,504],[511,7,2,1]]),
([w88,w0,w1,w2,w3,w4],[[5,503,16],[501],[0,502,6,504],[1,500,28,505],[503,4],[3,5,8,9],[0,5,6,12],[1,9,7,5],[2,5,501,503],[6,8,0,3],[7,3,1,11],[503,2,501],[1,0,10,14],[2,0,501,504],[512,7,2,1]]),
([w0,w1,w2,w3,w12,w4],[[3,5,8,9],[14,5,5000,12,502],[500,10,5],[9,5,5000],[2,5,4,16],[502,14,5000,3],[10,3,11,500],[5000,8,3],[4,3,2,13],[500,502],[500],[2,14,4,506],[500,502],[4,10,2,506],[505,2]])]
noncomputable def s11_D5 : List StD := [
([w8,w6,w1,w2,w3,w4],[[501],[15],[5,6,0],[1,5,7],[5,4,2],[21],[9,0],[9,17],[9,20],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w8,w0,w1,w2,w3,w4],[[5],[8],[0,6],[1,7],[2,4],[3,9,21],[9,6,0],[9,7,1],[9,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w6,w0,w1,w2,w18,w4],[[17],[5000],[0],[500],[2],[15,3,5],[5,6,0],[1,5,7],[5,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w0,w1,w2,w17,w3,w4],[[3,15,5],[5,12],[5,12],[1,5,7],[5,4,2],[13,3],[13,3],[3,1,7],[3,2,4],[0],[1,10],[2,4],[1,10],[2,4],[7,1]]),
([w0,w1,w2,w18,w4],[[3,5,17,5000],[0,5,6,12],[1,16,7,5],[2,5,4,16],[6,13,0,3],[7,3,1,11],[4,3,2,13],[1,0,10,14],[2,0,4,6],[4,7,2,1]]),
([w25,w0,w1,w2,w3,w4],[[9],[8],[0,5000,502],[],[2,501,503],[3,15,5],[5,6,0],[1,5,7],[5,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w26,w6,w0,w1,w3,w4],[[5000],[5,6,0],[6,3,0],[0,10,1],[0,6],[9],[8],[1],[2,504],[15,3,5],[1,5,7],[5,4,2],[3,1,7],[3,2,4],[7,1]]),
([w6,w0,w1,w2,w3,w15],[[20],[19],[0,5000,504],[1,505],[503],[15,3,5],[5,6,0],[1,5,7],[5,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w31,w6,w0,w1,w2,w3],[[501],[5,4,2],[3,2,4],[0,6],[7,1],[9],[8],[0,5000],[1,5000],[15,3,5],[5,6,0],[1,5,7],[6,3,0],[3,1,7],[0,10,1]]),
([w31,w0,w1,w2,w3],[[5,2,16,4],[3,4,13,2],[0,2,6,4],[7,4,1,2],[3,5,8,9],[0,5,6,12],[1,9,7,5],[6,8,0,3],[7,3,1,11],[1,0,10,14]]),
([w6,w0,w9,w2,w3,w4],[[9],[],[8,18],[8,1],[8,19],[5],[0,6],[1,7],[2,4],[13,3],[3,1,11],[3,2,13],[0,10,1],[0,6],[7,1]]),
([w8,w0,w9,w2,w3,w4],[[15],[501],[8,6,0],[8,7,1],[8,4,2],[21],[9,6,0],[9,7,1],[9,4,2],[13,3],[3,1,11],[3,2,13],[0,10,1],[0,6],[7,1]]),
([w0,w9,w2,w3,w19,w4],[[5],[9,6,0],[9,17],[15,9,8],[9,4,2],[13,0,11],[24,11,1],[500,8,3],[11,2,13],[0,14],[8,0,6],[0,6],[7],[4,1,2],[8,2,4]]),
([w13,w0,w9,w2,w3,w4],[[15,8,9],[3],[8,0,6],[1],[8,19],[5],[9,6,0],[9,7,17],[9,4,2],[13,0,11],[500,7,11],[11,2,13],[0,10,7],[0,6],[7,2,4]]),
([w0,w1,w35,w9,w3,w4],[[15,9,8],[9,6,0],[5],[9,7,1],[9,4,2],[8,0,6],[13],[8,1,7],[8,2,4],[5000],[0,10,1],[0,6],[1],[2,504],[7,1]]),
([w0,w1,w2,w117,w3,w4],[[3,8],[9,6,0],[5],[9,12],[9,4,2],[8,3],[13],[3,1,7],[3,2,4],[5000],[0,10,1],[0,6],[500,1],[503,2,501],[7,1]]),
([w14,w0,w1,w9,w2,w4],[[1,9,7],[7,8,1],[500],[1,0,10],[7,1],[15,9,8],[5],[9,6,0],[9,4,2],[11],[8,0,6],[8,2,4],[0],[2],[0,6]]),
([w14,w0,w1,w2,w3,w4],[[5,9],[11,8],[14,0],[1],[2,4],[5,8,9],[5,6,0],[9,5],[5,4,2],[8,0,6],[8,11],[8,2,4],[0,14],[0,6],[4,2]]),
([w14,w0,w1,w2,w4],[[5,1,9,7],[11,7,8,1],[14,1,0,10],[2,7,4,1],[11,5,8,9],[0,5,6,12],[2,5,4,20],[6,8,0,11],[4,8,2,13],[2,0,4,6]]),
([w0,w1,w36,w9,w2,w3],[[15,9,8],[9,4,2],[5],[9,6,0],[9,7,1],[8,2,4],[3],[8,0,6],[8,1,7],[501],[0,6],[7,1],[0,5000],[5000,1],[0,10,1]]),
([w0,w1,w36,w2,w3],[[3,5,8,9],[2,5,4,20],[0,5,6,12],[1,9,7,5],[4,3,2,19],[6,8,0,3],[7,3,1,11],[0,2,6,4],[7,4,1,2],[1,0,10,14]]),
([w16,w0,w1,w9,w2,w3],[[2,9,4],[4,8,2],[503],[6,0],[1,7],[15,9,8],[16],[9,6,0],[9,7,1],[13],[8,0,6],[8,1,7],[504,0,5000],[505,1],[0,10,1]]),
([w6,w0,w1,w2,w3,w4],[[9],[8],[0,5000,502],[1,500],[2,501,503],[15,3,5],[5,6,0],[1,5,7],[5,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w0,w1,w9,w2,w3,w4],[[15,9,8],[5],[9,6,0],[9,7,1],[9,4,2],[3],[8,0,6],[8,1,7],[8,2,4],[502,0,5000],[500,1],[503,2,501],[0,10,1],[0,6],[7,1]]),
([w0,w1,w2,w110,w3,w4],[[3,9,12],[9,6,12],[9,12],[9,12],[9,4,2],[6,3,13],[8,3,13],[3,1,7],[3,2,4],[0],[6,10,1],[2,6,4],[1,7],[2,4],[7,1]]),
([w70,w0,w1,w2,w3,w4],[[9],[3],[6,0],[1],[2,501,503],[5,8,11],[5,6,0],[16,5],[5,4,2],[8,0,6],[8,11],[8,2,4],[0,10,7],[0,6],[7,2,4]]),
([w0,w1,w2,w111,w3,w4],[[3,8],[5,12],[5,9,12],[1,5,7],[5,4,2],[8,3],[8,3],[3,1,7],[3,2,4],[6],[0,10,1],[0,4,2],[7,1],[503,2,501],[7,1]]),
([w68,w0,w1,w2,w3,w4],[[16],[8],[0,6],[7],[2,4],[3,9,5],[5,6,0],[9,5],[5,4,2],[6,3,0],[3,1,11],[3,2,4],[0,14],[0,6],[4,1,2]]),
([w8,w30,w0,w2,w3,w4],[[],[5],[8,6,0],[8,7,1],[8,4,2],[9],[6,3,0],[3,1,7],[3,2,4],[0,6],[1,7],[2,4],[0,10,1],[0,6],[7,1]]),
([w8,w1,w2,w23,w3,w4],[[8],[29,12,6],[5],[1,12,7],[12,4,2],[6,3,13],[13,3],[3,1,7],[3,2,4],[0],[6,10,1],[2,6,4],[9,7,1],[9,4,2],[7,1]]),
([w13,w30,w0,w2,w3,w4],[[8,500,3],[5,8,21],[8,0,6],[1],[8,19],[9],[6,0],[7,11,26],[4,2],[5,6,0],[16,5],[5,4,2],[0,10,7],[0,6],[7,2,4]]),
([w13,w0,w1,w2,w19,w4],[[5,9],[24],[6,0],[501],[2,1],[5,9],[5,6,0],[16,5],[5,4,2],[6,0],[26],[4,2],[6,0],[0,6],[7,2,4]]),
([w0,w1,w2,w56,w19,w4],[[5,17],[5,6,0],[9],[23,5,7],[5,4,2],[6,0],[24,11,1],[3],[4,2],[0,6],[6,0],[0,6],[1,7],[1,2],[7,2,4]]),
([w27,w0,w1,w2,w3,w4],[[5],[3,500,8],[0,5000,502],[1,7],[2,501,503],[3,15,16],[0,6],[1,23,16],[2,4],[6,3,0],[3,1,11],[3,2,4],[0,14],[0,6],[4,1,2]]),
([w83,w0,w1,w2,w3,w4],[[9,12],[3],[0,6],[1,7],[2,4],[12,9],[9,6,0],[9,12],[9,4,2],[6,0],[7,1],[4,2],[0,10,1],[0,6],[7,1]]),
([w0,w1,w2,w19,w12,w4],[[5,9],[5,12],[16,5],[9,5],[5,4,2],[13,11],[3],[5000,1,11],[4,2],[25,14,10],[0],[2,4],[502,1,7],[4,2],[1,2]]),
([w0,w1,w2,w3,w124,w4],[[3,8],[5,6,12],[16,5],[9],[5,4,2],[8,3],[3,11],[5000,3],[3,2,4],[6,10,7],[0],[2,6,4],[1],[7,2,4],[503,2,501]]),
([w73,w0,w1,w2,w3,w4],[[5,16],[11,3],[14,6],[7],[2,4],[3,8],[5,6,12],[1,5,16],[5,4,2],[8,3],[3,1,11],[3,2,4],[6,14],[2,6,4],[4,1,2]]),
([w0,w99,w1,w2,w3,w4],[[5],[11,8],[9,6,0],[9,7,22],[9,4,2],[11,8],[14,0],[1,7],[2,4],[8,0,6],[8,11],[8,2,4],[0,10,7],[0,6],[7,2,4]]),
([w51,w0,w1,w2,w3,w4],[[5],[3,8,500],[0,6],[1,7],[2,4],[3,9,21],[9,6,0],[9,7,1],[9,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w0,w1,w2,w109,w3,w4],[[3,9,5],[5,12],[5,9],[9,5],[5,4,2],[13,3],[13,3],[3,11],[3,2,4],[6],[0,10,7],[0,4,2],[1,7,10],[2,4],[7,2,4]]),
([w67,w0,w1,w2,w3,w4],[[9],[3,8],[6],[7],[2,501,503],[3,8],[5,12],[1,5,10],[5,4,2],[8,3],[3,1,11],[3,2,4],[0,10,1],[0,4,2],[4,1,2]]),
([w13,w0,w1,w2,w3,w43],[[5,9],[3],[6,0],[],[501],[5,9],[5,6,0],[9,5],[5,4,2],[6,0],[7,11,26],[4,2],[0,10,7],[0,6],[7,2,4]]),
([w0,w1,w2,w112,w3],[[3,5,8,9],[0,5,5000,12,510],[2,5,4,16],[1,9,7,5],[510,0,5000,3],[4,3,2,13],[7,3,1,11],[2,0,4,27],[1,0,10,14],[7,4,1,2]]),
([w11,w13,w0,w1,w2,w4],[[1,7],[9],[7,35,11],[0,6],[7,4,2],[5,22,1],[3],[6,0],[2,1],[5,17],[5,6,0],[5,4,2],[6,0],[4,2],[0,6]]),
([w33,w0,w1,w2,w3,w4],[[9],[3,18],[0,5000,6],[1,10],[2,4],[3,18],[5,29,0],[1,5,7],[5,4,2],[13,3],[3,1,7],[3,2,4],[0,10,1],[0,4,2],[7,1]]),
([w84,w0,w1,w2,w3,w4],[[9,5],[8],[0,6],[1,7],[2,4],[3,9,5],[5,6,0],[9,5],[5,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w11,w0,w1,w2,w56,w4],[[23],[3,8],[0,6],[501],[7,4,2],[3,8],[5,6,0],[22],[5,4,2],[8,3],[3,8],[3,2,4],[0,6],[0,6],[1,2]]),
([w74,w0,w1,w2,w3,w4],[[5,9],[11,3],[14,0],[1],[2,4],[3,9,5],[5,12],[9,5],[5,4,2],[13,3],[3,11],[3,2,4],[0,14],[0,4,2],[7,2,4]]),
([w0,w1,w2,w54,w24,w3],[[3,9,5],[5,12],[5,4,2],[5,9],[9,5],[31,3,0],[3,2,4],[8],[3,1,7],[0,4,2],[5000],[0,10,1],[501],[7,1],[7,1]]),
([w0,w1,w2,w54,w3],[[3,5,8,9],[0,5,5000,12,509],[2,5,4,16],[1,9,7,5],[509,0,5000,3],[4,3,2,30],[7,3,1,11],[2,0,4,27],[1,0,10,14],[7,4,1,2]]),
([w0,w100,w1,w2,w3,w4],[[5],[3,8],[9,6,34],[9,7,1],[9,4,2],[3,8],[0,5000,6],[500,1],[503,2,501],[8,3],[3,1,7],[3,2,4],[6,10,1],[2,6,4],[7,1]]),
([w32,w0,w1,w2,w3,w4],[[5],[3,8,18],[0,6],[1,7],[2,4],[3,9,18],[9,6,0],[9,7,1],[9,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w0,w1,w2,w108,w3,w4],[[3,8],[5,6,12],[5,12],[1,5,10],[5,4,2],[8,3],[13,3],[3,1,11],[3,2,4],[0],[6,10,1],[2,6,4],[1,7,10],[2,4],[4,1,2]]),
([w11,w0,w1,w2,w12,w4],[[9],[3,8],[14,10,25],[1,7,502],[2,4],[3,8],[5,12],[1,5,22],[5,4,2],[8,3],[8,3],[3,2,4],[0],[2,4],[1,2]]),
([w0,w1,w106,w2,w3,w4],[[3,8],[5],[0,6],[1,7],[32,20,4],[3,8],[8,3],[3,1,7],[3,19],[0,6],[500,1],[503,4,2],[0,10,1],[0,6],[7,1]]),
([w79,w0,w1,w2,w3,w4],[[5],[3,8],[0,6],[1,7],[2,4],[3,8],[0,6],[1,7],[2,4],[8,3],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w0,w102,w1,w2,w3,w4],[[5],[3,8],[0,6],[1,7],[2,4],[3,8],[0,6],[1,7],[2,4],[8,3],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w92,w0,w1,w2,w3,w4],[[5],[3,8],[0,5000,502],[1,7],[2,4,503],[3,8],[0,6],[1,7],[2,16,36],[8,3],[3,1,7],[3,2,13],[0,10,1],[0,6],[7,1]]),
([w21,w0,w1,w2,w3,w4],[[5],[3,18],[0,500,6],[1,10],[2,4],[3,8],[9,0],[9,10,1],[9,4,2],[8,3],[3,1,11],[3,2,4],[0,10,1],[0,4,2],[4,1,2]]),
([w85,w0,w1,w2,w3,w4],[[9,5],[3],[0,500,6],[1,10],[2,4],[5,8,9],[5,12],[9,5],[5,4,2],[8,0,33],[8,1,10],[8,2,4],[0,10,1],[0,4,2],[4,1,2]]),
([w0,w1,w2,w3,w37,w12],[[3,8],[5,12],[9,5],[5,4,2],[9,5],[8,3],[3,11],[3,2,4],[8,3],[25,14,10],[2,4],[0],[4,2],[7],[501]]),
([w0,w1,w2,w3,w37],[[3,5,8,9],[0,5,5000,12,508],[507,7,5],[2,5,4,16],[508,0,5000,3],[7,3,11,507],[4,3,2,13],[7,0,10,14],[2,0,4,507,506],[4,7,2,508,506]])]
noncomputable def s11_D4 : List StD := [
([w8,w1,w17,w3,w4],[[15],[5,6,9],[1,5,7],[5,4,2],[6,3,9],[3,1,7],[3,2,4],[9,10,1],[9,6],[7,1]]),
([w0,w1,w17,w18,w4],[[3,15,5],[5,6,0],[1,5,7],[5,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w26,w0,w1,w18,w4],[[5,6,0],[6,3,0],[0,10,1],[0,6],[3,15,5],[1,5,9],[5,4,2],[3,1,8],[3,2,4],[7,1]]),
([w0,w1,w2,w18,w15],[[3,15,5],[5,6,0],[1,5,7],[5,4,2],[6,3,0],[3,1,7],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w31,w0,w1,w2,w18],[[5,4,2],[3,2,4],[0,6],[7,1],[3,15,5],[5,6,0],[1,5,9],[6,3,0],[3,1,8],[0,10,1]]),
([w0,w9,w2,w18,w4],[[5],[0,6],[1,8],[2,4],[13,3],[3,8,11],[3,2,13],[8,10],[0,6],[8,1]]),
([w0,w1,w2,w118,w4],[[3,15,5],[5,6,0],[1,5,9],[5,4,2],[6,3,0],[3,1,8],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w0,w1,w2,w18,w4],[[3,15,5],[5,6,0],[1,5,9],[5,4,2],[6,3,0],[3,1,8],[3,2,4],[0,10,1],[0,6],[7,1]]),
([w26,w90,w0,w1,w4],[[0,10,1],[5,6,0],[8,3],[0,6],[9,5],[3,1,7],[7,1],[3,8],[5,4,2],[3,2,4]]),
([w26,w31,w0,w1,w3],[[0,6],[5,6,0],[8,3],[0,10,1],[5,4,2],[3,2,4],[7,1],[3,8],[9,5],[3,1,7]]),
([w89,w0,w2,w3,w4],[[3,8],[8,3],[3,1,11],[3,2,13],[0,6],[1,7],[2,4],[0,10,1],[0,6],[7,1]]),
([w14,w0,w1,w2,w4],[[5,9],[7,8,3],[1,0,10],[7,1],[5,8,9],[5,6,0],[5,4,2],[8,0,6],[8,2,4],[0,6]]),
([w0,w1,w35,w103,w4],[[15,9,8],[9,6,0],[9,7,5],[9,4,2],[8,0,3],[8,1,7],[8,2,4],[0,10,1],[0,6],[7,1]]),
([w14,w0,w1,w35,w4],[[5,9],[7,8,1],[1,0,10],[7,1],[5,8,9],[5,6,0],[5,4,2],[8,0,6],[8,2,4],[0,6]]),
([w0,w1,w35,w36,w3],[[5,8,9],[5,6,0],[5,4,2],[9,5],[8,0,3],[8,2,4],[8,1,7],[0,6],[0,10,1],[7,1]]),
([w75,w0,w1,w2,w4],[[5,9],[7,3,1],[1,0,10],[7,1],[3,8],[5,6,0],[5,4,2],[8,3],[3,2,4],[0,6]]),
([w14,w47,w0,w1,w4],[[10,0,1],[12,9],[7,8,3],[7,1],[0,9,5],[6,8,0],[0,6],[12,8,9],[9,4,2],[8,2,4]]),
([w14,w0,w1,w36,w2],[[5,9],[7,8,3],[7,1],[1,0,10],[5,8,9],[5,4,2],[5,6,0],[8,2,4],[8,0,6],[0,6]]),
([w16,w14,w0,w1,w2],[[1,7],[2,9,5],[4,8,2],[6,0],[1,9,7],[7,8,1],[1,0,10],[15,9,8],[9,6,0],[8,0,6]]),
([w0,w1,w2,w43,w19],[[5,9],[5,6,0],[5,4,1],[16,5],[6,0],[4,1],[3],[0,6],[6,0],[7,1,4]]),
([w0,w1,w2,w55,w19],[[5,9],[5,6,0],[5,4,1],[23,5,7],[6,0],[4,1],[3],[0,6],[6,0],[7,1,4]]),
([w0,w1,w2,w122,w4],[[5,17],[5,6,12],[1,5,9],[5,4,2],[6,11,14],[7,1],[4,2],[6,10,0],[2,6,4],[7,1]]),
([w21,w1,w23,w3,w4],[[3,15,6],[5],[6,12],[12,6],[13,3],[3,1,11],[3,2,4],[9,10,1],[9,4,2],[4,1,2]]),
([w0,w1,w2,w19,w37],[[5,9],[5,12],[16,5],[5,4,1],[13,0,11],[3],[4,1],[7,0,10],[0,4,6],[7,1,4]]),
([w95,w1,w2,w3,w4],[[3,9,5],[5,12],[9,5],[5,4,2],[13,3],[3,1,11],[3,2,4],[0,10,1],[0,4,2],[4,1,2]]),
([w87,w0,w2,w3,w4],[[3,5,8],[8,3],[3,7,1],[3,4,2],[5,6,0],[9,5],[5,4,2],[0,10,1],[0,6],[7,1]]),
([w11,w0,w1,w2,w43],[[9],[3,8],[0,6],[1,4],[3,8],[5,6,0],[5,4,1],[8,3],[3,1,4],[0,6]]),
([w11,w0,w1,w2,w55],[[9],[3,8],[0,6],[1,4],[3,8],[5,6,0],[5,4,1],[8,3],[3,1,4],[0,6]]),
([w71,w0,w1,w2,w4],[[5,9],[3,8],[0,10,6],[7,1],[3,8],[5,6,12],[5,4,2],[8,3],[3,2,4],[2,6,4]]),
([w11,w0,w1,w2,w37],[[9],[3,8],[0,10,7],[1,4],[3,8],[5,12],[5,4,1],[8,3],[3,1,4],[0,4,6]]),
([w72,w0,w1,w2,w4],[[5,7,9],[3,8],[0,6],[7,1],[3,8],[5,6,0],[5,4,2],[8,3],[3,2,4],[0,6]]),
([w0,w1,w2,w119,w4],[[5,9],[5,6,0],[1,5,7],[5,4,2],[6,0],[7,1],[4,2],[6,0],[0,6],[7,1]])]
def s11_D3 : List StD := []
theorem s11_I3 : LevelN true s11_T 3 s11_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C4x0 : levelOK true s11_T s11_t 3 (s11_D3.map Prod.fst) ((s11_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s11_I4 : LevelN true s11_T 4 s11_D4 := levelStep s11_B s11_W s11_I3 (chunks 32 s11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s11_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C5x0 : levelOK true s11_T s11_t 4 (s11_D4.map Prod.fst) ((s11_D5.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C5x1 : levelOK true s11_T s11_t 4 (s11_D4.map Prod.fst) ((s11_D5.drop (1*32)).take 32) = true := by decide +kernel
theorem s11_I5 : LevelN true s11_T 5 s11_D5 := levelStep s11_B s11_W s11_I4 (chunks 32 s11_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s11_C5x0
  · exact s11_C5x1
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C6x0 : levelOK true s11_T s11_t 5 (s11_D5.map Prod.fst) ((s11_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s11_I6 : LevelN true s11_T 6 s11_D6 := levelStep s11_B s11_W s11_I5 (chunks 32 s11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s11_C6x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C7x0 : levelOK true s11_T s11_t 6 (s11_D6.map Prod.fst) ((s11_D7.drop (0*32)).take 32) = true := by decide +kernel
theorem s11_I7 : LevelN true s11_T 7 s11_D7 := levelStep s11_B s11_W s11_I6 (chunks 32 s11_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s11_C7x0
  ))
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_I7 (by decide +kernel)
def s12_T : Nat := 0xfeeefae8feeefae8feeefae8feeefae8
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xffff000000000000ffff,5,[0,2,1,3]) := mkSlice (w:=0) s12_B s10_B s10_L (by decide +kernel)
theorem s12_S1 : SliceN true s12_R s12_T (0xff00ff0000000000ff00ff,5,[0,1,2,4]) := mkSlice (w:=0) s12_B s10_B s10_L (by decide +kernel)
theorem s12_S2 : SliceN true s12_R s12_T (0xf0f0f0f000000000f0f0f0f,5,[0,1,4,3]) := mkSlice (w:=0) s12_B s7_B s7_L (by decide +kernel)
theorem s12_S3 : SliceN true s12_R s12_T (0x333333330000000033333333,5,[0,2,3,4]) := mkSlice (w:=0) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(0xffff000000000000ffff,5,[0,2,1,3]),(0xff00ff0000000000ff00ff,5,[0,1,2,4]),(0xf0f0f0f000000000f0f0f0f,5,[0,1,4,3]),(0x333333330000000033333333,5,[0,2,3,4])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_S0,s12_S1,s12_S2,s12_S3,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[(17,1),(5,1),(6,2),(9,1),(12,4),(18,2),(3,1),(6,4),(12,24),(18,24),(26,10)],[],[])
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGood s12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s12_D6 : List StD := [
([w0,w1,w2,w3,w4],[[503,6,7],[502,1,2],[501,3,4],[500,0,5],[502,2,1],[501,503,9],[500,5,0],[501,4,3],[500,502,8],[500,10,0]])]
def s12_D5 : List StD := []
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_C6x0 : levelOK true s12_T s12_t 5 (s12_D5.map Prod.fst) ((s12_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s12_I6 : LevelN true s12_T 6 s12_D6 := levelStep s12_B s12_W s12_I5 (chunks 32 s12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s12_C6x0
  ))
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_I6 (by decide +kernel)
def s13_T : Nat := 0xeee8eae8eee8eae8eee8eae8eee8eae8
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xffff000000000000ffff,5,[0,1,2,3]) := mkSlice (w:=0) s13_B s7_B s7_L (by decide +kernel)
theorem s13_S1 : SliceN true s13_R s13_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s13_B s10_B s10_L (by decide +kernel)
theorem s13_S2 : SliceN true s13_R s13_T (0xf0f0f0f000000000f0f0f0f,5,[0,1,3,4]) := mkSlice (w:=0) s13_B s6_B s6_L (by decide +kernel)
theorem s13_S3 : SliceN true s13_R s13_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(0xffff000000000000ffff,5,[0,1,2,3]),(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xf0f0f0f000000000f0f0f0f,5,[0,1,3,4]),(0xff00000000000000ff,4,[0,1,2])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_S0,s13_S1,s13_S2,s13_S3,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[(5,1),(9,1),(26,10),(26,18),(6,4),(5,4),(3,1),(3,2),(6,2),(14,10),(5,17),(5,20),(9,10),(22,4),(3,18),(19,1),(3,0)],[],[])
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGood s13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s13_D6 : List StD := [
([w0,w1,w2,w3,w4],[[4,5,6,7],[502,0,8],[503,1,3],[500,501],[502,8,0],[503,3,1],[500,2,501],[502,9,0],[500,501],[500,2,501]])]
noncomputable def s13_D5 : List StD := [
([w6,w0,w1,w2,w3,w4],[[7],[6],[0,502],[1,503],[2,501,500],[12,4,5],[8,5,0],[5,1,3],[5,11,2],[0,4,8],[4,3,1],[4,2,13],[0,9],[0,10,2],[1,3]]),
([w0,w1,w9,w2,w3,w4],[[12,7,6],[5],[7,0,8],[7,1,3],[7,14,2],[4],[6,8,0],[6,3,1],[6,2,15],[502,0],[503,1],[500,2,501],[0,9],[0,10,2],[1,3]]),
([w8,w0,w1,w2,w3,w4],[[5],[6],[8,0],[3,1],[2,501,500],[4,7,16],[7,0,8],[7,1,3],[7,14,2],[0,4,8],[4,3,1],[4,2,13],[0,9],[0,10,2],[1,3]]),
([w30,w0,w1,w2,w3,w4],[[7],[4],[0,8],[1,3],[500,2,501],[5,6,16],[8,5,0],[5,1,3],[5,11,2],[6,8,0],[6,3,1],[6,2,15],[0,9],[0,10,2],[1,3]])]
noncomputable def s13_D4 : List StD := [
([w0,w1,w17,w3,w4],[[4,12,5],[8,5,7],[5,1,3],[5,11,2],[0,4,6],[4,3,1],[4,2,13],[0,9],[0,10,2],[1,3]]),
([w0,w1,w2,w18,w4],[[4,12,5],[8,5,0],[5,1,7],[5,11,2],[0,4,8],[4,3,6],[4,2,13],[0,9],[0,10,2],[1,3]]),
([w47,w0,w1,w3,w4],[[5,7],[4,6],[0,1,9],[0,2,10],[4,6],[5,1,3],[5,11,2],[4,3,1],[4,2,13],[1,3]]),
([w14,w0,w1,w2,w4],[[3,7,5],[1,6,4],[1,0,9],[1,3],[12,7,6],[7,0,8],[7,14,2],[6,8,0],[6,2,15],[0,10,2]])]
def s13_D3 : List StD := []
theorem s13_I3 : LevelN true s13_T 3 s13_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C4x0 : levelOK true s13_T s13_t 3 (s13_D3.map Prod.fst) ((s13_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s13_I4 : LevelN true s13_T 4 s13_D4 := levelStep s13_B s13_W s13_I3 (chunks 32 s13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s13_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C5x0 : levelOK true s13_T s13_t 4 (s13_D4.map Prod.fst) ((s13_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s13_I5 : LevelN true s13_T 5 s13_D5 := levelStep s13_B s13_W s13_I4 (chunks 32 s13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s13_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_C6x0 : levelOK true s13_T s13_t 5 (s13_D5.map Prod.fst) ((s13_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s13_I6 : LevelN true s13_T 6 s13_D6 := levelStep s13_B s13_W s13_I5 (chunks 32 s13_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s13_C6x0
  ))
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_I6 (by decide +kernel)
def s14_T : Nat := 0xa888a080a888a080a888a080a888a080
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by intro s hs; cases hs
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[(7,5),(13,12),(13,9),(19,18),(13,5),(19,3),(7,1),(7,3),(7,4),(7,21),(13,21),(13,25),(19,1),(19,25)],[],[])
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGood s14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s14_D4 : List StD := [
([w0,w1,w2,w3,w4],[[1,0,8],[3,1],[3,1],[1,3],[2,0,6],[0,13,4],[0,9,12],[7,2],[2,11,5],[4,10,5]])]
def s14_D3 : List StD := []
theorem s14_I3 : LevelN true s14_T 3 s14_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_C4x0 : levelOK true s14_T s14_t 3 (s14_D3.map Prod.fst) ((s14_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := levelStep s14_B s14_W s14_I3 (chunks 32 s14_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s14_C4x0
  ))
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_I4 (by decide +kernel)
def stopT : Nat := 0xeee8eac8eee88880eee8eac8eee88880
def stopR : List Nat := [0,1,2,3,4,5]
def stopE : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,3,35)]
theorem stopB : baseOK stopT stopR stopE = true := by decide +kernel
theorem stopS0 : SliceN true stopR stopT (0xffffffff00000000ffffffff,8,[0,1,4,2,3]) := mkSlice (w:=0) stopB s3_B s3_L (by decide +kernel)
theorem stopS1 : SliceN true stopR stopT (0xff00ff00ff00ff00ff00ff00ff00ff,8,[1,0,2,4,5]) := mkSlice (w:=0) stopB s4_B s4_L (by decide +kernel)
theorem stopS2 : SliceN true stopR stopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[0,1,3,4,5]) := mkSlice (w:=0) stopB s4_B s4_L (by decide +kernel)
theorem stopS3 : SliceN true stopR stopT (0xffff0000ffff0000ffff0000ffff,8,[0,1,5,2,3]) := mkSlice (w:=0) stopB s9_B s9_L (by decide +kernel)
theorem stopS4 : SliceN true stopR stopT (0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4]) := mkSlice (w:=32) stopB s11_B s11_L (by decide +kernel)
theorem stopS5 : SliceN true stopR stopT (0xcccccccccccccccccccccccccccccccc,7,[0,2,4,3,5]) := mkSlice (w:=2) stopB s12_B s12_L (by decide +kernel)
theorem stopS6 : SliceN true stopR stopT (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,3,4,2,5]) := mkSlice (w:=1) stopB s12_B s12_L (by decide +kernel)
theorem stopS7 : SliceN true stopR stopT (0xff00ff0000000000ff00ff,7,[0,1,2,4]) := mkSlice (w:=0) stopB s2_B s2_L (by decide +kernel)
theorem stopS8 : SliceN true stopR stopT (0xf0f0f0f000000000f0f0f0f,7,[0,1,3,4]) := mkSlice (w:=0) stopB s2_B s2_L (by decide +kernel)
theorem stopS9 : SliceN true stopR stopT (0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,4,5,2]) := mkSlice (w:=8) stopB s13_B s13_L (by decide +kernel)
theorem stopS10 : SliceN true stopR stopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,0,4,5,3]) := mkSlice (w:=4) stopB s13_B s13_L (by decide +kernel)
theorem stopS11 : SliceN true stopR stopT (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) stopB s10_B s10_L (by decide +kernel)
theorem stopS12 : SliceN true stopR stopT (0xff000000ff000000ff000000ff,5,[1,0,2,5]) := mkSlice (w:=0) stopB s5_B s5_L (by decide +kernel)
theorem stopS13 : SliceN true stopR stopT (0xff000000ff000000ff000000ff00,5,[0,1,5,2]) := mkSlice (w:=8) stopB s6_B s6_L (by decide +kernel)
theorem stopS14 : SliceN true stopR stopT (0xf0f00000f0f00000f0f00000f0f,5,[0,1,3,5]) := mkSlice (w:=0) stopB s5_B s5_L (by decide +kernel)
theorem stopS15 : SliceN true stopR stopT (0xf0f00000f0f00000f0f00000f0f0,5,[1,0,5,3]) := mkSlice (w:=4) stopB s6_B s6_L (by decide +kernel)
theorem stopS16 : SliceN true stopR stopT (0xf000f000f000f000f000f000f000f000,5,[0,1,4,5]) := mkSlice (w:=12) stopB s10_B s10_L (by decide +kernel)
theorem stopS17 : SliceN true stopR stopT (0xcccc0000cccc0000cccc0000cccc,5,[0,2,5,3]) := mkSlice (w:=2) stopB s7_B s7_L (by decide +kernel)
theorem stopS18 : SliceN true stopR stopT (0xcc00cc00cc00cc00cc00cc00cc00cc,5,[0,2,4,5]) := mkSlice (w:=2) stopB s10_B s10_L (by decide +kernel)
theorem stopS19 : SliceN true stopR stopT (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0,3,4,5]) := mkSlice (w:=2) stopB s7_B s7_L (by decide +kernel)
theorem stopS20 : SliceN true stopR stopT (0xaaaa0000aaaa0000aaaa0000aaaa,5,[1,3,5,2]) := mkSlice (w:=1) stopB s7_B s7_L (by decide +kernel)
theorem stopS21 : SliceN true stopR stopT (0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1,2,4,5]) := mkSlice (w:=1) stopB s7_B s7_L (by decide +kernel)
theorem stopS22 : SliceN true stopR stopT (0x33333333333333333333333333333333,5,[0,3,4,2,5]) := mkSlice (w:=0) stopB s14_B s14_L (by decide +kernel)
theorem stopS23 : SliceN true stopR stopT (0x55555555555555555555555555555555,5,[1,2,4,3,5]) := mkSlice (w:=0) stopB s14_B s14_L (by decide +kernel)
theorem stopS24 : SliceN true stopR stopT (0xff00000000000000ff0000,4,[0,1,2]) := mkSlice (w:=16) stopB s1_B s1_L (by decide +kernel)
theorem stopS25 : SliceN true stopR stopT (0xf0f0000000000000f0f0000,4,[0,1,3]) := mkSlice (w:=16) stopB s1_B s1_L (by decide +kernel)
theorem stopS26 : SliceN true stopR stopT (0xcc000000cc000000cc000000cc,4,[0,2,5]) := mkSlice (w:=2) stopB s1_B s1_L (by decide +kernel)
theorem stopS27 : SliceN true stopR stopT (0xa0a00000a0a00000a0a00000a0a,4,[1,3,5]) := mkSlice (w:=1) stopB s1_B s1_L (by decide +kernel)
theorem stopS28 : SliceN true stopR stopT (0x44444444444444444444444444444444,4,[2,4,3,5]) := mkSlice (w:=2) stopB s8_B s8_L (by decide +kernel)
theorem stopS29 : SliceN true stopR stopT (0x22222222222222222222222222222222,4,[3,4,2,5]) := mkSlice (w:=1) stopB s8_B s8_L (by decide +kernel)
def stopZ : List SliceD := [(0xffffffff00000000ffffffff,8,[0,1,4,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[1,0,2,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[0,1,3,4,5]),(0xffff0000ffff0000ffff0000ffff,8,[0,1,5,2,3]),(0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4]),(0xcccccccccccccccccccccccccccccccc,7,[0,2,4,3,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,3,4,2,5]),(0xff00ff0000000000ff00ff,7,[0,1,2,4]),(0xf0f0f0f000000000f0f0f0f,7,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,4,5,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,0,4,5,3]),(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xff000000ff000000ff000000ff,5,[1,0,2,5]),(0xff000000ff000000ff000000ff00,5,[0,1,5,2]),(0xf0f00000f0f00000f0f00000f0f,5,[0,1,3,5]),(0xf0f00000f0f00000f0f00000f0f0,5,[1,0,5,3]),(0xf000f000f000f000f000f000f000f000,5,[0,1,4,5]),(0xcccc0000cccc0000cccc0000cccc,5,[0,2,5,3]),(0xcc00cc00cc00cc00cc00cc00cc00cc,5,[0,2,4,5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0,3,4,5]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[1,3,5,2]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1,2,4,5]),(0x33333333333333333333333333333333,5,[0,3,4,2,5]),(0x55555555555555555555555555555555,5,[1,2,4,3,5]),(0xff00000000000000ff0000,4,[0,1,2]),(0xf0f0000000000000f0f0000,4,[0,1,3]),(0xcc000000cc000000cc000000cc,4,[0,2,5]),(0xa0a00000a0a00000a0a00000a0a,4,[1,3,5]),(0x44444444444444444444444444444444,4,[2,4,3,5]),(0x22222222222222222222222222222222,4,[3,4,2,5])]
theorem stopY : ∀ s ∈ stopZ, SliceN true stopR stopT s := by
  unfold stopZ
  simp only [List.forall_mem_cons]
  exact ⟨stopS0,stopS1,stopS2,stopS3,stopS4,stopS5,stopS6,stopS7,stopS8,stopS9,stopS10,stopS11,stopS12,stopS13,stopS14,stopS15,stopS16,stopS17,stopS18,stopS19,stopS20,stopS21,stopS22,stopS23,stopS24,stopS25,stopS26,stopS27,stopS28,stopS29,by simp⟩
def stopC : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(6,[]),(11,[]),(3,[(0,0,1)]),(5,[(1,2,4)]),(9,[]),(2,[(0,0,1)]),(3,[]),(16,[]),(23,[]),(6,[(1,2,4)]),(5,[(2,0,2)]),(10,[]),(3,[(2,0,1)]),(5,[(1,1,3)]),(5,[(3,2,4)]),(6,[(1,3,1)]),(2,[]),(1,[(0,1,0)]),(0,[(0,0,1)]),(1,[]),(1,[(2,1,3)]),(3,[(2,0,4)]),(24,[]),(2,[(2,0,3)]),(22,[]),(26,[]),(1,[(1,3,4)]),(3,[(1,0,1)]),(2,[(1,3,4)]),(3,[(1,3,4)]),(0,[(1,0,1),(2,5,2)]),(9,[(1,2,3)]),(0,[]),(1,[(1,1,3)]),(3,[(1,1,3)]),(3,[(2,1,4)]),(4,[]),(4,[(1,0,1),(2,5,4)]),(9,[(0,0,1)]),(10,[(0,1,0)]),(6,[(2,0,1)]),(6,[(3,2,4)]),(1,[(2,1,0)]),(5,[(2,0,3)]),(9,[(2,0,2)]),(0,[(1,0,1)]),(1,[(0,0,1)]),(2,[(2,0,1)]),(4,[(0,0,1)]),(6,[(1,0,2)]),(0,[(2,0,1)]),(3,[(1,0,3)]),(4,[(0,0,1),(1,5,4)]),(4,[(2,0,1)]),(5,[(1,0,2)]),(27,[]),(1,[(0,1,0),(1,3,4)]),(1,[(1,1,0),(2,5,3)]),(10,[(1,2,3)]),(1,[(1,0,3)]),(2,[(0,0,1),(1,3,4)]),(2,[(1,0,3)]),(4,[(1,0,1)]),(16,[(1,2,3)]),(20,[]),(1,[(0,1,2)]),(2,[(1,0,1),(2,5,3)]),(3,[(1,1,0),(2,5,4)]),(4,[(2,0,3)]),(4,[(2,1,3)]),(6,[(1,0,3)]),(9,[(2,0,1)]),(10,[(2,1,2)]),(0,[(1,1,0),(2,5,4)]),(1,[(1,1,0)]),(2,[(1,1,3),(0,0,5)]),(4,[(1,0,2)]),(4,[(1,1,2)]),(6,[(2,0,2)]),(1,[(1,0,3),(0,1,5)]),(2,[(1,0,1)]),(3,[(1,1,4),(0,0,5)]),(4,[(1,2,3)]),(4,[(2,1,3),(1,5,4)]),(18,[]),(0,[(1,1,3)]),(0,[(2,0,4)]),(0,[(2,1,4)]),(1,[(3,0,1)]),(2,[(0,0,3)]),(4,[(1,1,0),(2,5,3)]),(4,[(1,1,2),(2,5,4)]),(4,[(1,2,3),(2,5,4)]),(5,[(1,0,1)]),(9,[(0,1,0)]),(17,[]),(0,[(1,0,3)]),(0,[(1,3,4)]),(0,[(2,0,2)]),(1,[(0,1,3)]),(1,[(1,0,2)]),(2,[(2,1,3)]),(4,[(1,2,3),(0,0,5)]),(21,[]),(25,[]),(0,[(0,0,1),(1,5,2)]),(0,[(0,0,1),(2,5,2)]),(0,[(1,0,2)]),(0,[(1,1,3),(0,0,5)]),(0,[(1,1,3),(2,5,2)]),(0,[(1,1,4),(0,0,5)]),(0,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(2,5,2)]),(0,[(2,1,3),(3,5,0)]),(1,[(1,1,2)]),(1,[(2,0,1)]),(1,[(2,2,3)]),(2,[(0,0,1),(1,5,3)]),(2,[(1,3,4),(0,0,5)]),(2,[(3,1,0)]),(3,[(3,1,0)]),(4,[(1,1,2),(0,0,5)]),(4,[(1,1,3),(0,0,5)]),(4,[(2,0,4)]),(4,[(2,1,2),(3,5,0)]),(5,[(1,1,2)]),(7,[(0,0,1)]),(0,[(1,0,3),(2,5,2)]),(0,[(1,1,2),(0,0,5)]),(0,[(1,3,2)]),(0,[(1,3,2),(0,0,5)]),(0,[(1,4,2),(0,0,5)]),(0,[(2,0,1),(1,5,2)]),(0,[(2,0,2),(2,1,2)]),(0,[(2,0,4),(1,5,2)]),(0,[(2,1,2),(3,5,0)]),(0,[(2,1,4),(1,5,2)]),(0,[(2,1,4),(3,5,0)]),(1,[(0,1,0),(1,5,3)]),(1,[(0,1,0),(1,5,3),(1,3,4)]),(1,[(0,1,0),(2,5,3)]),(1,[(1,0,2),(1,3,4)]),(1,[(1,0,3),(1,3,4)]),(1,[(1,1,0),(1,3,4)]),(1,[(1,1,2),(1,3,4)]),(1,[(1,1,2),(1,3,4),(0,5,6)]),(1,[(2,1,0),(1,3,4)]),(1,[(2,2,3),(1,3,4)]),(2,[(0,0,1),(2,5,3)]),(2,[(2,0,2)]),(2,[(2,1,2)]),(2,[(2,1,3),(1,3,4)]),(3,[(0,0,4)]),(3,[(1,1,3),(0,0,5)]),(3,[(1,3,4),(0,0,5)]),(3,[(2,1,3)]),(3,[(3,4,0)]),(4,[(0,0,1),(2,5,4)]),(4,[(1,0,4)]),(4,[(2,0,4),(2,1,4)]),(5,[(1,0,2),(1,2,4)]),(6,[(1,0,2),(1,2,4)]),(7,[]),(10,[(2,1,0)]),(13,[]),(0,[(1,0,2),(3,4,5)]),(1,[(0,1,0),(3,3,4)]),(1,[(1,0,2),(0,1,5)]),(1,[(1,0,2),(2,5,3)]),(1,[(1,0,2),(2,5,3),(1,3,4)]),(1,[(1,1,0),(0,5,2)]),(1,[(1,1,0),(1,3,4),(0,5,6)]),(1,[(1,1,0),(2,5,3),(1,3,4)]),(1,[(1,1,0),(2,5,3),(2,6,4)]),(1,[(1,1,0),(3,3,4)]),(1,[(1,1,0),(3,3,4),(3,6,5)]),(1,[(1,1,2),(2,5,3)]),(1,[(1,1,3),(0,2,5)]),(1,[(1,2,3)]),(1,[(1,2,3),(0,1,5)]),(1,[(2,0,2),(3,5,1)]),(1,[(2,0,3),(3,5,1)]),(1,[(2,1,0),(1,5,3)]),(1,[(2,1,0),(3,3,4)]),(1,[(2,1,3),(2,0,3)]),(1,[(3,3,4)]),(2,[(0,0,1),(1,5,3),(1,3,4)]),(2,[(0,0,2)]),(2,[(1,0,1),(0,5,2)]),(2,[(1,0,1),(1,3,4)]),(2,[(1,1,0),(2,5,2),(1,3,4)]),(2,[(1,1,3)]),(2,[(2,0,1),(1,3,4)]),(2,[(2,0,2),(1,3,4)]),(2,[(2,1,2),(1,3,4)]),(2,[(2,2,3)]),(3,[(0,0,1),(1,5,3)]),(3,[(0,0,3)]),(3,[(0,1,0),(2,5,4)]),(3,[(1,0,1),(0,5,2)]),(3,[(1,0,1),(3,2,5)]),(3,[(1,0,3),(0,5,2)]),(3,[(1,1,4)]),(3,[(1,3,4),(0,5,0)]),(4,[(1,1,4),(0,0,5)]),(4,[(2,0,1),(1,5,4)]),(4,[(2,1,3),(3,5,0)]),(4,[(2,1,4),(3,5,0)]),(6,[(1,3,2)]),(7,[(1,0,1),(2,4,3)]),(8,[(0,0,1)]),(9,[(1,0,1)]),(9,[(1,0,2)]),(12,[]),(14,[]),(1,[(0,1,0),(3,5,2)]),(1,[(0,1,2),(1,3,4)]),(1,[(1,1,0),(2,5,3),(0,6,4)]),(1,[(1,1,0),(2,5,3),(3,3,4)]),(2,[(0,0,1),(3,3,4)]),(2,[(0,0,2),(1,3,4)]),(2,[(1,0,1),(1,3,4),(0,5,6)]),(2,[(1,0,1),(2,5,3),(1,3,4)]),(2,[(1,0,1),(2,5,3),(2,6,4)]),(2,[(1,0,1),(3,3,4)]),(2,[(1,0,1),(3,3,4),(3,6,5)]),(2,[(1,0,3),(0,2,5)]),(2,[(1,0,3),(3,2,5)]),(2,[(1,1,0),(2,5,2)]),(2,[(1,1,0),(2,5,2),(3,3,4)]),(2,[(1,1,2),(0,0,5)]),(2,[(1,2,3),(0,0,5)]),(2,[(2,0,1),(1,5,3)]),(2,[(2,0,1),(3,3,4)]),(2,[(2,0,2),(1,5,3)]),(2,[(2,0,3),(2,1,3)]),(2,[(2,1,2),(1,5,3)]),(2,[(2,1,2),(1,5,3),(1,3,4)]),(2,[(2,1,2),(3,5,0)]),(2,[(2,1,3),(3,5,0)]),(2,[(2,2,3),(1,3,4)]),(2,[(3,1,0),(1,3,4)]),(2,[(3,3,4)]),(3,[(0,1,0)]),(3,[(2,1,3),(3,5,0)]),(4,[(1,0,4),(3,3,5)]),(4,[(1,2,4)]),(4,[(1,2,4),(0,0,5)]),(4,[(1,3,4),(0,0,5)]),(4,[(2,0,3),(1,5,4)]),(6,[(1,0,1)]),(6,[(2,0,3)]),(7,[(1,0,1)]),(8,[]),(9,[(0,0,1),(1,2,3)]),(10,[(0,1,0),(1,2,3)]),(10,[(1,0,2)]),(10,[(1,1,2)]),(10,[(2,0,4)]),(10,[(2,1,4)]),(28,[]),(0,[(0,0,1),(1,3,4)]),(0,[(0,0,3)]),(0,[(1,0,1),(1,3,4)]),(0,[(1,0,2),(1,3,4)]),(0,[(2,0,1),(1,3,4)]),(0,[(2,0,2),(1,3,4)]),(0,[(3,0,1)]),(1,[(2,1,0),(0,0,2)]),(2,[(0,0,1),(0,0,2)]),(2,[(0,0,1),(3,5,2)]),(2,[(1,0,1),(2,5,3),(0,6,4)]),(2,[(1,0,1),(2,5,3),(3,3,4)]),(2,[(1,0,3),(0,1,5)]),(3,[(0,0,1),(1,3,4)]),(3,[(0,0,1),(2,0,4)]),(3,[(1,0,3),(0,5,1)]),(3,[(1,1,3),(0,5,0)]),(3,[(2,1,4),(3,5,0)]),(3,[(3,0,1)]),(4,[(1,0,2),(2,5,4)]),(5,[(0,1,0)]),(5,[(0,2,0)]),(5,[(0,3,0)]),(7,[(2,0,1)]),(9,[(1,1,2)]),(9,[(2,1,0)]),(19,[]),(0,[(0,0,4)]),(0,[(0,1,0)]),(0,[(1,0,1),(1,3,4),(0,5,6)]),(0,[(1,0,1),(2,5,2),(1,3,4)]),(0,[(1,0,2),(1,3,4),(0,6,5)]),(1,[(0,0,1),(1,3,4)]),(1,[(0,0,1),(1,5,3)]),(1,[(0,0,1),(1,5,3),(1,3,4)]),(1,[(0,1,0),(0,1,2)]),(1,[(0,1,0),(0,5,2)]),(1,[(1,0,2),(0,1,5),(1,3,4)]),(1,[(1,3,4),(0,0,5)]),(1,[(2,0,1),(3,5,2)]),(1,[(2,1,2)]),(1,[(3,1,3)]),(2,[(0,0,1),(0,5,2)]),(2,[(0,1,0)]),(2,[(1,1,2),(0,0,5),(1,3,4)]),(2,[(2,0,1),(0,1,2)]),(2,[(2,1,0),(3,5,2)]),(3,[(0,1,4),(3,5,0)]),(3,[(2,0,1),(2,0,4)]),(4,[(0,0,1),(1,5,2)]),(4,[(0,1,0)]),(4,[(2,1,0),(2,1,3)]),(6,[(1,1,3)]),(8,[(1,0,1)]),(8,[(1,0,1),(2,4,3)]),(8,[(2,0,1)]),(9,[(0,1,0),(1,2,3)]),(9,[(1,0,1),(2,5,2)]),(9,[(1,1,4)]),(9,[(1,2,4)]),(9,[(3,1,0)]),(10,[(0,0,1)]),(10,[(0,1,0),(1,5,2)]),(10,[(1,1,0)]),(10,[(2,0,1)]),(15,[]),(18,[(1,2,3)]),(21,[(1,2,3)]),(29,[]),(0,[(0,0,1),(1,3,2)]),(0,[(0,0,1),(1,5,3)]),(0,[(0,0,1),(2,0,2)]),(0,[(0,0,1),(2,0,4)]),(0,[(0,1,0),(2,1,4)]),(0,[(0,1,0),(2,5,4)]),(0,[(1,0,1),(0,5,2)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,1,2)]),(0,[(1,1,3),(1,0,2)]),(0,[(1,1,3),(2,0,2)]),(0,[(1,1,4)]),(0,[(1,1,4),(0,5,2)]),(0,[(1,1,4),(2,0,2)]),(0,[(2,0,1),(1,3,2)]),(0,[(2,0,1),(2,0,2)]),(0,[(2,0,1),(2,0,4)]),(0,[(2,0,4),(1,1,2)]),(0,[(2,0,4),(2,0,2)]),(0,[(2,1,0)]),(0,[(2,1,0),(2,1,4)]),(0,[(2,1,3)]),(0,[(2,1,3),(2,0,2)]),(0,[(2,1,4),(1,0,2)]),(0,[(2,1,4),(2,0,2)]),(1,[(0,0,1),(0,0,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(3,5,1)]),(1,[(0,0,3),(3,5,1)]),(1,[(0,1,0),(0,5,2),(1,3,4)]),(1,[(0,1,0),(1,2,3)]),(1,[(0,1,0),(1,5,2)]),(1,[(0,1,0),(2,1,3)]),(1,[(0,1,0),(2,2,3)]),(1,[(0,1,0),(2,2,3),(1,3,4)]),(1,[(0,1,2),(1,5,3)]),(1,[(0,2,3)]),(1,[(1,0,2),(1,1,3)]),(1,[(1,0,2),(2,1,3)]),(1,[(1,1,2),(1,0,3)]),(1,[(2,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2),(3,5,1),(1,3,4)]),(1,[(2,0,3)]),(1,[(2,1,0),(1,2,3)]),(1,[(2,1,0),(2,1,3)]),(1,[(3,0,1),(1,3,4)]),(1,[(3,0,2)]),(1,[(3,0,2),(0,0,1)]),(1,[(3,0,3)]),(1,[(3,1,2)]),(1,[(3,1,2),(0,0,1)]),(2,[(0,0,1),(0,5,2),(1,3,4)]),(2,[(0,0,1),(2,0,2)]),(2,[(0,0,1),(2,0,3)]),(2,[(0,0,1),(2,2,3)]),(2,[(0,0,1),(2,2,3),(1,3,4)]),(2,[(0,1,0),(2,1,2)]),(2,[(0,1,0),(2,5,2)]),(2,[(0,1,2),(3,5,0)]),(2,[(0,1,3)]),(2,[(1,1,2)]),(2,[(1,1,2),(1,3,4),(0,5,6)]),(2,[(1,1,2),(2,0,3)]),(2,[(2,0,1),(2,0,2)]),(2,[(2,0,1),(2,0,3)]),(2,[(2,0,2),(1,1,3)]),(2,[(2,0,2),(2,0,3)]),(2,[(2,0,3),(0,1,2)]),(2,[(2,1,0)]),(2,[(2,1,0),(2,1,2)]),(2,[(2,1,2),(1,0,3)]),(2,[(2,1,2),(2,0,3)]),(2,[(3,0,1)]),(2,[(3,0,3)]),(2,[(3,1,3)]),(2,[(3,2,3),(0,0,2)]),(3,[(0,1,0),(2,1,4)]),(3,[(1,0,1),(1,3,4)]),(3,[(1,1,4),(0,5,2)]),(3,[(2,0,1),(1,3,4)]),(3,[(2,1,0)]),(3,[(2,1,0),(2,1,4)]),(4,[(0,0,1),(1,2,3)]),(4,[(0,0,1),(1,2,4)]),(4,[(0,0,1),(2,0,3)]),(4,[(0,0,1),(2,0,4)]),(4,[(0,1,0),(2,1,3)]),(4,[(0,1,0),(2,5,3)]),(4,[(1,0,1),(0,4,5)]),(4,[(1,0,1),(1,2,3)]),(4,[(1,0,2),(1,1,4)]),(4,[(1,0,4),(1,2,3)]),(4,[(1,1,2),(1,0,4)]),(4,[(1,1,2),(2,0,4)]),(4,[(1,1,3)]),(4,[(1,1,3),(2,0,4)]),(4,[(1,1,4)]),(4,[(2,0,1),(1,2,3)]),(4,[(2,0,1),(1,2,4)]),(4,[(2,0,1),(2,0,3)]),(4,[(2,0,1),(2,0,4)]),(4,[(2,0,3),(1,1,4)]),(4,[(2,0,3),(2,0,4)]),(4,[(2,0,4),(1,2,3)]),(4,[(2,1,0)]),(4,[(2,1,2)]),(4,[(2,1,2),(2,0,4)]),(4,[(2,1,3),(1,0,4)]),(4,[(2,1,3),(2,0,4)]),(4,[(3,0,1),(1,1,3)]),(5,[(2,3,2)]),(5,[(2,3,2),(1,2,4)]),(6,[(1,1,2)]),(6,[(1,3,1),(1,2,4)]),(6,[(2,1,2)]),(7,[(0,0,1),(0,0,2)]),(7,[(0,0,1),(0,4,2)]),(7,[(0,0,1),(3,4,2)]),(7,[(0,0,2)]),(7,[(0,1,0)]),(7,[(0,1,2),(3,4,0)]),(8,[(1,1,0),(2,4,2)]),(8,[(2,0,3)]),(8,[(2,1,3),(0,0,3)]),(8,[(3,1,0)]),(9,[(0,1,0),(1,5,2)]),(9,[(1,0,4)]),(9,[(2,1,4)]),(10,[(1,0,4)]),(10,[(1,1,0),(2,5,2)]),(19,[(1,2,3)])]
def stopt : Tabs := (stopC.map (mkCut true stopZ),[(38,6),(26,18),(22,18),(22,20),(21,20),(22,6),(35,3),(7,3),(41,9),(45,37),(11,3),(19,3),(46,42),(25,17),(21,17),(21,37),(7,5),(58,42),(21,5),(26,24),(25,24),(7,6),(11,9),(11,10),(19,18),(38,36),(25,9),(19,17),(41,40),(26,10),(38,37),(53,37),(15,13),(53,52),(35,34),(15,14),(58,50),(35,33),(53,49),(45,44),(46,44),(7,4),(29,13),(43,42),(51,49),(29,28),(38,42),(7,37),(11,42),(19,2),(25,13),(25,16),(30,28),(35,1),(35,2),(35,42),(41,33),(41,42),(45,13),(51,50),(57,56)],[],[[0,2]])
theorem stopW : TabsP true stopR stopT stopt := ⟨cutsGood stopY (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def stopD10 : List StD := [
([w0,w1,w2,w3,w4,w5],[[3,4,16,21,5000],[517,2,7,4,5000],[520,1,5000,10,23],[507,5,11,4],[533,0,537,6],[517,14,2,3,5000],[520,13,5000,1,22],[507,18,5000,5,3],[533,8,537,0],[520,1,9,12,517],[517,7,5,2,507],[533,6,537,0],[520,10,5000,26,1,507],[533,0,537,8],[533,0,537,15,5]])]
noncomputable def stopD9 : List StD := [
([w6,w0,w1,w2,w3,w4,w5],[[500],[501],[506,2,7,512,5000],[518,1,5000,10,505],[503,5,11],[519,0,549,6],[500,501,30,3,4],[506,2,501,4,5000,7],[518,1,501,20,4],[503,5,501,4,11],[519,0,549,6],[506,14,500,3,5000,2],[518,13,500,19,3],[503,18,500,3,5000,5],[519,8,549,0],[518,1,9,12,506],[506,7,5,2,503],[519,6,549,0],[518,10,5000,26,1,503],[519,0,549,8],[519,0,549,15,5]]),
([w0,w1,w9,w2,w3,w4,w5],[[500,501,30],[500,501,4],[581,2,501,21],[575,1,501,23],[528,5,501,24],[546,0,563,6],[500,3],[581,14,500,16],[575,13,500,22],[528,18,500,27],[546,8,563,0],[581,500,517,512,5000],[575,500,520,505],[528,500,507],[546,500,533,537],[575,1,9,12,581],[581,7,556,5,2],[546,6,563,0],[575,10,526,26,1],[546,0,563,8],[546,0,563,15,5]]),
([w8,w0,w1,w2,w3,w4,w5],[[500,4],[500,16],[548,2,500,512,14],[543,1,500,505,13],[513,5,500,18],[551,0,554,8],[500,3,501,41],[548,2,501,21,5000,7],[543,1,501,23,21],[513,5,501,24,21],[551,0,554,6],[548,14,500,3],[543,13,500,19],[513,18,500,3],[551,8,554,0],[543,1,9,12,548],[548,7,5,2,513],[551,6,554,0],[543,10,526,26,1],[551,0,554,8],[551,0,554,15,5]]),
([w0,w1,w2,w23,w3,w4,w5],[[501,4,21],[517,501,4],[517],[615,1,501,35],[552,5,501,4],[597,0,577,6],[517,7,14],[501,5000,19,500],[615,13,508,1],[552,18,5,3,5000],[597,8,577,0],[517,501,2],[615,1,517,512],[517,14,7],[597,6,517,38,7],[615,1,501,505],[552,29,501],[597,501,533,537],[615,10,508,1],[597,0,577,8],[597,0,577,15,754]]),
([w13,w0,w1,w2,w3,w4,w5],[[505,501,21],[520],[651,14,505,512,2],[520,500],[536,18,505,5],[588,8,570,0],[19,4,500,22],[651,2,508,7],[520,13,505],[536,5,11,4],[588,0,570,6],[651,14,500,32,508,2],[520,500,22],[536,18,500,19,526,5],[588,8,570,0],[520,9,13],[651,7,508,2],[588,6,570,0],[520,13,9],[588,0,520,9,13],[588,0,570,15,663]]),
([w0,w1,w2,w24,w3,w4,w5],[[500,3,16],[517,7,2],[500,20,501],[601,1,508,10],[535,5,11,4],[586,0,578,6],[517,500,3],[517],[601,13,500,32],[535,18,500,3],[586,8,578,0],[517,500,14],[601,1,517,12,2],[517,2,7],[586,6,517,12,2],[601,13,500,505],[535,26,500],[586,8,578,0],[601,10,508,1],[586,0,578,8],[586,0,578,15,754]]),
([w11,w0,w1,w2,w3,w4,w5],[[520],[505,500,16,5000],[650,2,505,512,7],[520,501],[522,5,505,11],[587,0,569,6],[3,20,501,23],[650,2,501,35,508,7],[520,501,23],[522,5,501,20,23],[587,0,569,6],[650,14,508,2],[520,1,505],[522,18,5,3,5000],[587,8,569,0],[520,505],[650,7,508,2],[587,6,569,0],[520,1,522,26],[587,0,520,36,1],[587,0,569,15,663]]),
([w0,w1,w2,w3,w4,w38,w5],[[501,4,24],[562,2,501,4],[534,1,501,20],[507,501,4],[507],[608,0,659,6],[562,14,2,3,5000],[534,13,5000,1,22],[507,11,18],[501,5000,25,500],[608,8,659,0],[534,1,9,12,562],[562,7,507,18,2],[562,12,501,512],[608,6,659,0],[534,10,507,26,1],[534,501,520,505],[608,0,659,8],[507,501,5],[608,0,507,31,11],[608,0,659,6]]),
([w10,w0,w1,w2,w3,w4,w5],[[507],[502,3,565,500,16,5000],[524,2,565,512,7,502],[521,1,565,505,10,502],[507,501],[599,0,624,6],[3,4,501,24],[524,2,501,4,556,7],[521,1,501,20,4],[507,501,4],[599,0,624,6],[524,14,2,3],[521,13,1,22],[507,5,3],[599,8,624,0],[521,1,9,12,524],[524,7,507,5,2],[599,6,624,0],[521,10,507,29,1],[599,0,624,8],[599,0,507,17,5]]),
([w0,w1,w2,w3,w12,w4,w5],[[3,4,16,21,5000],[517,512],[520,9,505],[505,24,501],[530,5,11,4],[598,0,583,6],[517,12,512],[520,505],[505,5000,27,500],[530,18,5000,5,3],[598,8,583,0],[520,517],[520],[517,512],[598,6,517,12,0],[520,517],[520,505],[598,0,520,9,8],[530,11,505],[598,6,583,0],[598,0,583,15,663]]),
([w0,w1,w2,w3,w4,w39,w5],[[3,4,556,21],[517,14,2],[679,1,508,10],[507,18,5],[512,23,501],[630,0,747,6],[517,2,14],[679,13,508,1],[507,5,18],[512,5000,22,500],[630,8,747,0],[679,1,517,512],[517,507],[517,507],[630,6,517,38,2],[679,10,507,42,1],[679,10,512,505],[630,0,747,8],[517],[630,0,507,31,5],[630,6,747,0]]),
([w0,w1,w2,w3,w4,w7],[[3,4,16,21,5000],[529,2,7,4,5000],[527,1,5000,10,23],[507,15,17],[537,0,6],[529,14,2,3,5000],[527,13,5000,1,22],[507,17,15],[537,8,0],[527,1,9,12,529],[529,7,507,15,2],[529,7,537,0],[527,10,507,17,1],[527,10,537,8],[533]]),
([w22,w0,w1,w2,w3,w4],[[533,6,0],[533,0,8],[533,0,6],[533,8,0],[533,507,15],[3,4,16,21,5000],[743,2,754,7],[686,1,663,10],[507,11,5],[743,14,754,2],[686,13,663,1],[507,5,18],[686,1,663,9],[743,7,507,5,2],[686,10,507,26,1]])]
noncomputable def stopD8 : List StD := [
([w6,w0,w1,w2,w17,w3,w4,w5],[[594],[571],[506,540],[506],[1,862,10,508],[5,697,11],[0,832,6,811],[571,594,30,3,4],[506,7,540],[506,500,4],[1,4,10,20],[5,28,11,4],[0,4,6,28],[506,7,540],[506,501,3],[13,3,1,19],[18,25,5,3],[8,3,0,25],[506,540,2],[1,7,9,540,506],[11,7,5,540,506],[6,7,0,811],[1,518,10,539],[26,503,5,540],[8,519,0,549],[5,10,26,1],[0,1,8,9],[0,5,31,711]]),
([w25,w6,w0,w1,w2,w3,w4,w5],[[547],[595,585],[595,604],[2,805,7,823],[595,10],[5,744,11,595],[0,790,6,812],[544],[541],[2,889,7,508],[1,547,595],[5,699,11,525],[0,836,6,919],[541,544,30,3,4],[2,20,7,4],[1,4,13,20],[5,28,11,4],[0,4,6,28],[14,19,2,3],[13,3,1,19],[18,25,5,3],[8,3,0,25],[1,2,9,12],[11,7,5,2],[6,2,0,12],[5,9,26,1],[0,1,8,9],[0,5,31,951]]),
([w6,w0,w1,w2,w3,w4,w15,w5],[[555],[550],[2,618,7,5000],[1,639,10,5000],[503,525,502],[503],[0,606,6,553],[550,555,30,3,4],[2,20,7,4],[1,4,10,20],[503,11,509,4],[503,500,4],[0,4,6,28],[14,19,2,3],[13,3,1,19],[503,11,525,3],[503,501,3],[8,3,0,25],[1,2,9,12],[11,7,2,503],[506,12,540,2],[6,2,0,12],[11,10,5000,1,503],[518,9,539,1],[0,1,8,9],[503,525],[0,11,503,553],[0,519,6,549]]),
([w0,w1,w2,w3,w4,w15,w5],[[503,555,27,3,550,4],[618,2,550,4,605],[639,1,550,20,523],[503,11,502],[503,555],[606,0,553,6],[618,14,555,3,605],[639,13,555,19,523],[503,11,502],[503,550],[606,8,553,0],[639,1,523,9],[618,7,503,502],[618,12,502,512],[606,6,553,0],[639,10,503,502],[639,9,502,505],[606,0,553,8],[503,502,5],[606,0,503,553,11],[606,0,553,6]]),
([w40,w6,w0,w1,w2,w3,w4,w5],[[503],[596],[565],[2,506,7,540],[1,518,10,539],[525,503,11],[0,519,6,549],[511],[579],[2,649,7,525],[1,641,10,5000,525],[5,503,525,502],[0,607,6,658],[579,511,30,3,4],[2,20,7,4],[1,4,10,20],[5,28,18,4],[0,4,6,28],[14,19,2,3],[13,3,1,19],[18,25,5,3],[8,3,0,25],[1,2,9,12],[26,7,5,2],[6,2,0,12],[5,10,26,1],[0,1,8,9],[0,5,503,31]]),
([w40,w0,w1,w2,w3,w4,w5],[[502,513],[502,780],[649,2,502,512,7],[641,1,502,505,10],[503,502,11],[607,0,658,6],[503,511,27,3,579,4],[649,2,579,4,509,7],[641,1,579,20,509,4],[503,18,5],[607,0,658,6],[649,14,511,3,525,2],[641,13,511,19,525,3],[503,5,18],[607,8,658,0],[641,1,523,9],[649,7,503,5,2],[607,6,658,0],[641,10,503,26,1],[607,0,658,8],[607,0,503,31,5]]),
([w13,w6,w0,w1,w2,w3,w4,w5],[[547,616,501],[4,547,595,501,585],[547],[14,805,2,823],[500],[18,744,5,585,595],[8,790,0,812],[500],[541],[2,888,7,759],[13,547,595],[5,908,11,523],[0,835,6,918],[500,541,4],[2,20,7,4],[547,13,595],[5,28,11,4],[0,4,6,28],[14,19,2,52],[13,547,500],[18,40,5,19],[8,19,0,40],[13,2,9,12],[11,7,5,2],[6,2,0,12],[5,9,26,13],[0,13,8,9],[0,5,526,31]]),
([w11,w6,w0,w1,w2,w3,w4,w5],[[518,589,500],[518],[3,518,539,500,604],[2,506,7,540],[501],[5,503,11,604,539],[0,519,6,549],[544],[501],[2,884,7,760],[1,518,539],[5,776,11,523],[0,834,6,916],[501,544,3],[2,20,7,45],[1,518,501],[5,28,11,20],[0,20,6,28],[14,19,2,3],[518,1,539],[18,25,5,3],[8,3,0,25],[1,2,539,518],[11,7,5,2],[6,2,0,12],[5,518,1,776,26],[0,1,8,36],[0,5,31,627]]),
([w10,w6,w0,w1,w2,w3,w4,w5],[[503,513,500],[503],[3,503,565,500],[2,506,7,540],[1,518,10,539],[501],[0,519,6,549],[511],[501],[2,885,7,573],[1,863,10,545],[5,503,509,502],[0,833,6,917],[501,511,3],[2,20,7,4],[1,4,10,20],[5,503,501],[0,4,6,33],[14,19,2,3],[13,3,1,19],[503,5,761,3],[8,3,0,25],[1,2,9,12],[29,7,5,2],[6,2,0,12],[5,10,29,1],[0,1,8,9],[0,5,503,17]]),
([w6,w0,w1,w2,w3,w12,w4,w5],[[514],[516],[12,506,540],[9,518,539],[525,539],[5,775,11,523],[0,762,6,914],[516,514,30,3,4],[12,20,516,4],[518,9,539],[509,539,501],[5,28,11,4],[0,4,6,28],[506,12,540],[9,3,514,19],[525,539,5000,500],[18,25,5,3],[8,3,0,25],[518,506],[518],[11,12,5,540,506],[6,762,0,12],[518,506],[5,9,26,539,518],[0,762,8,9],[11,503,5,539],[6,519,0,549],[0,5,31,627]]),
([w6,w0,w1,w2,w3,w4,w39,w5],[[626],[709],[2,506,540],[1,861,10,821],[5,503,502],[525,540,715,556],[0,831,6,915],[709,626,30,3,4],[2,20,14,4],[1,4,10,20],[5,28,18,4],[509,28,501,4],[0,4,6,28],[14,19,2,3],[13,3,1,19],[18,25,5,3],[525,540,556],[8,3,0,25],[1,2,9,540,506],[506,503],[506,503],[6,2,0,38],[5,10,42,1],[518,10,539,1],[0,1,8,9],[506],[0,5,503,31],[6,519,0,549]]),
([w6,w0,w1,w2,w3,w4,w7],[[504],[510],[561,2,7,559,5000],[557,1,5000,10,532],[503,15],[549,0,6],[504,510,30,3,4],[561,2,510,4,556,7],[557,1,510,20,4],[503,15,17],[549,0,6],[561,14,504,3,5000,2],[557,13,504,19,526,3],[503,17,15],[549,8,0],[557,1,9,12,561],[561,7,503,15,2],[561,7,549,0],[557,10,503,17,1],[557,10,549,8],[519]]),
([w22,w6,w0,w1,w2,w3,w4],[[519,6,0],[519,6,0],[519,0,8],[519,0,6],[519,8,0],[519,503,15],[515],[542],[720,2,711,7],[667,1,627,10],[503,11,5],[515,542,30,3,4],[720,2,542,4,711],[667,1,542,20,627],[503,11,5],[720,14,515,3,711],[667,13,515,19,627],[503,5,18],[667,1,627,9],[720,7,503,5,2],[667,10,503,26,1]]),
([w14,w0,w1,w2,w4,w5],[[501,23,21],[500,22,16],[729,12,505,9,2],[568,26,505,1,10],[574,8,591,0],[500,19,16],[729,2,501,21],[568,5,501,20],[574,0,591,6],[729,14,500,16],[568,18,500,19],[574,8,591,0],[729,7,508,2],[574,6,591,0],[574,0,591,15,5]]),
([w16,w0,w1,w2,w3,w4,w5],[[528,501],[528,500],[567,2,502,512,7],[558,1,502,505,10],[528,500],[531,502,533,0,537],[500,3,16],[567,2,501,4],[558,1,501,23],[528,501,4],[531,0,538,6],[567,14,500,3],[558,13,500,22],[528,500,3],[531,8,538,0],[558,1,523,9],[567,7,528,502],[531,6,538,0],[558,10,528,502],[531,0,538,8],[531,0,528,538]]),
([w16,w0,w1,w2,w3,w5],[[501,4,21],[500,3,16],[567,2,596,5,502,7],[558,1,596,26,502,10],[531,5,538,0,15],[500,3,16],[567,2,501,4],[558,1,501,23],[531,0,538,6],[567,14,500,3],[558,13,500,22],[531,8,538,0],[558,1,9,12,567],[531,6,538,0],[531,0,538,8]]),
([w0,w1,w9,w2,w3,w12,w4,w5],[[516,514,30],[616,514],[12,23,516,21],[575,9,516,23],[516,24,21],[5,21,11,24],[0,21,6,34],[589,514],[581,12,514,16],[9,16,514,22],[514,27,16],[18,16,5,27],[8,16,0,37],[581,12,514,512],[575,9,514,505],[514,712],[514,909,530,523],[514,764,598,921,583],[575,581],[575],[11,12,5,825,581],[6,764,0,12],[575,581],[5,9,26,712,575],[0,764,8,9],[11,528,5,712,526],[6,546,0,563],[0,5,526,31]]),
([w0,w1,w9,w2,w3,w4,w7],[[504,510,30],[504,780],[690,2,510,21],[644,1,510,23],[528,15,17],[563,0,6],[504,3],[690,14,504,16],[644,13,504,22],[528,17,15],[563,8,0],[690,504,529,559,5000],[644,504,527,532],[528,15,504],[563,504],[644,1,526,9],[690,7,528,15,2],[690,7,563,0],[644,10,528,17,1],[644,10,563,8],[546]]),
([w22,w0,w1,w9,w2,w3,w4],[[546,6,0],[546,0,8],[546,0,515],[546,0,6],[546,8,0],[546,528,15],[515,542,30],[515,768],[725,2,542,21],[675,1,542,23],[528,11,5],[515,3],[725,14,515,16],[675,13,515,22],[528,5,18],[725,515,743,815,5000],[675,515,686,753],[528,5,515],[675,1,753,9],[725,7,528,5,2],[675,10,528,26,1]]),
([w6,w0,w1,w2,w3,w4,w5],[[500],[500,501],[506,7,2],[547,10,1],[503,11,5],[519,6,0],[500,501],[506,7,2],[547,10,1],[503,11,5],[519,6,0],[506,2,14],[547,1,13],[503,5,18],[519,0,8],[547,9,1],[506,2,7],[519,0,6],[547,1,10],[519,8,0],[519,503,15]]),
([w0,w1,w2,w3,w4,w126,w5],[[500,3,27],[733,2,579,4,605],[683,1,579,23,523],[513,18,502],[513,502],[633,0,706,6],[733,14,500,3],[683,13,500,19],[513,500,3],[513,500],[633,8,706,0],[683,1,523,9],[733,7,513,18,2],[733,7,502,512],[633,6,706,0],[683,10,513,26,1],[683,10,502,505],[633,0,706,8],[513,500],[633,0,513,31,18],[633,0,706,8]]),
([w13,w30,w0,w1,w2,w3,w4,w5],[[616,547,541],[4,541,787,585],[616],[14,900,2,826],[500],[18,912,5,585,787],[8,850,0,936],[500],[541,547],[7,901,2,759],[13,616,541,505],[11,913,5,523],[6,851,0,813],[541,4,500],[2,20,7,4],[616,13,541,20],[5,28,11,4],[0,4,6,28],[14,22,2,32],[13,616,500],[18,22,5,500,525],[8,22,0,813],[13,2,9,12],[11,7,5,2],[6,2,0,12],[5,9,26,13],[0,13,8,9],[0,5,526,31]]),
([w11,w8,w0,w1,w2,w3,w4,w5],[[543,547,544],[543],[3,544,572,604],[2,548,7,664],[501],[5,513,11,604,572],[0,551,6,554],[544,547],[544,16],[2,895,14,760],[1,543,544,505],[5,810,18,523],[0,847,8,931],[3,544,501],[2,23,7,35],[1,543,501],[5,23,11,501,509],[0,23,6,43],[14,19,2,3],[543,1,544,19],[18,25,5,3],[8,3,0,25],[1,2,572,543],[11,7,5,2],[6,2,0,12],[5,543,1,810,26],[0,1,8,36],[0,5,526,31]]),
([w10,w8,w0,w1,w2,w3,w4,w5],[[513,503,511],[513],[3,511,565],[2,548,7,664],[1,543,10,572],[501],[0,551,6,554],[511,503],[511,16],[2,896,14,573],[1,876,13,545],[5,513,511,502],[0,846,8,932],[3,511,501],[2,24,7,501,509],[1,24,10,501,509],[5,513,501],[0,24,6,59],[14,19,2,3],[13,3,1,19],[513,5,511,3],[8,3,0,25],[1,2,9,12],[29,7,5,2],[6,2,0,12],[5,10,29,1],[0,1,8,9],[0,5,513,17]]),
([w8,w0,w1,w2,w3,w12,w4,w5],[[514,547],[514,16],[12,548,514,512],[543,9,514],[514,572,5000],[5,911,18,523],[0,766,8,929],[3,514,516,41],[12,23,516,21],[543,9,572],[509,24,501,21],[5,21,11,24],[0,21,6,34],[548,12,514,3],[9,3,514,19],[514,572],[18,25,5,3],[8,3,0,25],[543,548],[543],[11,12,5,664,548],[6,766,0,12],[543,548],[5,9,26,572,543],[0,766,8,9],[11,513,5,572,526],[6,551,0,554],[0,5,526,31]]),
([w8,w0,w1,w2,w3,w4,w39,w5],[[626,506],[626,16],[2,548,14],[1,875,13,821],[5,513,18],[626,664,715],[0,845,8,930],[3,626,709,41],[2,23,14,21],[1,21,10,23],[5,21,18,24],[509,23,501,21],[0,21,6,34],[14,19,2,3],[13,3,1,19],[18,25,5,3],[626,664,556],[8,3,0,25],[1,2,9,664,548],[548,513],[548,513],[6,2,0,38],[5,10,42,1],[543,10,572,1],[0,1,8,9],[548],[0,5,513,31],[6,551,0,554]]),
([w8,w0,w1,w2,w3,w4,w7],[[504,503],[504,16],[693,2,504,559,14],[647,1,504,532,13],[513,15,17],[554,0,8],[504,3,510,41],[693,2,510,21,556,7],[647,1,510,23,526],[513,15,17],[554,0,6],[693,14,504,3],[647,13,504,19],[513,17,15],[554,8,0],[647,1,526,9],[693,7,513,15,2],[693,7,554,0],[647,10,513,17,1],[647,10,554,8],[551]]),
([w22,w8,w0,w1,w2,w3,w4],[[551,8,0],[551,6,0],[551,0,8],[551,0,6],[551,8,0],[551,513,15],[515,519],[515,16],[734,2,515,817,14],[684,1,515,785,13],[513,18,5],[515,3,542,41],[734,2,542,21,817],[684,1,542,23,785],[513,11,5],[734,14,515,3],[684,13,515,19],[513,5,18],[684,1,785,9],[734,7,513,5,2],[684,10,513,26,1]]),
([w27,w0,w1,w2,w3,w4,w5],[[500],[518,500,22],[731,2,508,7],[518,10,1],[582,5,11,502,509],[611,0,623,6],[518,500,22],[731,2,751,4,508,7],[518,10,1],[582,5,751,4,509,11],[611,0,623,6],[731,14,500,3],[518,1,500,22],[582,18,500,3],[611,8,623,0],[518,505],[731,7,508,2],[611,6,623,0],[518,1,10],[611,0,518,36,1],[611,0,623,15,627]]),
([w0,w1,w2,w23,w3,w4,w61,w5],[[3,4,27,21],[692,550,4],[692],[1,4,10,35],[5,21,11,4],[550,39,4],[0,4,6,33],[14,19,7,3],[594,19,3],[13,3,1,19],[552,594,3],[906,552],[8,3,0,44],[692,550,2],[1,7,9,757,692],[11,7,5,14],[692,7,594,512],[6,7,0,38],[1,870,10,550,786],[29,552,5],[550,594],[550,838,839,922,928],[5,10,29,1],[615,9,594,958],[0,1,8,9],[602,594],[0,5,552,17],[8,597,0,577]]),
([w10,w0,w1,w2,w3,w19,w4,w5],[[703],[19,511,22],[2,892,7,960],[1,521,10],[502,511,565],[751],[0,842,6,926],[19,4,22,24],[2,20,7,4],[1,4,10,20],[509,4,511,501],[5,703,751,4],[0,4,6,33],[14,22,2,32],[521,511,22],[521],[703,5,511,19],[8,22,0,40],[1,2,545,521],[894,14,511,573],[29,7,5,2],[6,2,0,12],[521,511,13],[5,10,29,1],[0,1,8,36],[703,5,511,502],[511,844,599,927,624],[0,5,703,17]]),
([w66,w0,w1,w2,w3,w4,w5],[[524,552],[502,500,827],[524,7,2],[677,1,502,505,10],[552,501],[628,954,0,502,537],[501,4,21],[524,7,2],[677,1,501,20],[552,501,4],[628,0,781,6],[524,2,14],[677,13,508,1],[552,29,502],[628,8,781,0],[677,1,524,512],[524,2,7],[628,6,524,38,2],[677,10,552,29,1],[628,0,781,8],[628,0,552,17,29]]),
([w0,w1,w2,w23,w3,w4,w7],[[510,4,21],[529,510,4],[529],[645,1,510,35],[552,15,17],[577,0,6],[529,7,14],[510,5000,19,504],[645,13,564,1],[552,17,15],[577,8,0],[529,510,2],[645,1,529,559],[529,14,7],[529,14,7],[645,1,510,532],[552,15,17],[577,510],[645,10,552,17,1],[645,10,577,8],[597]]),
([w51,w0,w1,w2,w3,w4,w5],[[505],[589,784,22],[739,2,508,14],[589,13,1],[779,5,585,502,18],[638,0,707,8],[585,3,22],[739,2,541,21,508,7],[589,13,1],[779,5,541,24,509,21],[638,0,707,6],[739,14,784,3,508,2],[589,1,13],[779,18,784,3,585],[638,8,707,0],[589,9,1],[739,7,508,2],[638,6,707,0],[589,1,9],[638,0,589,9,1],[638,0,707,526,15,5]]),
([w0,w1,w2,w3,w4,w59,w5],[[585,3,22],[737,2,508,7],[560,13,1],[536,11,5],[502,665],[637,0,584,6],[737,14,942,3,508,2],[560,1,13],[536,5,502],[560,536],[637,8,584,0],[560,9,1],[737,7,536,5,2],[737,12,502,512],[637,6,584,0],[560,1,9],[560,1,9],[637,0,560,9,1],[536,505],[637,0,536,584,5],[637,8,584,0]]),
([w13,w0,w1,w2,w3,w4,w38,w5],[[4,541,24],[534],[14,902,2,758],[555],[18,536,11],[713,541,585],[8,854,0,939],[19,4,22,24],[2,20,7,4],[534,13,541,20],[536,541,4],[803,536],[0,4,6,33],[14,22,2,32],[13,534,555,22],[18,22,11,19],[525,40,500,22],[8,22,0,40],[13,2,9,12],[11,7,18,2],[651,12,541,759],[6,2,0,12],[11,9,26,13],[534,13,541,505],[0,13,8,9],[521,541],[0,11,536,31],[0,588,6,570]]),
([w10,w13,w0,w1,w2,w3,w4,w5],[[545,565,502],[536],[19,525,22,500],[2,651,7,759],[13,521,9],[541],[0,588,6,570],[4,545,501,509,24],[521],[14,903,2,573],[511],[29,536,5],[8,855,0,940],[19,4,22,24],[2,20,7,4],[521,13,545],[5,536,541,4],[0,4,6,33],[14,22,2,32],[13,521,511,22],[536,5,523],[8,22,0,40],[13,2,9,12],[29,7,5,2],[6,2,0,12],[5,9,29,13],[0,13,8,9],[0,5,536,17]]),
([w13,w0,w1,w2,w3,w4,w7],[[532,510,21,526],[527],[695,14,532,559,2],[527,504],[536,532],[570,8,0],[526,19,22],[695,2,564,7],[527,13,532],[536,15,17],[570,0,6],[695,14,504,32,564,2],[527,504,22],[536,17,15],[570,8,0],[527,9,13],[695,7,536,15,2],[695,7,570,0],[527,13,9],[527,13,570,8],[588]]),
([w33,w0,w1,w2,w3,w4,w5],[[500],[506,500,16],[506,7,2],[668,1,508,10],[654,5,11,502,509],[609,0,622,6],[506,500,16],[506,7,2],[668,1,571,20,508,10],[654,5,571,20,509,11],[609,0,622,6],[506,2,500,3],[668,13,500,19],[654,18,500,3],[609,8,622,0],[668,1,506,12,2],[506,2,7],[609,6,506,12,2],[668,10,508,1],[609,0,622,8],[609,0,622,15,711]]),
([w0,w1,w2,w24,w3,w4,w38,w5],[[3,4,16,24],[2,20,7,4],[571,20,4],[1,4,10,20],[535,571,4],[905,535],[0,4,6,33],[562,555,3],[562],[13,3,1,32],[18,16,11,3],[555,25,3],[8,3,0,25],[562,555,14],[1,2,9,12],[11,7,18,2],[562,2,12],[6,2,0,12],[13,868,1,555,713],[26,535,11],[555,571],[8,840,0,924],[11,10,26,1],[601,571,820,508],[0,1,8,9],[524,571],[0,11,535,31],[0,586,6,578]]),
([w10,w0,w1,w2,w24,w3,w4,w5],[[535],[3,511,16],[2,524,7],[502,511,565],[1,601,10,820],[571],[0,586,6,578],[3,4,16,24],[2,20,7,4],[509,20,511,501],[1,4,10,20],[5,535,571,4],[0,4,6,33],[524,511,3],[524],[13,3,1,32],[535,5,511,3],[8,3,0,25],[524,511,14],[1,2,9,12],[29,7,5,2],[6,2,0,12],[13,869,1,511,545],[535,5,511,502],[8,841,0,925],[5,10,29,1],[0,1,8,9],[0,5,535,17]]),
([w44,w0,w1,w2,w3,w4,w5],[[502,501,827],[602,535],[602,7,2],[669,1,502,505,10],[535,500],[610,8,592,0],[500,3,16],[602,7,2],[669,1,508,10],[535,26,502],[610,0,592,6],[602,2,14],[669,13,500,19],[535,500,3],[610,8,592,0],[669,1,602,12,2],[602,2,7],[610,6,602,12,2],[669,10,535,26,1],[610,0,592,8],[610,0,535,592,26]]),
([w0,w1,w2,w24,w3,w4,w7],[[504,3,16],[529,7,2],[504,20,510],[642,1,564,10],[535,15,17],[578,0,6],[529,504,3],[529],[642,13,504,32],[535,17,15],[578,8,0],[529,504,14],[642,1,529,12,2],[529,2,7],[529,2,7],[642,13,504,532],[535,15,504],[578,8,0],[642,10,535,17,1],[642,10,578,8],[586]]),
([w32,w0,w1,w2,w3,w4,w5],[[512],[620,782,16],[620,14,2],[681,1,508,13],[745,5,788,502,18],[614,0,625,8],[788,3,16],[620,14,2],[681,1,752,23,508,10],[745,5,752,24,509,23],[614,0,625,6],[620,2,14],[681,13,782,19,508,3],[745,18,782,3,788],[614,8,625,0],[681,1,620,12,2],[620,2,12],[614,6,620,12,2],[681,10,508,1],[614,0,625,8],[614,0,625,15,956]]),
([w0,w1,w2,w3,w4,w125,w5],[[604,4,23],[735,2,946,4,508,7],[534,13,1],[522,11,502],[534,522],[635,0,750,6],[735,14,508,2],[534,1,13],[522,11,18],[502,665],[635,8,750,0],[534,505],[735,7,522,18,2],[735,12,502,512],[635,6,750,0],[534,1,522],[534,1,522],[635,0,534,36,1],[522,505],[635,0,522,31,11],[635,0,750,6]]),
([w10,w11,w0,w1,w2,w3,w4,w5],[[521,522],[522],[3,509,544,16,565],[2,650,7,760],[1,521,545],[501],[0,587,6,569],[521],[3,545,511,16,604],[2,898,7,573],[501],[5,522,545,502],[0,849,6,934],[3,20,16,501,509],[2,20,7,45],[1,521,501],[5,522,501],[0,20,6,60],[14,22,2,3],[521,1,545],[522,5,523],[8,3,0,25],[1,2,545,521],[29,7,5,2],[6,2,0,12],[5,521,1,522],[0,1,8,36],[0,5,522,17]]),
([w11,w0,w1,w2,w3,w4,w61,w5],[[560],[3,544,27],[2,897,7,757],[550],[5,522,11],[786,544,604],[0,848,6,933],[3,20,27,23],[2,23,7,35],[1,560,550,23],[5,23,11,20],[509,28,544,501],[0,23,6,28],[14,19,2,3],[560,1,544,19],[522,544,3],[880,522],[8,3,0,44],[1,2,786,560],[11,7,5,2],[650,544,760,508],[6,2,0,12],[5,560,1,522],[560,1,544,505],[0,1,8,36],[874,544],[0,5,522,17],[8,587,0,569]]),
([w10,w46,w0,w1,w2,w3,w4,w5],[[573,565,502],[656],[3,525,16,500],[14,524,573],[1,871,10,959],[752],[0,852,6,937],[4,573,501,509,24],[524],[511],[13,872,1,545],[5,656,29],[0,853,6,938],[3,4,16,24],[524,14,573],[1,4,10,20],[5,656,752,4],[0,4,6,33],[14,524,511,3],[13,3,1,32],[656,5,605],[8,3,0,25],[1,14,9,573,524],[29,524,14,656],[6,14,0,38],[5,10,29,1],[0,1,8,9],[0,5,656,17]]),
([w11,w0,w1,w2,w3,w4,w7],[[527],[532,504,16,5000],[694,2,532,559,7],[527,510],[522,15,17],[569,0,6],[3,20,510,23,526],[694,2,510,35,564,7],[527,510,23],[522,15,17],[569,0,6],[694,14,564,2],[527,1,532],[522,17,15],[569,8,0],[527,532],[694,7,522,15,2],[694,7,569,0],[527,1,522],[527,1,569,8],[587]]),
([w34,w0,w1,w2,w3,w4,w5],[[500],[503,500,27],[576,2,7,512,509],[580,1,10,505,509],[503,11,5],[629,0,705,6],[503,500,27],[576,2,550,39,509,7],[580,1,550,28,509,10],[503,11,5],[629,0,705,6],[576,14,500,3],[580,13,500,19],[503,5,500,3],[629,8,705,0],[580,1,9,12,576],[576,7,503,5,2],[629,6,705,0],[580,10,503,29,1],[629,0,705,8],[629,0,503,17,5]]),
([w0,w1,w2,w3,w12,w4,w38,w5],[[3,4,16,24],[12,20,516,4],[534,9,516,20],[516,24,4],[530,516,4],[803,530],[0,4,6,33],[562,12,758],[9,3,713,534],[830,27,555,3],[18,16,11,3],[5000,25,514,3,516],[8,3,0,25],[534,562],[534],[11,12,18,530],[562,516,12],[6,765,0,12],[534,562],[11,9,26,530],[534,9,516,505],[0,765,8,9],[11,530,18],[713,516],[6,608,0,659],[521,516],[0,11,530,31],[0,765,6,923]]),
([w76,w0,w1,w2,w4,w5],[[657,534],[505,1,13],[728,12,505,9,2],[657,11,26],[666,0,746,6],[501,4,23],[728,2,501,4],[657,11,29],[666,0,746,6],[728,14,508,2],[657,11,18],[666,8,746,0],[728,7,657,18,2],[666,6,746,0],[666,0,657,31,11]]),
([w96,w0,w1,w2,w3,w4,w5],[[502],[621,783,27],[740,2,596,512,14],[682,1,596,505,13],[621,18,5],[636,0,708,8],[596,3,27],[740,2,579,21,509,7],[682,1,579,23,509,21],[621,18,5],[636,0,708,6],[740,14,783,3,596],[682,13,783,19,596],[621,5,18],[636,8,708,0],[682,1,526,9],[740,7,621,5,2],[636,6,708,0],[682,10,621,26,1],[636,0,708,8],[636,0,621,31,5]]),
([w10,w63,w0,w1,w2,w3,w5],[[502,5,500,11],[507],[502,500,18],[736,2,502,18,7],[685,1,502,26,10],[634,0,660,6],[502,501,5],[507],[736,2,502,5,7],[685,1,502,29,10],[634,8,660,0],[761,3,4,27,24],[736,2,579,4,605],[685,1,579,20,523],[634,0,660,6],[736,14,511,3,605],[685,13,511,19,523],[634,8,660,0],[685,1,523,9],[634,6,660,0],[634,0,660,8]]),
([w10,w0,w1,w2,w3,w12,w4,w5],[[530],[3,523,514,16,556],[12,524,573],[521,9,545],[502,545,565],[516],[0,767,6,935],[3,4,16,24],[12,20,516,4],[521,9,545],[509,24,501,4],[5,530,516,4],[0,4,6,33],[524,12,573],[9,3,545,521],[27,511,3,545],[530,5,523],[8,3,0,25],[521,524],[521],[29,12,5,530],[6,767,0,12],[521,524],[5,9,29,530],[0,767,8,9],[530,5,545,502],[6,599,0,624],[0,5,530,17]]),
([w21,w0,w1,w2,w3,w4,w5],[[505],[509,3,761,16,500,5000],[566,688],[566,9,1],[655,5,18,502,509],[612,0,603,8],[509,3,516,24,5000,16],[566,688,516,512],[566,9,1],[655,5,516,24,509,11],[612,0,603,6],[688,2,512],[566,1,9],[655,18,761,3,5000,16],[612,8,603,0],[566,9,1],[688,2,12],[612,6,688,12,2],[566,1,9],[612,0,566,9,1],[612,0,603,15,950]]),
([w29,w0,w1,w2,w3,w4,w5],[[502,501,665],[502,500,665],[617,696],[617,9,1],[530,505],[613,6,593,0],[3,4,526,16,556],[696,14,2],[617,13,1],[530,11,502],[613,0,593,6],[696,2,14],[617,1,13],[530,11,502],[613,8,593,0],[617,9,1],[696,2,12],[613,6,696,12,2],[617,1,9],[613,0,617,9,1],[613,0,530,593,11]]),
([w0,w1,w2,w3,w12,w4,w7],[[3,4,526,16,556],[529,559],[527,9,532],[532,24,510],[530,15,17],[583,0,6],[529,12,559],[527,532],[532,5000,27,504],[530,17,15],[583,8,0],[527,529],[527],[529,530,15],[529,12,583,0],[527,529],[527,530,17],[527,9,583,8],[530,15,532],[583,6,0],[598]]),
([w97,w0,w1,w2,w3,w4,w5],[[512],[715,500,5000,16],[590,14,2],[680,1,715,505,13],[590,698],[631,0,748,58],[509,28,709,23],[590,14,2],[680,1,709,23,508,10],[590,698,18,5],[631,0,748,6],[590,2,14],[680,13,508,1],[698,5,18],[631,8,748,0],[680,1,590,12,2],[590,2,12],[631,6,590,12,2],[680,10,698,29,1],[631,0,748,8],[631,0,698,31,5]]),
([w98,w0,w1,w2,w3,w4,w5],[[505],[714,500,526,22],[732,2,714,512,14],[600,13,1],[600,653],[632,0,749,8],[509,526,3,16],[732,2,944,21,508,7],[600,13,1],[600,653,26,5],[632,0,749,6],[732,14,508,2],[600,1,13],[653,5,26],[632,8,749,0],[600,505],[732,7,653,5,2],[632,6,749,0],[600,1,653],[632,0,600,36,1],[632,0,653,17,5]])]
noncomputable def stopD7 : List StD := [
([w0,w1,w2,w17,w3,w4,w15,w5],[[3,30,4],[20,4],[20,4],[4,10,1],[28,4],[28,4],[4,6,0],[19,3],[19,3],[3,1,13],[25,3],[25,3],[3,0,8],[2],[7,9,1],[7,824,11],[506,7,512],[7,0,6],[1,10],[503,11,502],[506,618,697],[8,0],[10,1],[9,1],[1,8,0],[5],[11,0],[0,6]]),
([w40,w0,w1,w2,w17,w3,w4,w5],[[21],[16],[506,7,512],[715],[1,10],[11],[0,6],[3,30,4],[20,4],[20,4],[4,10,1],[5,4,18],[4,6,0],[19,3],[19,3],[3,1,13],[18,3,5],[3,0,8],[2],[7,9,1],[7,5,26],[7,0,6],[1,10],[26,5],[8,0],[10,1],[1,8,0],[5,15,0]]),
([w65,w6,w0,w1,w2,w3,w4,w5],[[649,697],[4,39],[3,25],[2,7],[1,10],[5],[8,0],[21],[16],[2,7],[1,10],[26,502,697],[0,6],[30,3,4],[2,4,7],[4,10,1],[29,4,26],[4,6,0],[14,3,2],[3,1,13],[26,3,29],[3,0,8],[2,9,1],[7,2],[2,0,6],[10,1],[1,8,0],[0,17,26]]),
([w6,w0,w1,w2,w17,w3,w4,w7],[[21],[16],[561,756],[561],[1,10],[15,697],[0,6],[30,3,4],[20,4],[20,4],[4,10,1],[17,4,15],[0,4,6],[19,3],[19,3],[3,1,13],[15,3,25],[8,3,0],[2],[7,9,1],[7,15,17],[7,0,6],[1,10],[17,15],[8,0],[10,1],[10,1],[5]]),
([w6,w0,w1,w2,w3,w4,w58,w5],[[23],[22],[2,7],[1,505,795],[699,11,502],[547,795,699],[0,6],[30,3,4],[2,4,7],[4,13,1],[28,4],[28,4],[4,6,0],[14,3,2],[3,1,13],[25,3],[25,3],[3,0,8],[2,9,1],[7,2],[12,2],[2,0,6],[11,1,9],[10,1,9],[1,8,0],[5],[11,0],[0,6]]),
([w25,w0,w1,w2,w3,w4,w15,w5],[[24],[27],[2,7],[10],[744,11,957],[714],[0,6],[3,30,4],[2,4,7],[4,13,1],[28,4],[28,4],[4,6,0],[14,3,2],[3,1,13],[25,3],[25,3],[3,0,8],[2,9,1],[7,2],[12,2],[2,0,6],[11,1,9],[9,1],[1,8,0],[5],[11,0],[0,6]]),
([w25,w6,w0,w1,w2,w3,w4,w7],[[794],[828],[829],[2,7],[10],[15,744],[0,6],[23],[22],[2,7],[1,818,794],[15,699],[0,6],[30,3,4],[2,4,7],[4,13,1],[17,4,15],[0,4,6],[14,3,2],[3,1,13],[15,3,25],[8,3,0],[2,9,1],[7,2],[7,2],[9,1],[0,1,8],[5]]),
([w6,w0,w1,w2,w3,w15,w39,w5],[[24],[27],[2,824,618],[1,10],[503],[525,11],[0,6],[30,3,4],[2,4,14],[4,10,1],[5,4,18],[28,4],[4,6,0],[14,3,2],[3,1,13],[18,3,5],[525,3,11],[3,0,8],[2,9,1],[50,2,5],[7],[2,0,6],[5,1,9],[10,1],[1,8,0],[506,5],[5,6,0],[11,0,6]]),
([w6,w0,w1,w2,w3,w15,w7],[[661],[662],[2,687,7,5000],[1,640,10,5000],[503],[0,553,11],[662,661,30,3,4],[2,20,7,4],[1,4,10,20],[17,28,15,4],[0,553,11],[14,19,2,3],[13,3,1,19],[15,25,17,3],[8,553,11],[1,2,9,12],[17,12,15,2],[11,7,0,2],[15,9,17,1],[11,10,8,1],[0,519,11,15]]),
([w0,w1,w2,w3,w15,w7],[[503,661,27,3,662,4],[687,2,662,4,605],[640,1,662,20,523],[503,661],[553,0,11],[687,14,661,3,605],[640,13,661,19,523],[503,662],[553,8,11],[640,1,523,9],[687,12,502,15],[687,7,553,0],[640,9,502,17],[640,10,553,8],[553,0,11]]),
([w11,w6,w0,w1,w2,w3,w4,w7],[[557,877],[4],[3,504,829],[2,7],[10],[17,15],[0,6],[23],[16],[2,7],[1,755,557],[15,523,776],[0,6],[57,3,20],[2,7],[1,20,51],[17,15],[0,6],[14,3,2],[3,1,19],[15,3,25],[8,3,0],[2,12],[7,2],[7,2],[15,1,17],[0,1,8],[5]]),
([w50,w0,w1,w2,w3,w4,w5],[[525,572],[525,16],[2,798,804],[1,798,804],[5,507,525,502],[0,533,525,537],[3,4,27,24],[2,20,14,4],[1,4,13,20],[5,28,11,4],[0,4,6,28],[14,19,2,3],[13,3,1,19],[18,25,5,3],[8,3,0,25],[1,2,9,12],[11,12,5,2],[6,2,0,12],[5,9,26,1],[0,1,8,9],[0,5,31,948]]),
([w41,w6,w0,w1,w2,w3,w4,w5],[[539],[500,4,882],[501,3,879],[7,12],[10,9],[11,5],[6,0],[24],[27],[12,7],[9,10],[5,11],[0,6],[30,3,4],[12,4,7],[4,10,20],[5,4,11],[4,6,0],[19,3],[3,10,9],[18,3,5],[3,0,8],[7,9,10],[7,5,11],[7,0,6],[10,26,5],[10,8,0],[5,15,0]]),
([w41,w0,w1,w2,w3,w4,w5],[[24,500,4,615,881],[27,501,3,601,878],[7,716,12,771],[10,716,9],[11,507,5,502],[6,533,0,537],[3,4,27,24],[12,20,7,4],[716,10,539],[5,28,11,4],[0,4,6,28],[771,7,540],[9,3,10,19],[18,25,5,3],[8,3,0,25],[10,7,9,12],[11,7,5,540,771],[6,7,0,12],[5,10,26,539,716],[0,10,8,9],[0,5,31,949]]),
([w6,w21,w1,w2,w3,w4,w5],[[4,24,500,505],[516],[2,24,540,770],[1,24,539,797],[5,34,11,24],[0,24,6,34],[3,4,509,500],[2,20,797,770],[1,4,9,20],[5,28,18,4],[0,4,8,28],[770,2,540],[9,3,1,19],[18,25,5,3],[8,3,0,25],[1,2,9,12],[11,12,5,2],[6,2,0,12],[5,9,26,1],[0,1,8,9],[0,5,31,947]]),
([w29,w6,w0,w1,w2,w3,w4,w5],[[502,665],[4,28],[3,25],[2,12],[1,9],[5],[6,0],[21],[16],[2,512,886],[1,505,864],[775,11,502],[0,6],[30,3,4],[2,4,14],[4,13,1],[28,4],[4,6,0],[14,3,2],[3,1,13],[25,3],[3,0,8],[2,9,1],[11,2,12],[2,0,6],[11,1,9],[1,8,0],[11,0]]),
([w6,w0,w1,w2,w3,w12,w4,w7],[[21],[16],[12,756,561],[9,755,557],[755],[15,523,775],[0,6],[30,3,4],[12,4,20],[4,9,20],[4,510],[17,4,15],[0,4,6],[19,3],[3,19],[5000,3,504],[15,3,25],[8,3,0],[46,12,9],[2],[12,15,17],[6,0],[1],[9,17,15],[0,8],[503,15],[6,0],[5]]),
([w14,w0,w1,w2,w4,w7],[[510,23,21],[504,22,16],[691,12,532,9,2],[568,15,17],[591,8,0],[504,19,16],[691,2,510,21],[568,15,17],[591,0,6],[691,14,504,16],[568,17,15],[591,8,0],[691,7,568,15,2],[691,7,591,0],[574]]),
([w22,w14,w0,w1,w2,w4],[[574,0,8],[574,6,0],[574,0,8],[574,0,6],[574,568,15],[542,23,21],[515,22,16],[730,12,953,2],[568,5,26],[515,19,16],[730,2,542,21],[568,11,5],[730,14,515,16],[568,5,18],[730,7,568,5,2]]),
([w16,w0,w1,w2,w3,w7],[[528,510],[528,504],[723,2,502,15,7],[673,1,502,17,10],[531,538,0],[504,3,16],[723,2,510,4],[673,1,510,23],[538,0,6],[723,14,504,3],[673,13,504,22],[538,8,0],[673,1,523,9],[723,7,538,0],[673,10,538,8]]),
([w16,w22,w0,w1,w2,w3],[[531,0,538],[528,542],[528,515],[773,2,816,7],[719,1,710,10],[531,6,0],[531,0,8],[531,0,6],[531,8,0],[515,3,16],[773,2,542,4],[719,1,542,23],[773,14,515,3],[719,13,515,22],[719,1,710,9]]),
([w64,w16,w0,w1,w2,w3],[[531,538],[531,6,0],[531,0,8],[531,0,6],[531,8,0],[542,4,21],[515,3,16],[772,2,816,7],[718,1,710,10],[515,3,16],[772,2,542,4],[718,1,542,23],[772,14,515,3],[718,13,515,22],[718,1,710,9]]),
([w62,w16,w0,w1,w2,w3],[[531],[538,6,0],[538,0,8],[724,2,538,0,7],[674,1,538,8,10],[510,4,21],[504,3,16],[724,2,502,15,7],[674,1,502,17,10],[504,3,16],[724,2,510,4],[674,1,510,23],[724,14,504,3],[674,13,504,22],[674,1,523,9]]),
([w16,w0,w1,w2,w3,w12,w5],[[4,5,21,11],[3,18,16,5],[567,12,961],[558,9,819],[502,11,819,596],[710,0,523,15],[3,4,16,21],[12,23,516,4],[558,9,516,23],[516,24,4],[0,4,6,33],[567,12,514,3],[9,3,514,22],[514,27,3],[8,3,0,37],[558,567],[558],[6,792,0,12],[558,567],[0,792,8,9],[6,531,0,538]]),
([w0,w1,w104,w2,w3,w4,w5],[[516,514,30],[566,24,516,21],[12,23,516,21],[671,9,516,23],[5,21,11,24],[0,21,6,34],[857,27,514,16],[689,12,514,16],[9,16,514,22],[18,16,5,27],[8,16,0,37],[671,12,689],[671,9,689],[11,507,5,502],[6,533,0,537],[671,9,689],[11,12,5,825,689],[6,791,0,12],[5,9,26,712,671],[0,791,8,9],[0,5,526,31]]),
([w0,w1,w107,w2,w3,w4],[[504,510,30],[563,510],[722,2,510,21],[672,1,510,23],[700,15,17],[563,504],[722,14,504,16],[672,13,504,22],[700,17,15],[722,7,556,2],[672,10,526,1],[700,15,837],[672,1,526,9],[722,7,700,15,2],[672,10,700,17,1]]),
([w0,w1,w105,w2,w3,w4],[[515,25,16],[546,542],[726,2,542,21],[676,1,542,23],[701,11,5],[546,515],[726,14,515,16],[676,13,515,22],[701,5,18],[726,12,815,2],[676,9,753,1],[701,5,920],[676,1,753,9],[726,7,701,5,2],[676,10,701,26,1]]),
([w0,w101,w1,w2,w3,w4,w5],[[566,24,500,4,802],[814,4,24],[2,20,814,4],[1,4,9,20],[5,28,11,4],[0,4,6,28],[27,539,16,787],[2,801,808],[1,801,9],[5,507,18,502],[0,533,8,537],[808,2,826],[9,16,1,22],[18,16,5,27],[8,16,0,37],[1,2,9,12],[11,12,5,2],[6,2,0,12],[5,9,26,1],[0,1,8,9],[0,5,556,31]]),
([w8,w0,w53,w2,w3,w4,w5],[[514,856],[514,712],[12,27,14,807],[769,13,514],[5,37,18,27],[0,27,8,37],[3,24,501,21],[12,23,14,21],[769,13,572],[5,21,11,24],[0,21,6,34],[14,19,12,3],[13,3,807,769],[11,25,5,3],[6,3,0,25],[13,14,9,12],[11,12,5,14],[6,14,0,12],[5,9,26,13],[0,13,8,9],[0,5,526,31]]),
([w27,w0,w1,w2,w3,w4,w60,w5],[[20],[3,22],[2,7],[1,10],[582,502],[582],[0,6],[3,22],[2,4,7],[4,10,1],[582,4],[582,4],[4,6,0],[14,3,2],[3,1,22],[22,3],[25,3],[3,0,8],[2,12],[7,2],[12,2],[2,0,6],[10,1],[518,1,505],[1,8,0],[5],[11,0],[0,6]]),
([w27,w0,w1,w2,w3,w4,w7],[[504],[3,519,22,557,768],[2,806,7,559],[1,789,10,557],[15,582,502],[0,623,6],[3,4,22,504],[2,806,7,4],[1,4,10,557],[17,582,15],[0,623,6],[14,22,2,3],[557,1,504,22],[15,22,17,3],[8,22,0,3],[1,2,532,557],[17,7,15,2],[6,7,0,2],[15,10,17,1],[0,10,8,1],[611]]),
([w0,w1,w2,w113,w3,w4,w5],[[3,4,27,21],[576,7,550,4],[576,513,4],[1,4,10,35],[5,21,11,4],[0,4,6,28],[14,19,7,3],[506,19,507,3,904],[13,3,1,19],[777,5,594,3],[8,3,0,44],[576,7,757],[1,7,9,757,576],[11,7,5,14],[6,7,0,38],[1,520,10,505],[29,590,5,777],[8,533,0,537],[5,10,29,1],[0,1,8,9],[0,5,777,17]]),
([w0,w1,w2,w42,w3,w4],[[510,4,21],[619,7,510,4],[619,577],[646,1,510,23],[702,15,29],[619,7,14],[5000,8,16,0,3],[646,13,564,1],[702,29,15],[619,14,7],[646,1,619,559],[619,14,7],[646,1,564,13],[702,15,29],[646,10,702,29,1]]),
([w0,w1,w2,w3,w59,w7],[[828,3,22],[738,2,564,7],[643,13,1],[502,17,15],[584,5,11],[738,14,943,3,564,2],[643,1,13],[643,536],[584,8,5],[643,9,1],[738,12,502,15],[738,7,584,5],[643,1,9],[643,1,584,8],[584,8,5]]),
([w33,w0,w1,w2,w3,w4,w127,w5],[[4],[3,16],[2,7],[1,10],[654,502],[654],[0,6],[3,16],[2,7],[1,10],[28,11,20],[28,20],[0,6],[19,3],[3,1,13],[16,3],[25,3],[3,0,8],[2,9,1],[7,2],[12,2],[2,0,6],[10,1],[56,1],[1,8,0],[5],[11,15,0],[0,6]]),
([w33,w0,w1,w2,w3,w4,w7],[[504],[3,519,16,561,768],[2,763,7,561],[1,799,10,532],[17,654,15],[0,622,6],[3,20,16,504],[2,20,7,561],[1,799,10,20],[17,28,15,20],[0,622,6],[561,2,504,3],[13,3,1,19],[15,16,17,3],[8,16,0,3],[1,2,9,12],[17,7,15,2],[6,7,0,2],[15,10,17,1],[0,10,8,1],[609]]),
([w0,w1,w2,w115,w3,w4,w5],[[3,4,16,24],[2,20,7,4],[506,20,507,4,548],[1,4,10,20],[778,11,571,4],[0,4,6,28],[774,2,555,3],[774,780,3],[13,3,1,32],[18,16,11,3],[8,3,0,25],[774,2,12],[1,2,9,12],[11,7,18,2],[6,2,0,12],[13,520,1,505],[26,891,11,778],[0,533,6,537],[11,10,26,1],[0,1,8,9],[0,11,778,31]]),
([w44,w0,w1,w2,w3,w7],[[502,15,17],[652,535],[652,7,2],[670,1,502,17,10],[610,592,0],[504,3,16],[652,7,2],[670,1,564,10],[592,0,6],[652,2,14],[670,13,504,19],[592,8,0],[670,1,652,12,2],[652,2,7],[670,10,592,8]]),
([w32,w0,w1,w2,w3,w4,w7],[[559],[3,742,16,546],[2,763,14,742],[1,873,13,532],[17,745,15],[0,625,8],[3,962,16],[2,23,14,742],[1,24,10,23],[17,23,15,24],[0,23,6,24],[14,19,2,3],[13,3,1,19],[15,16,17,3],[8,16,0,3],[1,2,9,12],[17,12,15,2],[6,742,2,625,0],[15,10,17,1],[0,10,8,1],[614]]),
([w34,w0,w1,w2,w114,w3,w4,w5],[[4],[3,27],[576,512],[576],[1,10],[5,11],[0,6],[3,30,27],[28,7,39],[28,39],[1,10],[5,11],[0,6],[14,3,7],[19,3],[3,1,13],[25,3],[3,0,8],[2],[7,9,1],[7,5,11],[7,0,6],[1,10],[29,5],[8,0],[10,1],[1,8,0],[5,17]]),
([w34,w0,w1,w2,w3,w121,w4,w5],[[23],[3,27],[2,7],[580,505],[580],[5,11],[0,6],[3,30,27],[2,7],[580,10,28],[580,28],[5,11],[0,6],[14,3,2],[3,10,13],[3,19],[25,3],[3,0,8],[2,12],[2,7],[7,2],[2,0,6],[1],[10,13],[10,8,0],[5,11],[0,6],[5,17]]),
([w34,w0,w1,w2,w3,w12,w4,w5],[[4],[3,27],[12,512,517],[9,505,520],[509,505,5000],[5,11],[0,6],[3,30,27],[12,39,28],[580,9,28],[509,28,550],[5,11],[0,6],[19,3],[3,19],[27,3],[25,3],[3,0,8],[46,12,9],[2],[11,5],[6,0],[1],[5,29],[0,8],[11,5],[6,0],[5,17]]),
([w0,w1,w2,w3,w123,w4,w5],[[3,4,16,24],[12,20,516,4],[678,9,516,20],[566,24,507,4,802],[704,11,516,4],[0,4,6,33],[727,12,758],[9,3,713,678],[525,27,500,3],[18,16,11,3],[8,3,0,25],[678,9,727],[678,727],[11,12,18,704],[6,793,0,12],[678,9,727],[11,9,26,704],[0,793,8,9],[11,867,18,704],[0,533,8,537],[0,11,704,31]]),
([w10,w0,w53,w1,w2,w3,w4,w5],[[21],[502,565],[27,37],[14,512,899],[13,9],[11],[0,6],[4,501,509],[4,24],[12,4,14],[4,13,20],[5,4,49],[4,6,0],[3],[14,12],[13,524,1],[507,5,502],[6,0],[14,12],[13,545,27],[37,5,27],[8,0],[14,9,13],[12,5,14],[6,0],[5,13,9],[0,8],[5,17]]),
([w48,w0,w1,w2,w3,w4,w5],[[525],[3,822,27,546],[2,890,14],[1,858,13],[5,507,11,502],[0,533,6,537],[3,525,27,21],[2,23,14,21],[1,21,13,23],[5,21,11,830,509],[0,21,6,43],[14,19,2,3],[13,3,1,19],[18,25,5,3],[8,3,0,25],[1,2,9,12],[11,12,5,2],[6,2,0,12],[5,9,26,1],[0,1,8,9],[0,5,31,952]]),
([w21,w0,w1,w2,w3,w4,w128,w5],[[4],[3,16],[2,866,14],[1,9],[655,502],[655],[0,8],[3,16],[2,758,24],[1,9],[34,18,24],[34,24],[0,6],[22,3],[3,1,22],[16,3],[25,3],[3,0,8],[2,9,1],[12,2],[12,2],[2,0,6],[18,1,9],[566,1,907],[1,8,0],[5],[0,15,18],[0,8]]),
([w21,w0,w1,w2,w3,w4,w7],[[532],[3,16,504,5000],[2,763,717,721],[1,789,9,717],[17,655,15],[0,603,8],[3,16,24,556],[2,24,945,721,559],[1,24,9,717],[17,34,15,24],[0,603,6],[721,2,559],[9,3,1,22],[15,16,17,3],[8,16,0,3],[1,2,9,12],[17,12,15,2],[6,721,2,603,0],[15,9,17,1],[0,717,1,603,8],[612]]),
([w29,w0,w1,w2,w3,w7],[[502,15,17],[502,17,15],[648,741],[648,9,1],[613,593,0],[3,4,526,16,556],[741,14,2],[648,13,1],[593,0,11],[741,2,14],[648,1,13],[593,8,11],[648,9,1],[741,2,593,0],[648,1,593,8]]),
([w78,w0,w1,w2,w3,w4,w5],[[714],[3,822,16,546],[2,517,7,512],[1,859,13],[5,809,18],[0,533,6,537],[3,525,16,23],[2,23,7,35],[1,24,13,23],[5,23,18,24],[0,23,6,43],[14,19,2,3],[13,3,1,19],[18,16,5,3],[8,3,0,25],[1,2,9,12],[26,7,5,2],[6,2,0,12],[5,9,26,1],[0,1,8,9],[0,5,809,31]])]
noncomputable def stopD6 : List StD := [
([w0,w1,w2,w17,w3,w15,w7],[[3,30,4],[20,4],[20,4],[4,10,1],[17,4,21],[0,4,11],[19,3],[19,3],[3,1,13],[15,3,16],[8,3,11],[2],[7,9,1],[17,7,15],[7,0,11],[1,10],[17,15],[8,11],[9,1],[10,1],[0,11]]),
([w6,w0,w1,w2,w3,w58,w7],[[23],[22],[2,7],[1,818,796],[15,796,699],[0,11],[30,3,4],[2,4,7],[4,13,1],[17,4,15],[0,4,11],[14,3,2],[3,1,13],[15,3,25],[8,3,11],[2,9,1],[12,2],[7,2],[10,1,9],[11,1,8],[0,11]]),
([w25,w0,w1,w2,w3,w15,w7],[[24],[27],[2,7],[10],[714],[0,11],[3,30,4],[2,4,7],[4,13,1],[17,4,23],[0,4,11],[14,3,2],[3,1,13],[15,3,22],[8,3,11],[2,9,1],[12,2],[7,2],[9,1],[11,1,8],[0,11]]),
([w50,w0,w1,w2,w3,w4,w7],[[21],[16],[2,860,7],[1,883,10],[15,502,507],[0,537],[3,30,4],[2,4,14],[4,13,1],[17,4,15],[0,4,6],[14,3,2],[3,1,13],[15,3,25],[8,3,0],[2,9,1],[12,2],[6,2,0],[9,1],[0,1,8],[5]]),
([w41,w0,w1,w2,w3,w4,w7],[[21,24,4],[16,27,3],[7,12],[10,9],[507,15,502],[6,0],[3,30,4],[12,4,7],[4,10,20],[17,4,15],[0,4,6],[19,3],[3,10,9],[15,3,25],[8,3,0],[7,9,10],[7,15,17],[7,0,6],[10,17,15],[10,8,0],[5]]),
([w6,w21,w1,w2,w3,w4,w7],[[4,504],[16],[2,756,24],[1,55,24],[15,24,34],[0,6],[3,30,4],[2,4,7],[4,9,1],[17,4,15],[0,4,8],[19,3],[3,1,9],[15,3,25],[8,3,0],[2,9,1],[12,2],[6,2,0],[9,1],[0,1,8],[5]]),
([w29,w6,w0,w1,w2,w3,w7],[[15,665,502],[4,15,17],[3,25],[2,12],[1,9],[5,11,0],[21],[16],[2,756,887],[1,755,865],[0,11],[30,3,4],[2,4,14],[4,13,1],[0,4,11],[14,3,2],[3,1,13],[8,3,11],[2,9,1],[11,2,0],[11,1,8]]),
([w27,w0,w1,w2,w3,w60,w7],[[20],[3,22],[2,7],[1,10],[582],[0,11],[3,22],[2,4,7],[4,10,1],[17,4,15],[0,4,11],[14,3,2],[3,1,22],[15,3,25],[22,3],[2,12],[12,2],[7,2],[15,1,17],[10,1],[0,11]]),
([w94,w0,w1,w2,w3,w57,w4],[[20],[16,800,941],[2,564,893],[1,532,800],[6],[18,843,910],[4,16,21],[2,4,7],[4,10,1],[48,0,4],[21,4],[14,16,2],[16,1,22],[16,0,3],[16,19],[2,12],[7,2],[7,2],[10,1],[10,1],[0,17,5]]),
([w0,w1,w2,w42,w116,w3,w4],[[3,21,4],[23,4],[21,4],[577,4,510],[4,10,1],[21,4],[14,3,7],[47,3,0],[16],[3,1,13],[15,3,29],[7,0,2],[619,7,559],[7,9,1],[7,14],[8],[1,13],[0,15,5],[646,1,564],[702,15,955],[10,1]]),
([w69,w0,w1,w2,w3,w57,w4],[[4],[19,16],[2,7],[1,10],[6],[17,18],[20,16,19],[2,7],[1,10],[0,20,54],[17,18],[14,16,2],[16,1,22],[16,0,3],[16,19],[2,12],[7,2],[7,2],[10,1],[10,1],[0,17,5]]),
([w82,w0,w1,w2,w42,w3,w4],[[21,4],[3],[7,14],[8],[1,13],[29,15],[4,16,21],[23,4],[21,4],[4,10,1],[21,4],[14,16,7],[16,0,53],[16,1,13],[16,19],[7,0,2],[7,9,1],[7,14],[1,13],[0,15,5],[10,1]]),
([w86,w0,w1,w2,w3,w4,w5],[[21,24,4],[3,27,25],[2,12],[1,9],[5,11,18],[6,0],[4,30,24],[2,4,7],[4,10,1],[28,4],[4,6,0],[27,2,25],[9,1],[18,11],[8,0],[2,9,1],[7,2],[2,0,6],[10,1],[1,8,0],[11,15,0]]),
([w48,w0,w1,w2,w3,w4,w7],[[4],[3,16,27],[2,7,14],[1,10,13],[17,15],[0,6],[3,21,27],[2,21,23],[21,23],[21,15,17],[21,6,0],[14,3,2],[3,1,13],[15,3,25],[8,3,0],[2,9,1],[12,2],[6,2,0],[9,1],[0,1,8],[5]])]
noncomputable def stopD5 : List StD := [
([w91,w0,w1,w2,w3,w4],[[21,4],[16,3],[7,2],[10,1],[0,15,5],[3,16],[2,4,7],[4,10,1],[21,4],[14,3,2],[3,1,13],[16,3],[2,9,1],[7,2],[10,1]])]
def stopD4 : List StD := []
theorem stopI4 : LevelN true stopT 4 stopD4 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC5x0 : levelOK true stopT stopt 4 (stopD4.map Prod.fst) ((stopD5.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI5 : LevelN true stopT 5 stopD5 := levelStep stopB stopW stopI4 (chunks 32 stopD5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC6x0 : levelOK true stopT stopt 5 (stopD5.map Prod.fst) ((stopD6.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI6 : LevelN true stopT 6 stopD6 := levelStep stopB stopW stopI5 (chunks 32 stopD6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC6x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC7x0 : levelOK true stopT stopt 6 (stopD6.map Prod.fst) ((stopD7.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC7x1 : levelOK true stopT stopt 6 (stopD6.map Prod.fst) ((stopD7.drop (1*32)).take 32) = true := by decide +kernel
theorem stopI7 : LevelN true stopT 7 stopD7 := levelStep stopB stopW stopI6 (chunks 32 stopD7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC7x0
  · exact stopC7x1
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC8x0 : levelOK true stopT stopt 7 (stopD7.map Prod.fst) ((stopD8.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC8x1 : levelOK true stopT stopt 7 (stopD7.map Prod.fst) ((stopD8.drop (1*32)).take 32) = true := by decide +kernel
theorem stopI8 : LevelN true stopT 8 stopD8 := levelStep stopB stopW stopI7 (chunks 32 stopD8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC8x0
  · exact stopC8x1
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC9x0 : levelOK true stopT stopt 8 (stopD8.map Prod.fst) ((stopD9.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI9 : LevelN true stopT 9 stopD9 := levelStep stopB stopW stopI8 (chunks 32 stopD9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC9x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC10x0 : levelOK true stopT stopt 9 (stopD9.map Prod.fst) ((stopD10.drop (0*32)).take 32) = true := by decide +kernel
theorem stopI10 : LevelN true stopT 10 stopD10 := levelStep stopB stopW stopI9 (chunks 32 stopD10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC10x0
  ))
theorem stopL : LowN true stopR stopT 11 := lowSearch stopB stopI10 (by decide +kernel)
def target (x : Fin 6 → Bool) : Bool := (17215267724346296448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W stopT) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

open PEqualNP.MetaComplexity

def tableFunction (x : Fin 6 → Bool) : Bool := Nat.testBit (4008241864 * 2 ^ 32 + 4008216704) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def tableWitness : Circuit :=
  ⟨[⟨.or, [3, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem tableAgreement : ∀ x : Fin 6 → Bool, tableFunction x = target x := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 6 → Bool, tableWitness.eval (List.ofFn x) = tableFunction x := by
  decide +kernel

theorem table2 (s : ℕ) (h : HasCircuitSize 6 tableFunction s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = tableFunction x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := legal g hg
    refine ⟨?_, hlen⟩
    have hn := mono g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      simp [isNot, h3] at hn
  · by_cases hle : 12 ≤ s
    · exact ⟨tableWitness, by simp [Monotone2, tableWitness], by simp [Circuit.size, tableWitness]; omega, witnessEval⟩
    · exfalso
      push Not at mono
      obtain ⟨g, hg, hop⟩ := mono
      have hs' : C.gates.length ≤ s := hs
      have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
        rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
        · exact h
        · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
          simp [hop] at eq
      have correct' : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := fun x => (correct x).trans (tableAgreement x)
      obtain ⟨k', hk, run⟩ := physical true C legal (by simp) correct'
      exact excludes (u:=true) (L:=11) stopL k' (by omega) run

end PEqualNP.Outside.L_meta_86135

theorem PEqualNP.Outside.L_meta_86135 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241864 * 2 ^ 32 + 4008216704) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241864 * 2 ^ 32 + 4008216704) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_86135.table2
