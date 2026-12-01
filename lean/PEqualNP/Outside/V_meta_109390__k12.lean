import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109390__k12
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
  bif Nat.blt i 524 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 525 then (match t.seps[i-524]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 558 then (match t.kws[i-525]? with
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
  | i::l,c => bif Nat.blt i 524 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 525 then (match t.seps[i-524]? with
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
    cases h1 : Nat.blt i 524
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 525
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-524]? with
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
      cases h1 : Nat.blt i 524
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 525
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 558
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-525]? with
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
          cases hg : t.seps[i-524]? with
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
    (fun i _ ih c => bi (Nat.blt i 524)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 525)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 524))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 524)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 525)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 524))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 524 = i - 524 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-524]? <;> rfl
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
  bi (Nat.blt i 558) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 558
  · have g : ¬ i < 558 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 524 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 525 = false := by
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
def c6:=0xcccccccccccccccccccccccccccccccc
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def a0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def b0:=0xffff0000ffff0000ffff0000ffff0000
def c0:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def e7:=oA c6 c7
def q9:=oO c6 c7
def o9:=oD c6 c7
def o8:=oD c7 c6
def d2:=oA c5 c7
def v1:=oO c5 c7
def v3:=oD c5 c7
def v2:=oD c7 c5
def j1:=oA c5 c6
def C4:=oO c5 c6
def v4:=oD c5 c6
def j6:=oD c6 c5
def E7:=oA a0 c7
def e3:=oA a0 c6
def q7:=oD a0 c6
def e4:=oA a0 c5
def i3:=oO a0 c5
def n0:=oD a0 c5
def e8:=oA b0 c7
def r0:=oO b0 c7
def m0:=oD b0 c7
def u4:=oD c7 b0
def h8:=oA b0 c6
def u5:=oO b0 c6
def p7:=oD b0 c6
def u6:=oD c6 b0
def d7:=oA b0 c5
def E8:=oO b0 c5
def f7:=oD b0 c5
def e5:=oA b0 a0
def p0:=oO b0 a0
def p4:=oD b0 a0
def p3:=oD a0 b0
def e0:=oA c0 c7
def m5:=oD c0 c7
def d6:=oA c0 c6
def C5:=oD c0 c6
def d0:=oA c0 c5
def w5:=oO c0 c5
def C6:=oD c0 c5
def d3:=oA c0 a0
def h9:=oO c0 a0
def d8:=oA c0 b0
def E9:=oO c0 b0
def d4:=oA c8 c7
def d1:=oA c8 c6
def g5:=oA c8 c5
def l4:=oO c8 c5
def d5:=oA c8 a0
def s4:=oO c8 a0
def c9:=oA c8 c0
def I3:=oO c8 c0
def j7:=oO e7 c5
def w4:=oA e7 a0
def m6:=oO e7 a0
def F0:=oA e7 b0
def p8:=oA e7 c0
def r5:=oA q9 a0
def C7:=oA q9 c0
def C0:=oD q9 e7
def C8:=oD c0 o8
def q2:=oO d2 a0
def d9:=oA d2 c0
def s5:=oO d2 c0
def i0:=oA d2 c8
def C9:=oA v1 c0
def D3:=oD v1 o9
def D0:=oD c0 v2
def D4:=oO v2 e7
def I4:=oA j1 a0
def x8:=oA j1 c0
def x9:=oA j1 c8
def D1:=oA C4 c0
def D5:=oD a0 v4
def n4:=oD b0 j6
def D2:=oD c0 j6
def y1:=oO E7 d2
def s6:=oA e3 c0
def f8:=oA e3 c8
def A0:=oO e4 c7
def A1:=oA e4 b0
def A2:=oD b0 e4
def g8:=oA e4 c0
def y0:=oA e4 c8
def p9:=oA i3 b0
def q0:=oA i3 c0
def A3:=oA n0 b0
def A4:=oD b0 n0
def B0:=oO e8 c6
def B1:=oD c6 e8
def r9:=oO e8 c5
def k9:=oO e8 a0
def l0:=oA e8 c0
def F1:=oO e8 c0
def B5:=oO e8 e7
def F4:=oO e8 d2
def G0:=oO e8 E7
def H0:=oO e8 e4
def u7:=oA r0 c6
def B2:=oD r0 c6
def B3:=oD r0 c5
def u8:=oA r0 a0
def w3:=oA r0 c0
def u9:=oA r0 q9
def v6:=oA r0 v1
def C2:=oD r0 e8
def B6:=oO m0 o9
def A8:=oO m0 e4
def B4:=oO u4 c5
def r6:=oO u4 o8
def v7:=oO u4 v2
def F2:=oO h8 a0
def k7:=oA h8 c0
def p5:=oO h8 e3
def B7:=oD u5 c5
def B8:=oA u5 a0
def q8:=oA u5 C4
def C3:=oD u5 h8
def D6:=oD c0 p7
def B9:=oO u6 c5
def v8:=oO u6 j6
def n5:=oO d7 a0
def A5:=oD a0 d7
def G7:=oO d7 e7
def A9:=oO d7 q7
def p6:=oO d7 e4
def F5:=oA E8 a0
def F6:=oA E8 c0
def A7:=oA E8 i3
def A6:=oD a0 f7
def w1:=oA f7 c0
def r7:=oD c0 f7
def F8:=oO e5 c6
def u3:=oD c6 e5
def u2:=oD c5 e5
def F9:=oA e5 c0
def w9:=oA p0 c0
def I2:=oD p0 e5
def v5:=oO e0 c5
def m7:=oO e0 a0
def e6:=oA e0 c8
def w7:=oO e0 d2
def s1:=oO e0 E7
def G2:=oO e0 e8
def H4:=oO e0 e5
def F3:=oO d6 c5
def w6:=oO d6 a0
def k8:=oD b0 d6
def g6:=oA d6 c8
def F7:=oO d6 j1
def j2:=oO d6 e3
def G3:=oO d6 h8
def E4:=oO d6 p7
def H5:=oO d6 e5
def v9:=oD c6 d0
def j8:=oO d0 a0
def r8:=oD b0 d0
def i4:=oA d0 c8
def n8:=oO d0 c8
def J2:=oO d0 e3
def j3:=oO d0 e4
def H1:=oO d0 e8
def E3:=oD h8 d0
def G4:=oO d0 d7
def s0:=oA w5 a0
def w8:=oA w5 b0
def n6:=oA w5 i3
def w0:=oA w5 E8
def j4:=oO d3 c6
def f4:=oA d3 c8
def H2:=oO d3 e8
def H6:=oO d3 d7
def x2:=oO d3 e5
def e9:=oA h9 b0
def f3:=oA h9 c8
def J9:=oA h9 d2
def H9:=oA h9 e8
def t0:=oA h9 h8
def z5:=oA h9 d7
def G1:=oA h9 p0
def g7:=oD c6 d8
def E0:=oO d8 j6
def D7:=oD d8 j6
def s7:=oO d4 d2
def y2:=oO d4 E7
def I6:=oO d4 e0
def k1:=oA d4 d0
def o6:=oA d4 h9
def j9:=oO d1 a0
def k0:=oO d1 c0
def J1:=oO d1 d2
def s8:=oO d1 j1
def q3:=oO d1 e3
def z0:=oO d1 e4
def y4:=oO d1 d6
def f6:=oO d1 d0
def o0:=oO d1 d3
def j5:=oA d1 h9
def y3:=oO g5 e4
def I7:=oO g5 d0
def K1:=oA g5 h9
def g0:=oA l4 a0
def l5:=oA l4 b0
def f2:=oA l4 c0
def z4:=oA l4 e0
def k4:=oA l4 d3
def m9:=oA l4 d8
def I5:=oO d5 c0
def o5:=oO d5 d0
def y5:=oO d5 d3
def l6:=oA s4 b0
def m8:=oA s4 c0
def K6:=oA s4 h8
def K7:=oA s4 e0
def z3:=oA s4 d0
def i5:=oA s4 h9
def t8:=oA s4 d8
def l7:=oO c9 d1
def n9:=oA I3 b0
def t9:=oA I3 h8
def q4:=oA I3 e5
def s2:=oA j7 b0
def G5:=oA j7 c0
def n7:=oA j7 w5
def x3:=oA m6 b0
def q1:=oA m6 c0
def G6:=oA m6 p0
def x4:=oA m6 h9
def x5:=oO F0 e3
def x6:=oO p8 e3
def v0:=oA r5 r0
def C1:=oA r5 u5
def E1:=oA C7 r0
def E2:=oD C8 u4
def I8:=oA q2 c6
def y6:=oA q2 c0
def y7:=oA q2 c8
def J5:=oA q2 h9
def J4:=oO d9 c6
def J6:=oO d9 E7
def J7:=oO d9 d4
def I9:=oA s5 c6
def J0:=oA s5 a0
def y8:=oA s5 c8
def L0:=oA i0 h9
def G8:=oA C9 E8
def E6:=oO x8 u6
def z2:=oO x8 d1
def y9:=oO x9 d0
def D8:=oD c0 n4
def D9:=oD b0 D2
def K3:=oO f8 d6
def k2:=oO f8 d3
def k3:=oO g8 d5
def K4:=oO y0 d0
def H8:=oA p9 w5
def H7:=oA p9 h9
def G9:=oA k9 c0
def I0:=oO k9 e0
def s3:=oA k9 h9
def H3:=oO l0 d7
def x7:=oO l0 e5
def w2:=oO k7 c7
def f5:=oO F9 h8
def I1:=oA w9 m6
def K8:=oO e6 E7
def K2:=oA s1 I3
def i6:=oA w6 s4
def i8:=oO g6 e3
def E5:=oA E4 n4
def z1:=oA j8 c8
def K9:=oO i4 e4
def f9:=oA n8 b0
def k5:=oA n8 h8
def j0:=oA n8 e5
def s9:=oA j4 c8
def l9:=oA j4 e5
def J8:=oO f4 c6
def t7:=oA e9 c8
def K0:=oO e9 c8
def i9:=oA e9 s4
def K5:=oA e9 I3
def L2:=oO H9 d4
def L3:=oO z5 g5
def g9:=oA j9 b0
def z6:=oA j9 d8
def g4:=oA j9 e9
def J3:=oA k0 c7
def i7:=oA k0 b0
def l8:=oA k0 e5
def L1:=oA k0 d4
def h7:=oA o0 b0
def k6:=oA f5 c8
def z8:=oO k5 d9
def q6:=oA t7 F2
def q5:=oA g9 c8
def z9:=oA z8 c8
def b0_T : Nat := 0xf880f880f880f880f880f880f880f880
def b0_R : List Nat := [0, 1, 2, 3]
def b0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x78007800780078007800780078007800000000000000000000000000000000007080708070807080708070807080708000000000000000000000000000000000188018801880188018801880188018800000000000000000000000000000000008800880088008800880088008800880))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := [558]
def b0_P : List Nat := []
noncomputable def b0_D4 : List StD := ([
([c7,c6,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([e7,c5,a0],0x1000),
([o8,c7,c5,a0],0x1000000),
([e7,c7,c5,a0],0x1000000),
([o9,c6,c5,a0],0x1000000),
([e7,c6,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([e7,c5,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_C4x0:lv true b0_T b0_t 3 b0_D3 b0_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := levelStep b0_B b0_W b0_I3 (chunks 24 b0_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C4x0
  ))
theorem b0_L : LowN true b0_R b0_T 5 := lowSearch b0_B b0_I4 (by decide +kernel)
def b1_T : Nat := 0xfac0c000fac0c000fac0c000fac0c000
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,6,22)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ac000003ac000003ac000003ac00000000000000000000000000000000000003a00c0003a00c0003a00c0003a00c0000000000000000000000000000000000052c0c00052c0c00052c0c00052c0c0000000000000000000000000000000000010c0c00010c0c00010c0c00010c0c000000000000000000000000000000000000a4040000a4040000a4040000a404000))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := [0]
noncomputable def b1_D5 : List StD := ([
([c7,c6,c5,a0,b0],0x100000010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D4 : List StD := []
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := by intro s h; cases h
theorem b1_C5x0:lv true b1_T b1_t 4 b1_D4 b1_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := levelStep b1_B b1_W b1_I4 (chunks 24 b1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C5x0
  ))
theorem b1_L : LowN true b1_R b1_T 6 := lowSearch b1_B b1_I5 (by decide +kernel)
def b2_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b2_R : List Nat := [0, 1, 2]
def b2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := []
noncomputable def b2_D3 : List StD := ([
([c7,c6,c5],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D2 : List StD := []
theorem b2_I2 : LevelN true b2_T 2 b2_D2 := by intro s h; cases h
theorem b2_C3x0:lv true b2_T b2_t 2 b2_D2 b2_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := levelStep b2_B b2_W b2_I2 (chunks 24 b2_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C3x0
  ))
theorem b2_L : LowN true b2_R b2_T 4 := lowSearch b2_B b2_I3 (by decide +kernel)
def b3_T : Nat := 0xfea0c000fea0c000fea0c000fea0c000
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b3_B b2_B b2_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x55005500,4,[1, 2, 4]) := mkSlice (w:=8) b3_B b2_B b2_L (by decide +kernel)
theorem b3_S2 : SliceN true b3_R b3_T (0x33330000,4,[0, 2, 3]) := mkSlice (w:=16) b3_B b2_B b2_L (by decide +kernel)
def b3_Z : List SliceD := [(0x88888888,4,[2, 3, 4]),(0x55005500,4,[1, 2, 4]),(0x33330000,4,[0, 2, 3])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,b3_S2,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,12)],0xf2a0c000f2a0c000f2a0c000f2a0c000000000000000000000000000000000003ea000003ea000003ea000003ea00000000000000000000000000000000000005e20c0005e20c0005e20c0005e20c0000000000000000000000000000000000014a0c00014a0c00014a0c00014a0c000000000000000000000000000000000000420c0000420c0000420c0000420c0000000000000000000000000000000000002a0400002a0400002a0400002a04000))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,2,558]
def b3_P : List Nat := []
noncomputable def b3_D7 : List StD := ([
([c7,c6,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D6 : List StD := ([
([q7,c7,c5,a0,b0],0x10000000000),
([c7,e3,c5,a0,b0],0x10000000000),
([m0,c6,c5,a0,b0],0x10000000000),
([e8,c6,c5,a0,b0],0x10000000000),
([n0,c7,c6,c5,a0,b0],0x1000000000000000),
([f7,c7,c6,c5,a0,b0],0x1000000000000000),
([c7,c6,e4,c5,a0,b0],0x1000000000000000),
([c7,c6,d7,c5,a0,b0],0x1000000000000000),
([c7,c6,c5,e5,a0,b0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([f7,c7,c6,d7,c5,a0],0x1000000000000000),
([c7,c6,d7,c5,e5,a0],0x1000000000000000),
([n0,c7,c6,e4,c5,b0],0x1000000000000000),
([c7,c6,e4,c5,e5,b0],0x1000000000000000),
([n0,f7,c7,c6,a0,b0],0x1000000000000000),
([f7,c7,c6,e4,a0,b0],0x1000000000000000),
([n0,c7,c6,d7,a0,b0],0x1000000000000000),
([c7,c6,e4,d7,a0,b0],0x1000000000000000),
([f7,q7,c7,c5,a0,b0],0x1000000000000000),
([n0,m0,c6,c5,a0,b0],0x1000000000000000),
([u2,c7,c6,c5,a0,b0],0x1000000000000000),
([A3,c7,c6,c5,a0,b0],0x1000000000000000),
([A5,c7,c6,c5,a0,b0],0x1000000000000000),
([A2,c7,c6,c5,a0,b0],0x1000000000000000),
([c7,c6,A1,c5,a0,b0],0x1000000000000000),
([m0,c6,e4,c5,a0,b0],0x1000000000000000),
([c7,c6,A6,c5,a0,b0],0x1000000000000000),
([q7,c7,d7,c5,a0,b0],0x1000000000000000),
([c7,c6,c5,A4,a0,b0],0x1000000000000000),
([c6,e4,c5,A0,a0,b0],0x1000000000000000),
([c7,d7,c5,q8,a0,b0],0x1000000000000000),
([c7,c6,c5,a0,A7,b0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D4 : List StD := ([
([c7,c6,e4,d7,e5],0x10000000000),
([c7,c5,A9,a0,b0],0x10000000000),
([c6,c5,A8,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D3 : List StD := []
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := by intro s h; cases h
theorem b3_C4x0:lv true b3_T b3_t 3 b3_D3 b3_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_C5x0:lv true b3_T b3_t 4 b3_D4 b3_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 24 b3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  ))
theorem b3_C6x0:lv true b3_T b3_t 5 b3_D5 b3_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 24 b3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  ))
theorem b3_C7x0:lv true b3_T b3_t 6 b3_D6 b3_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I7 : LevelN true b3_T 7 b3_D7 := levelStep b3_B b3_W b3_I6 (chunks 24 b3_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C7x0
  ))
theorem b3_L : LowN true b3_R b3_T 8 := lowSearch b3_B b3_I7 (by decide +kernel)
def b4_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b4_B b2_B b2_L (by decide +kernel)
theorem b4_S1 : SliceN true b4_R b4_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b4_B b2_B b2_L (by decide +kernel)
theorem b4_S2 : SliceN true b4_R b4_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b4_B b2_B b2_L (by decide +kernel)
def b4_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x88888888,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,b4_S1,b4_S2,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fe000003fe000003fe000003fe00000000000000000000000000000000000001f20c0001f20c0001f20c0001f20c0000000000000000000000000000000000001e0c00001e0c00001e0c00001e0c000000000000000000000000000000000000060c0000060c0000060c0000060c0000000000000000000000000000000000000204000002040000020400000204000))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := [0,1,2,558]
def b4_P : List Nat := []
noncomputable def b4_D6 : List StD := ([
([c7,c6,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D5 : List StD := ([
([p3,c7,c6,c5,a0,b0],0x1000000000000000),
([p4,c7,c6,c5,a0,b0],0x1000000000000000),
([c7,c6,c5,e5,a0,b0],0x1000000000000000),
([c7,c6,c5,a0,b0,p0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D4 : List StD := ([
([p3,p4,c7,c6,c5],0x10000000000),
([u2,c7,c6,a0,b0],0x10000000000),
([u3,c7,c5,a0,b0],0x10000000000),
([c7,c6,p6,a0,b0],0x10000000000),
([c7,p5,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D3 : List StD := []
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := by intro s h; cases h
theorem b4_C4x0:lv true b4_T b4_t 3 b4_D3 b4_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := levelStep b4_B b4_W b4_I3 (chunks 24 b4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C4x0
  ))
theorem b4_C5x0:lv true b4_T b4_t 4 b4_D4 b4_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I5 : LevelN true b4_T 5 b4_D5 := levelStep b4_B b4_W b4_I4 (chunks 24 b4_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C5x0
  ))
theorem b4_C6x0:lv true b4_T b4_t 5 b4_D5 b4_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 24 b4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  ))
theorem b4_L : LowN true b4_R b4_T 7 := lowSearch b4_B b4_I6 (by decide +kernel)
def b5_T : Nat := 0xfef08800fef08800fef08800fef08800
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b5_B b2_B b2_L (by decide +kernel)
def b5_Z : List SliceD := [(0xf000f00,4,[0, 1, 4])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x76f0000076f0000076f0000076f00000000000000000000000000000000000000e7088000e7088000e7088000e7088000000000000000000000000000000000010f0080010f0080010f0080010f0080000000000000000000000000000000000043088000430880004308800043088000000000000000000000000000000000002108800021088000210880002108800))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,558]
def b5_P : List Nat := []
noncomputable def b5_D6 : List StD := ([
([c7,c6,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D5 : List StD := ([
([f7,c7,c6,a0,b0],0x10000000000),
([u4,c7,c6,c5,a0,b0],0x1000000000000000),
([u6,c7,c6,c5,a0,b0],0x1000000000000000),
([o8,c7,c6,c5,a0,b0],0x1000000000000000),
([p7,c7,c6,c5,a0,b0],0x1000000000000000),
([o9,c7,c6,c5,a0,b0],0x1000000000000000),
([m0,c7,c6,c5,a0,b0],0x1000000000000000),
([e7,c7,c6,c5,a0,b0],0x1000000000000000),
([e8,c7,c6,c5,a0,b0],0x1000000000000000),
([c7,h8,c6,c5,a0,b0],0x1000000000000000),
([c7,c6,q9,c5,a0,b0],0x1000000000000000),
([c7,c6,c5,a0,b0,r0],0x1000000000000000),
([c7,c6,c5,a0,b0,u5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([u6,p7,c7,c5,a0],0x10000000000),
([u4,m0,c6,c5,a0],0x10000000000),
([c7,c6,r5,c5,b0],0x10000000000),
([c7,c6,c5,u8,b0],0x10000000000),
([c7,c6,c5,B8,b0],0x10000000000),
([B3,c7,c6,a0,b0],0x10000000000),
([B7,c7,c6,a0,b0],0x10000000000),
([o8,o9,c5,a0,b0],0x10000000000),
([B2,c7,c5,a0,b0],0x10000000000),
([B1,c7,c5,a0,b0],0x10000000000),
([c7,u7,c5,a0,b0],0x10000000000),
([r6,c6,c5,a0,b0],0x10000000000),
([B6,c6,c5,a0,b0],0x10000000000),
([B5,c6,c5,a0,b0],0x10000000000),
([c6,u9,c5,a0,b0],0x10000000000),
([c7,B0,c5,a0,b0],0x10000000000),
([e7,q9,c5,a0,b0],0x10000000000),
([c7,c6,B4,a0,b0],0x10000000000),
([c7,c6,B9,a0,b0],0x10000000000),
([e8,c6,c5,a0,r0],0x10000000000),
([c7,h8,c5,a0,u5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D3 : List StD := ([
([C3,c7,c5,a0],0x1000000),
([C2,c6,c5,a0],0x1000000),
([c6,v0,c5,b0],0x1000000),
([c7,C1,c5,b0],0x1000000),
([e7,r5,c5,b0],0x1000000),
([C0,c5,a0,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D2 : List StD := []
theorem b5_I2 : LevelN true b5_T 2 b5_D2 := by intro s h; cases h
theorem b5_C3x0:lv true b5_T b5_t 2 b5_D2 b5_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := levelStep b5_B b5_W b5_I2 (chunks 24 b5_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C3x0
  ))
theorem b5_C4x0:lv true b5_T b5_t 3 b5_D3 b5_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 24 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
theorem b5_C5x0:lv true b5_T b5_t 4 b5_D4 b5_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 24 b5_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  ))
theorem b5_C6x0:lv true b5_T b5_t 5 b5_D5 b5_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I6 : LevelN true b5_T 6 b5_D6 := levelStep b5_B b5_W b5_I5 (chunks 24 b5_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C6x0
  ))
theorem b5_L : LowN true b5_R b5_T 7 := lowSearch b5_B b5_I6 (by decide +kernel)
def b6_T : Nat := 0xe800e800e800e800e800e800e800e800
def b6_R : List Nat := [0, 1, 2, 3]
def b6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b6_B b2_B b2_L (by decide +kernel)
def b6_Z : List SliceD := [(0xff00,4,[0, 1, 2])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0xe800e800e800e800e800e800e800e800000000000000000000000000000000006800680068006800680068006800680000000000000000000000000000000000480048004800480048004800480048000000000000000000000000000000000028002800280028002800280028002800))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D4 : List StD := ([
([c7,c6,c5,a0],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
theorem b6_C4x0:lv true b6_T b6_t 3 b6_D3 b6_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 24 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_L : LowN true b6_R b6_T 5 := lowSearch b6_B b6_I4 (by decide +kernel)
def b7_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b7_R : List Nat := [0, 1, 2, 3]
def b7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b7_B b2_B b2_L (by decide +kernel)
def b7_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := [0]
noncomputable def b7_D4 : List StD := ([
([c7,c6,c5,a0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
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
def b8_T : Nat := 0xfef08800c0000000fef08800c0000000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,42,43),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,11,43)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xcccccccccccccccc,6,[0, 2, 4, 3, 5]) := mkSlice (w:=2) b8_B b1_B b1_L (by decide +kernel)
theorem b8_S1 : SliceN true b8_R b8_T (0xff00ff00ff00ff00,8,[0, 2, 1, 4, 5]) := mkSlice (w:=8) b8_B b3_B b3_L (by decide +kernel)
theorem b8_S2 : SliceN true b8_R b8_T (0xffff0000ffff0000,7,[0, 1, 3, 2, 5]) := mkSlice (w:=16) b8_B b4_B b4_L (by decide +kernel)
theorem b8_S3 : SliceN true b8_R b8_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) b8_B b5_B b5_L (by decide +kernel)
theorem b8_S4 : SliceN true b8_R b8_T (0x4444444444444444,5,[2, 3, 5, 4]) := mkSlice (w:=2) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S5 : SliceN true b8_R b8_T (0x8888888888888888,5,[2, 4, 3, 5]) := mkSlice (w:=3) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S6 : SliceN true b8_R b8_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]) := mkSlice (w:=5) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S7 : SliceN true b8_R b8_T (0x5500550055005500,5,[1, 2, 5, 4]) := mkSlice (w:=8) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S8 : SliceN true b8_R b8_T (0xaa00aa00aa00aa00,5,[2, 1, 4, 5]) := mkSlice (w:=9) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S9 : SliceN true b8_R b8_T (0x5555000055550000,5,[1, 3, 2, 5]) := mkSlice (w:=16) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S10 : SliceN true b8_R b8_T (0xaaaa0000aaaa0000,5,[1, 2, 3, 5]) := mkSlice (w:=17) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S11 : SliceN true b8_R b8_T (0xc0c0c0c0c0c0c0c0,5,[0, 3, 5, 4]) := mkSlice (w:=6) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S12 : SliceN true b8_R b8_T (0x4444000044440000,4,[2, 3, 5]) := mkSlice (w:=18) b8_B b2_B b2_L (by decide +kernel)
theorem b8_S13 : SliceN true b8_R b8_T (0xf000f000f000f00,5,[0, 1, 4, 5]) := mkSlice (w:=8) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S14 : SliceN true b8_R b8_T (0xf000f000f000f000,5,[0, 1, 5, 4]) := mkSlice (w:=12) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S15 : SliceN true b8_R b8_T (0xf0f0f0f00000000,5,[0, 1, 4, 3]) := mkSlice (w:=32) b8_B b6_B b6_L (by decide +kernel)
def b8_Z : List SliceD := [(0xcccccccccccccccc,6,[0, 2, 4, 3, 5]),(0xff00ff00ff00ff00,8,[0, 2, 1, 4, 5]),(0xffff0000ffff0000,7,[0, 1, 3, 2, 5]),(0xffffffff00000000,7,[0, 1, 2, 3, 4]),(0x4444444444444444,5,[2, 3, 5, 4]),(0x8888888888888888,5,[2, 4, 3, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]),(0x5500550055005500,5,[1, 2, 5, 4]),(0xaa00aa00aa00aa00,5,[2, 1, 4, 5]),(0x5555000055550000,5,[1, 3, 2, 5]),(0xaaaa0000aaaa0000,5,[1, 2, 3, 5]),(0xc0c0c0c0c0c0c0c0,5,[0, 3, 5, 4]),(0x4444000044440000,4,[2, 3, 5]),(0xf000f000f000f00,5,[0, 1, 4, 5]),(0xf000f000f000f000,5,[0, 1, 5, 4]),(0xf0f0f0f00000000,5,[0, 1, 4, 3])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,b8_S1,b8_S2,b8_S3,b8_S4,b8_S5,b8_S6,b8_S7,b8_S8,b8_S9,b8_S10,b8_S11,b8_S12,b8_S13,b8_S14,b8_S15,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(12,[]),(6,[]),(15,[]),(13,[]),(5,[]),(0,[]),(9,[]),(11,[]),(2,[]),(3,[]),(7,[]),(1,[]),(3,[(0,0,1)]),(8,[]),(10,[]),(3,[(0,0,4)]),(1,[(0,0,4)]),(1,[(3,0,4)]),(14,[]),(1,[(0,2,3)]),(3,[(0,1,4)]),(1,[(3,2,3)]),(1,[(0,2,4)]),(1,[(3,2,4)]),(1,[(0,1,3)]),(3,[(3,2,4)]),(1,[(3,1,3)]),(2,[(0,3,4)]),(1,[(0,3,4)]),(14,[(0,0,2)]),(1,[(0,0,4),(0,1,3)]),(1,[(0,0,4),(3,1,3)]),(1,[(0,0,4),(0,3,4)]),(1,[(3,0,4),(0,2,3)]),(1,[(3,0,4),(0,1,3)]),(1,[(3,0,4),(3,1,3)]),(11,[(2,0,3)]),(3,[(0,1,4),(2,0,5)]),(1,[(0,2,3),(0,4,5)]),(1,[(0,2,3),(0,2,4)]),(1,[(0,2,3),(0,3,4)]),(1,[(3,2,3),(2,4,5)]),(1,[(3,2,3),(0,2,4)]),(1,[(0,2,4),(2,3,5)]),(3,[(3,1,4)]),(1,[(0,2,4),(0,1,3)]),(1,[(0,2,4),(3,1,3)]),(1,[(0,2,4),(0,3,4)]),(1,[(0,1,3),(0,3,4)]),(2,[(0,3,4),(2,1,5)]),(1,[(0,3,4),(2,2,5)]),(3,[(2,1,4)]),(1,[(0,0,4),(0,1,3),(0,3,4)]),(1,[(0,2,3),(0,2,4),(0,3,4)]),(1,[(0,2,4),(0,1,3),(0,3,4)])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(2,0),(0,3)],0x8708800c000000008708800c00000000000000000000000000000000000000001022003000000030102200300000000000000000000000000000000000000003ef08800000000003ef08800000000000000000000000000000000000000000076f00800c000000076f00800c0000000000000000000000000000000000000000e708800c00000000e708800c00000000000000000000000000000000000000010f00800c000000010f00800c00000000000000000000000000000000000000004308800c000000004308800c00000000000000000000000000000000000000002108800400000000210880040000000))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,558]
def b8_P : List Nat := [19,14,15,21,26,28,30,12,29,33,20,36,41,46,48,49,17,23,25,53,54,55,31,32,34,35,39,40,44,47,51,18,22,27,38,50,42,43,45,24,37,52,13,16]
noncomputable def b8_D9 : List StD := ([
([c7,c6,c5,a0,b0,c0],0x10018018000180001800001800)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D8 : List StD := ([
([f7,c7,c6,a0,b0,c0],0x1004a005004a0004a00500100),
([c7,c6,d7,a0,b0,c0],0x1002b02b0000002b003002b030),
([m5,c6,c5,a0,b0,c0],0x1000480000030480003024800),
([e0,c6,c5,a0,b0,c0],0x100029000290002900002900),
([v2,c7,c6,c5,a0,b0,c0],0x1000000000000000000000),
([j6,c7,c6,c5,a0,b0,c0],0x100101000000100001000001000),
([f7,c7,c6,c5,a0,b0,c0],0x1001005001000100001000001000),
([C6,c7,c6,c5,a0,b0,c0],0x1000100000010000100000000),
([o8,c7,c6,c5,a0,b0,c0],0x1000000000000000000000),
([v4,c7,c6,c5,a0,b0,c0],0x100000000000000000018000),
([p7,c7,c6,c5,a0,b0,c0],0x1004900000004900000000049000),
([C5,c7,c6,c5,a0,b0,c0],0x10000000005800000000058000),
([o9,c7,c6,c5,a0,b0,c0],0x100200000002000000000000),
([v3,c7,c6,c5,a0,b0,c0],0x10000000000000000030000),
([m0,c7,c6,c5,a0,b0,c0],0x100200000002000000000000),
([m5,c7,c6,c5,a0,b0,c0],0x10002003000020003020000302000),
([e7,c7,c6,c5,a0,b0,c0],0x100005b00000000000000000),
([d2,c7,c6,c5,a0,b0,c0],0x1000000000000000000000),
([e8,c7,c6,c5,a0,b0,c0],0x100005c0000000300000300000),
([e0,c7,c6,c5,a0,b0,c0],0x1000000000000000000000),
([c7,j1,c6,c5,a0,b0,c0],0x1000000000000000000000),
([c7,h8,c6,c5,a0,b0,c0],0x1001b004001b0001b00001b000001b000),
([c7,d6,c6,c5,a0,b0,c0],0x10002a0000002a00002a000002a000),
([c7,c6,q9,c5,a0,b0,c0],0x100200000001820000200000000),
([c7,c6,d7,c5,a0,b0,c0],0x10000000000000000000300),
([c7,c6,d0,c5,a0,b0,c0],0x100000000000060000060000),
([c7,c6,c5,v1,a0,b0,c0],0x1030202003020030000020000302000),
([c7,c6,c5,C4,a0,b0,c0],0x1001000010000000100000000),
([c7,c6,c5,a0,d8,b0,c0],0x1000019019019000019000019000030319030)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D7 : List StD := ([
([m5,e0,c6,c5,a0,b0],0x1000000000000000),
([e0,c6,c5,a0,d8,b0],0x1001a01a0001a0001a00001a00),
([f7,c7,c6,d7,a0,c0],0x1000000000000000),
([c7,c6,D5,c5,b0,c0],0x1000000000000000),
([c7,c6,r5,c5,b0,c0],0x100002000000200000),
([c7,c6,d7,a0,d8,c0],0x10028028000000280003032800),
([j6,v4,c7,a0,b0,c0],0x1000000000000000),
([v2,v3,c6,a0,b0,c0],0x1000000000000000),
([f7,m5,c6,a0,b0,c0],0x10501c01c05001c0001c000000),
([f7,e0,c6,a0,b0,c0],0x100380000380003800500700),
([v7,c6,d7,a0,b0,c0],0x1000000000000000),
([m5,c6,d7,a0,b0,c0],0x10003a0000003a0003033a003),
([e0,c6,d7,a0,b0,c0],0x10002f0000002f00002f00),
([v7,c6,c5,a0,b0,c0],0x1000000000000000),
([r6,c6,c5,a0,b0,c0],0x10000594b00000000000),
([D4,c6,c5,a0,b0,c0],0x1000000000000000),
([D3,c6,c5,a0,b0,c0],0x1000000000000000),
([c6,u9,c5,a0,b0,c0],0x1002000000020000200),
([c6,d7,v6,a0,b0,c0],0x100000300000000030),
([c6,c5,v6,a0,b0,c0],0x1000000000000000),
([c7,d6,c6,c5,a0,d8,b0],0x1001f00000001f00001f000001f000),
([c7,h8,c6,c5,a0,d8,c0],0x1001d000004001d00001d0004001d000),
([f7,c7,d6,c6,a0,b0,c0],0x10000003e0003e005003e00000000),
([j6,c7,c6,d7,a0,b0,c0],0x1000000000000000000000),
([v8,c7,c6,d7,a0,b0,c0],0x1000000000000000000000),
([c7,d6,c6,d7,a0,b0,c0],0x10001e0000001e00001e000001e000),
([j6,c7,c6,d0,a0,b0,c0],0x1000000000000000000000),
([f7,c7,c6,d0,a0,b0,c0],0x10000060000000000000000),
([p7,c7,d6,c5,a0,b0,c0],0x10000000004e0000000004e000),
([g7,c7,c6,c5,a0,b0,c0],0x10000000003f005a003f000003f000),
([j6,e0,c6,c5,a0,b0,c0],0x1000000000700007000007000),
([v9,c7,c6,c5,a0,b0,c0],0x1000000004c0000000000000),
([v8,c7,c6,c5,a0,b0,c0],0x1000000000000000000000),
([f7,e0,c6,c5,a0,b0,c0],0x1000000000700007000007000),
([r8,c7,c6,c5,a0,b0,c0],0x100000600000000000000600),
([k8,c7,c6,c5,a0,b0,c0],0x104f000000003d004f003d000003d000),
([c7,h8,d6,c5,a0,b0,c0],0x104000000003c00003c0004003c000),
([m5,h8,c6,c5,a0,b0,c0],0x1040000004003900400390000039000),
([c7,k7,c6,c5,a0,b0,c0],0x10000000003b00003b0004003b000),
([c7,c6,D6,c5,a0,b0,c0],0x10000000004d00004d00000000),
([c7,c6,C8,c5,a0,b0,c0],0x1000000000000000000000),
([c7,c6,C7,c5,a0,b0,c0],0x100000000020000200000000),
([f7,c7,c6,r7,a0,b0,c0],0x106010006010001005001000001000),
([c7,c6,c5,r7,a0,b0,c0],0x106010000100000001000001000),
([c7,c6,c5,n4,a0,b0,c0],0x1000100010000000100000000),
([c7,c6,c5,D2,a0,b0,c0],0x10010000100000001000001000),
([c7,c6,c5,D0,a0,b0,c0],0x1000000000000000000000),
([c7,c6,c5,C9,a0,b0,c0],0x10302000302000000020000302000),
([e0,c6,c5,v5,a0,b0,c0],0x1000000000000000000000),
([e0,c6,c5,v1,a0,b0,c0],0x1000000000000000000000),
([c7,c6,c5,D1,a0,b0,c0],0x1001000010000000100000000),
([k8,c7,d6,c6,c5,a0,b0,c0],0x10000000000000000000000000000),
([c7,k7,d6,c6,c5,a0,b0,c0],0x10000000000000000000000000000),
([e7,c7,c6,d0,c5,a0,b0,c0],0x10000000000000000000000000000),
([e8,c7,c6,d0,c5,a0,b0,c0],0x100000000000000000000000000300),
([c7,h8,c6,d0,c5,a0,b0,c0],0x10000000000000000000000000000),
([g7,c7,c6,c5,a0,d8,b0,c0],0x10000000000000000000000000000),
([j6,c7,c6,c5,a0,d8,b0,c0],0x10000000000000000000000000000),
([w1,c7,c6,c5,a0,d8,b0,c0],0x10000000000000000000000000000),
([c7,k7,c6,c5,a0,d8,b0,c0],0x100000000000000000000000000003),
([c7,c6,c5,a0,d8,b0,w0,c0],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D6 : List StD := ([
([e0,c6,d7,a0,d8],0x102c00002c0002c00),
([c6,v0,c5,b0,c0],0x1000020000002),
([c7,d6,c6,d7,a0,d8],0x1000002e0002e00002e000),
([c7,h8,d6,c5,a0,d8],0x1000002d0002d00002d000),
([c6,E2,c5,a0,b0,c0],0x1000000000000000),
([c6,E1,c5,a0,b0,c0],0x100000000020000200),
([k8,c7,d6,c6,c5,a0,d8],0x1000000000000000000000),
([g7,c7,d6,c5,a0,d8,b0],0x1000000000000000000000),
([w1,e0,c6,c5,a0,d8,b0],0x1000000000000000000000),
([c7,c6,c5,r7,a0,d8,b0],0x1000000000000000000000),
([e0,c6,c5,a0,d8,b0,w0],0x1000000000000000000000),
([k8,c7,h8,d6,c5,a0,c0],0x1000000000000000000000),
([k8,c7,k7,c6,c5,a0,c0],0x1000000000000000000000),
([g7,c7,c6,d7,a0,d8,c0],0x1000000000000000000000),
([c7,k7,c6,d7,a0,d8,c0],0x10000000000000000000003),
([g7,c7,h8,c5,a0,d8,c0],0x1000000000000000000000),
([k8,c7,c6,c5,a0,d8,c0],0x1000000000000000000000),
([c7,c6,c5,n4,a0,d8,c0],0x1000000000000000000000),
([j6,r8,c7,c6,a0,b0,c0],0x1000000000000000000000),
([g7,j6,c7,c5,a0,b0,c0],0x1000000000000000000000),
([v9,e7,c7,c5,a0,b0,c0],0x1000000000000000000000),
([g7,c7,k7,c5,a0,b0,c0],0x1000000000000000000000),
([g7,c7,d6,c5,a0,b0,c0],0x1000000000000000000000),
([E3,c7,c6,c5,a0,b0,c0],0x1000000000000000000000),
([D9,c7,c6,c5,a0,b0,c0],0x1000000000000000000000),
([D8,c7,c6,c5,a0,b0,c0],0x1000000000000000000000),
([c7,E6,c6,c5,a0,b0,c0],0x1000000000000000000000),
([k7,c6,w2,c5,a0,b0,c0],0x1000000000000000000000),
([r6,c6,d0,c5,a0,b0,c0],0x100004b00000000000000000),
([c7,c6,c5,D7,a0,b0,c0],0x1000000000000000000000),
([c7,c6,c5,E5,a0,b0,c0],0x10000000000004c000000000),
([c7,c6,d0,n4,a0,b0,c0],0x1000000000000000000000),
([c7,c6,c5,a0,b0,E0,c0],0x1000000000000000000000),
([c7,d6,c5,a0,b0,E4,c0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D5 : List StD := ([
([g7,c7,d6,d7,a0,d8],0x1000000000000000),
([g7,k8,c7,c5,a0,c0],0x1000000000000000),
([r8,c7,c6,n4,a0,c0],0x1000000000000000),
([g7,c7,c5,n4,a0,c0],0x1000000000000000),
([g7,w2,c5,a0,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D4 : List StD := []
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := by intro s h; cases h
theorem b8_C5x0:lv true b8_T b8_t 4 b8_D4 b8_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 24 b8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  ))
theorem b8_C6x0:lv true b8_T b8_t 5 b8_D5 b8_D6 0:=lF (by decide +kernel)
theorem b8_C6x1:lv true b8_T b8_t 5 b8_D5 b8_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := levelStep b8_B b8_W b8_I5 (chunks 24 b8_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C6x0
  · exact b8_C6x1
  ))
theorem b8_C7x0:lv true b8_T b8_t 6 b8_D6 b8_D7 0:=lF (by decide +kernel)
theorem b8_C7x1:lv true b8_T b8_t 6 b8_D6 b8_D7 1:=lF (by decide +kernel)
theorem b8_C7x2:lv true b8_T b8_t 6 b8_D6 b8_D7 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I7 : LevelN true b8_T 7 b8_D7 := levelStep b8_B b8_W b8_I6 (chunks 24 b8_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C7x0
  · exact b8_C7x1
  · exact b8_C7x2
  ))
theorem b8_C8x0:lv true b8_T b8_t 7 b8_D7 b8_D8 0:=lF (by decide +kernel)
theorem b8_C8x1:lv true b8_T b8_t 7 b8_D7 b8_D8 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I8 : LevelN true b8_T 8 b8_D8 := levelStep b8_B b8_W b8_I7 (chunks 24 b8_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C8x0
  · exact b8_C8x1
  ))
theorem b8_C9x0:lv true b8_T b8_t 8 b8_D8 b8_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I9 : LevelN true b8_T 9 b8_D9 := levelStep b8_B b8_W b8_I8 (chunks 24 b8_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C9x0
  ))
theorem b8_L : LowN true b8_R b8_T 10 := lowSearch b8_B b8_I9 (by decide +kernel)
def b9_T : Nat := 0xffeca0a0cc000000f000000000000000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b9_E : List (Nat × Nat × Nat) := [(0,100,101),(1,88,90),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,26,90)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 2, 4, 5, 6]) := mkSlice (w:=1) b9_B b8_B b8_L (by decide +kernel)
def b9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 2, 4, 5, 6])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0xfeca0a0cc00000000000000000000000000000000000000000000000000000033eca0a00c000000f000000000000000000000000000000000000000000000005f4c20a0cc000000f00000000000000000000000000000000000000000000000134c0020cc000000f000000000000000000000000000000000000000000000000124a0a00c000000f00000000000000000000000000000000000000000000000004c2020cc0000003000000000000000000000000000000000000000000000000024a0a0440000001000000000000000))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0]
noncomputable def b9_D10 : List StD := ([
([c7,c6,c5,a0,b0,c0,c8],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D9 : List StD := []
theorem b9_I9 : LevelN true b9_T 9 b9_D9 := by intro s h; cases h
theorem b9_C10x0:lv true b9_T b9_t 9 b9_D9 b9_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I10 : LevelN true b9_T 10 b9_D10 := levelStep b9_B b9_W b9_I9 (chunks 24 b9_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C10x0
  ))
theorem b9_L : LowN true b9_R b9_T 11 := lowSearch b9_B b9_I10 (by decide +kernel)
def b10_T : Nat := 0xfac08000fac08000fac08000fac08000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,6,22)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b10_B b0_B b0_L (by decide +kernel)
def b10_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7ac000007ac000007ac000007ac00000000000000000000000000000000000003a4080003a4080003a4080003a4080000000000000000000000000000000000052c0800052c0800052c0800052c080000000000000000000000000000000000010c0800010c0800010c0800010c08000000000000000000000000000000000000a4080000a4080000a4080000a408000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D5 : List StD := ([
([c7,c6,c5,a0,b0],0x1000000100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D4 : List StD := []
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := by intro s h; cases h
theorem b10_C5x0:lv true b10_T b10_t 4 b10_D4 b10_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I5 : LevelN true b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 24 b10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  ))
theorem b10_L : LowN true b10_R b10_T 6 := lowSearch b10_B b10_I5 (by decide +kernel)
def b11_T : Nat := 0xfff08800c0000000fff08800c0000000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5]
def b11_E : List (Nat × Nat × Nat) := [(0,42,43),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,11,43)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN false b11_R b11_T (0xaaaaaaaaaaaaaaaa,6,[1, 2, 4, 3, 5]) := mkSlice (w:=1) b11_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b11_S1 : SliceN false b11_R b11_T (0x4444444444444444,5,[2, 3, 5, 4]) := mkSlice (w:=2) b11_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b11_S2 : SliceN false b11_R b11_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]) := mkSlice (w:=5) b11_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b11_S3 : SliceN false b11_R b11_T (0xaa00aa00aa00aa00,5,[2, 1, 4, 5]) := mkSlice (w:=9) b11_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b11_S4 : SliceN false b11_R b11_T (0xaaaa0000aaaa0000,5,[1, 2, 3, 5]) := mkSlice (w:=17) b11_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b11_S5 : SliceN false b11_R b11_T (0xc0c0c0c0c0c0c0c0,5,[0, 3, 5, 4]) := mkSlice (w:=6) b11_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b11_S6 : SliceN false b11_R b11_T (0x4444000044440000,4,[2, 3, 5]) := mkSlice (w:=18) b11_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b11_S7 : SliceN false b11_R b11_T (0xf000f000f000f000,5,[0, 1, 5, 4]) := mkSlice (w:=12) b11_B b7_B (lower_down b7_L) (by decide +kernel)
def b11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1, 2, 4, 3, 5]),(0x4444444444444444,5,[2, 3, 5, 4]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]),(0xaa00aa00aa00aa00,5,[2, 1, 4, 5]),(0xaaaa0000aaaa0000,5,[1, 2, 3, 5]),(0xc0c0c0c0c0c0c0c0,5,[0, 3, 5, 4]),(0x4444000044440000,4,[2, 3, 5]),(0xf000f000f000f000,5,[0, 1, 5, 4])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN false b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,b11_S4,b11_S5,b11_S6,b11_S7,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(1,[]),(3,[]),(2,[]),(4,[]),(7,[]),(5,[]),(3,[(0,0,2)]),(0,[]),(2,[(0,0,1)])]
def b11_t : Tabs := (b11_C.map (mkCut false b11_Z),[],[(30,45,29,43,15,52),(56,15,45,30,27,43),(56,39,51,43,45,52),(30,51,27,52,23,56),(52,27,51,30,23,56),(43,29,45,30,15,56),(56,23,51,30,29,52),(30,51,29,43,27,52),(56,15,46,30,27,43),(30,45,29,43,27,52),(30,45,29,43,46,52),(52,46,51,30,23,56)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(16,0),(0,23)],0xff908800c0000000ff908800c000000000000000000000000000000000000000000040000000fff00000400000000000000000000000000000000000000000003ff08800000000003ff08800000000000000000000000000000000000000000077f00800c000000077f00800c0000000000000000000000000000000000000000f708800c00000000f708800c00000000000000000000000000000000000000000f00800c000000000f00800c00000000000000000000000000000000000000000308800c000000000308800c00000000000000000000000000000000000000000108800400000000010880040000000))
theorem b11_W : TabsP false b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [0,1,2,3,4,5,6,525,7,526,8,527,558]
def b11_P : List Nat := [536,529,530,532,534,528,535,533,531,9]
noncomputable def b11_D8 : List StD := ([
([c7,c6,c5,a0,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D7 : List StD := ([
([c7,c6,d7,a0,b0,c0],0x10000319003000000000),
([c7,e3,c5,a0,b0,c0],0x100000002020000000),
([e7,c6,c5,a0,b0,c0],0x1000000000000000),
([E7,c6,c5,a0,b0,c0],0x1000000000000000),
([e0,c6,c5,a0,b0,c0],0x1000000000000000),
([c6,c5,a0,b0,r0,c0],0x1000000000000000),
([c7,e3,c6,c5,a0,b0,c0],0x100000002000060000000000),
([c7,d6,c6,c5,a0,b0,c0],0x100000000020000600000000),
([c7,c6,d7,c5,a0,b0,c0],0x10000300000000000000000),
([c7,c6,d0,c5,a0,b0,c0],0x10000030000000000000000),
([c7,c6,c5,e5,a0,b0,c0],0x1000000000000000000000),
([c7,c6,c5,d3,a0,b0,c0],0x10000000000000060000000),
([c7,c6,c5,a0,d8,b0,c0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D6 : List StD := ([
([c6,c5,a0,b0,w3],0x10000000000),
([c6,c5,u8,b0,c0],0x10000000000),
([u7,c5,a0,b0,c0],0x10000000000),
([c7,c6,d7,e5,a0,c0],0x10500000000000000),
([c7,c6,d7,a0,d8,c0],0x1001001900000000000),
([c7,e3,c5,e5,b0,c0],0x10400000000000000),
([c7,e3,c5,d3,b0,c0],0x1000000000000000),
([c7,e3,d7,a0,b0,c0],0x1000000000000000),
([w4,e3,c5,a0,b0,c0],0x1000000000000000),
([e7,e3,c5,a0,b0,c0],0x1000000000000000),
([e0,e3,c5,a0,b0,c0],0x1000000000000000),
([c6,c5,a0,b0,w3,c0],0x1000000000000000),
([c7,c6,c5,d3,a0,d8,b0],0x10000000100000000000000),
([c7,c6,d7,c5,a0,d8,c0],0x1000000000000000000000),
([c7,c6,c5,e5,a0,d8,c0],0x10000000000000400000000),
([c7,e3,c6,c5,d3,b0,c0],0x1000000000000000000000),
([c7,c6,c5,e5,d3,b0,c0],0x10000000050000000000000),
([c7,c6,d7,d3,a0,b0,c0],0x1010050000000700000000000),
([e7,c6,c5,d3,a0,b0,c0],0x1000000000000000000000),
([c7,e3,c5,a0,d8,b0,c0],0x1000004000000001800000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D5 : List StD := ([
([c7,e3,d7,e5,c0],0x10000000000),
([c7,c6,c5,e5,d3,d8],0x1000000000000000),
([c7,e3,c5,d3,d8,b0],0x1000010000180000000),
([c7,e3,d7,a0,d8,c0],0x10010000000000000),
([c7,e3,d7,d3,b0,c0],0x101000007000000000),
([w4,e3,c5,d3,b0,c0],0x10000001a000000000),
([e7,e3,c5,d3,b0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D4 : List StD := []
theorem b11_I4 : LevelN false b11_T 4 b11_D4 := by intro s h; cases h
theorem b11_C5x0:lv false b11_T b11_t 4 b11_D4 b11_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I5 : LevelN false b11_T 5 b11_D5 := levelStep b11_B b11_W b11_I4 (chunks 24 b11_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C5x0
  ))
theorem b11_C6x0:lv false b11_T b11_t 5 b11_D5 b11_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN false b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 24 b11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  ))
theorem b11_C7x0:lv false b11_T b11_t 6 b11_D6 b11_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN false b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 24 b11_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  ))
theorem b11_C8x0:lv false b11_T b11_t 7 b11_D7 b11_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN false b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 24 b11_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  ))
theorem b11_L : LowN false b11_R b11_T 9 := lowSearch b11_B b11_I8 (by decide +kernel)
def b12_T : Nat := 0xfff8cc00f0000000fff8cc00f0000000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,50,51),(1,40,42),(2,24,28),(3,20,28),(4,12,28),(5,10,42)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN false b12_R b12_T (0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S1 : SliceN false b12_R b12_T (0xcccccccccccccccc,7,[0, 2, 4, 3, 5]) := mkSlice (w:=2) b12_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b12_S2 : SliceN false b12_R b12_T (0x5050505050505050,5,[1, 3, 5, 4]) := mkSlice (w:=4) b12_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b12_S3 : SliceN false b12_R b12_T (0x4444444444444444,5,[2, 4, 3, 5]) := mkSlice (w:=2) b12_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b12_S4 : SliceN false b12_R b12_T (0x2222222222222222,5,[2, 3, 5, 4]) := mkSlice (w:=1) b12_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b12_S5 : SliceN false b12_R b12_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b12_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b12_S6 : SliceN false b12_R b12_T (0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]) := mkSlice (w:=1) b12_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b12_S7 : SliceN false b12_R b12_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 5, 4]) := mkSlice (w:=5) b12_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b12_S8 : SliceN false b12_R b12_T (0x1111000011110000,4,[2, 3, 5]) := mkSlice (w:=16) b12_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b12_S9 : SliceN false b12_R b12_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b12_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b12_S10 : SliceN false b12_R b12_T (0xf0f0f0f00000000,5,[0, 1, 4, 3]) := mkSlice (w:=32) b12_B b7_B (lower_down b7_L) (by decide +kernel)
def b12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,7,[0, 2, 4, 3, 5]),(0x5050505050505050,5,[1, 3, 5, 4]),(0x4444444444444444,5,[2, 4, 3, 5]),(0x2222222222222222,5,[2, 3, 5, 4]),(0x8888888888888888,5,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,5,[1, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 5, 4]),(0x1111000011110000,4,[2, 3, 5]),(0x4040404040404040,4,[3, 4, 5]),(0xf0f0f0f00000000,5,[0, 1, 4, 3])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN false b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,b12_S4,b12_S5,b12_S6,b12_S7,b12_S8,b12_S9,b12_S10,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(2,[]),(10,[]),(4,[]),(6,[]),(9,[]),(10,[(0,0,1)]),(10,[(0,0,2)]),(3,[]),(0,[]),(1,[]),(5,[]),(0,[(0,0,4)]),(7,[]),(0,[(0,1,3)]),(1,[(0,1,2)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(0,[(1,2,3)]),(0,[(0,2,4)]),(1,[(0,3,4)]),(0,[(1,2,4)]),(1,[(1,3,4)]),(0,[(0,3,4)]),(1,[(0,2,4)]),(0,[(1,3,4)]),(10,[(1,0,3)]),(0,[(0,0,4),(0,1,3)]),(0,[(0,0,4),(0,3,4)]),(0,[(0,1,3),(0,3,4)]),(1,[(0,1,2),(0,2,4)]),(0,[(1,2,3),(0,4,5)]),(1,[(1,3,4),(0,1,5)]),(0,[(1,2,4),(0,3,5)]),(1,[(1,3,4),(0,2,5)]),(0,[(0,3,4),(1,2,5)]),(0,[(1,3,4),(0,2,5)]),(5,[(0,0,2)]),(0,[(0,0,4),(0,1,3),(0,3,4)])]
def b12_t : Tabs := (b12_C.map (mkCut false b12_Z),[],[(52,27,49,28,23,51),(51,45,49,42,39,52),(42,49,45,51,50,56),(51,15,39,28,23,42),(51,15,39,28,27,42),(56,39,49,42,45,52),(52,15,45,28,23,42),(28,50,27,52,23,42),(42,23,39,28,15,51),(56,15,45,28,27,42),(28,49,27,52,23,56),(56,23,49,28,27,51),(42,49,45,51,39,56),(56,39,50,42,45,28),(52,27,50,28,23,42),(28,50,15,51,23,42),(28,39,23,42,15,51),(28,45,27,52,23,56),(28,50,27,52,23,51),(51,27,49,42,39,56),(52,45,49,28,23,56),(28,49,27,52,15,56),(28,39,23,42,45,51)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(17,0),(0,24),(8,0),(0,7),(0,15),(0,3),(0,12),(0,5),(0,27)],0xf878cc00f0000000f878cc00f00000000000000000000000000000000000000000e04c00f000000000e04c00f0000000000000000000000000000000000000007338c000f00000007338c000f00000000000000000000000000000000000000000388c007000000000388c00700000000000000000000000000000000000000099f88400f000000099f88400f0000000000000000000000000000000000000000398cc00f00000000398cc00f000000000000000000000000000000000000000000400f0000000ff000400f00000000000000000000000000000000000000000ff08cc00f0000000ff08cc00f000000000000000000000000000000000000000000120000001fff10001200000000000000000000000000000000000000000000ff8cc00000000000ff8cc00000000000000000000000000000000000000000033f80c00f000000033f80c00f0000000000000000000000000000000000000000730cc00f00000000730cc00f00000000000000000000000000000000000000000700c00f000000000700c00f0000000000000000000000000000000000000000018cc00300000000018cc00300000000000000000000000000000000000000000084400100000000008440010000000))
theorem b12_W : TabsP false b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := [0,1,2,3,525,4,5,6,526,7,527,8,558]
def b12_P : List Nat := [528,535,534,531,530,9,11,10,529,532,13,533,15,536,545,541,37,23,28,24,30,34,539,26,14,542,544,18,31,21,33,16,19,540,32,543,546,22,537,538,17,29,36,12,547,38,27,35,20,25]
noncomputable def b12_D9 : List StD := ([
([c7,c6,c5,a0,b0,c0],0x10000000180180180180606060606)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D8 : List StD := ([
([c7,c6,d7,a0,b0,c0],0x10000000001d01d000390390),
([e7,c6,c5,a0,b0,c0],0x10000000018000700700),
([c7,d6,c5,a0,b0,c0],0x100000000000005c05c0),
([e8,c6,c5,a0,b0,c0],0x1000000000000000),
([e0,c6,c5,a0,b0,c0],0x1000000000000000),
([c7,j1,c6,c5,a0,b0,c0],0x1000000000018000000000006),
([c7,e3,c6,c5,a0,b0,c0],0x1001900100100018018000000000006),
([c7,h8,c6,c5,a0,b0,c0],0x100500500500180000000000000),
([c7,d6,c6,c5,a0,b0,c0],0x1000000018001801800000000000),
([c7,c6,e4,c5,a0,b0,c0],0x1000000000000501000000060),
([c7,c6,d7,c5,a0,b0,c0],0x1000000000000001d018000039060),
([c7,c6,d0,c5,a0,b0,c0],0x1000000000000501000000060),
([c7,c6,c5,e5,a0,b0,c0],0x10000000000000018059000480480480),
([c7,c6,c5,d3,a0,b0,c0],0x100000000000000069000490490490),
([c7,c6,c5,a0,i3,b0,c0],0x10000040000000000000601b00),
([c7,c6,c5,a0,d8,b0,c0],0x10000001a00000002c02c02c00002a02a0),
([c7,c6,c5,a0,b0,E8,c0],0x100000000000000000001b00),
([c7,c6,c5,a0,b0,p0,c0],0x1000000000040000000003c03c0),
([c7,c6,c5,a0,b0,c0,w5],0x100000000000000000001b00),
([c7,c6,c5,a0,b0,c0,h9],0x1000000000000054e019000003e003e),
([c7,c6,c5,a0,b0,c0,E9],0x100000000000000000006a00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D7 : List StD := ([
([c7,d6,c5,a0,d8,b0],0x10001a00000000002b02b0),
([c7,c6,c5,a0,b0,w9],0x1000000400000003d03d0),
([c7,c6,d7,a0,d8,c0],0x10001a000002d02d00005a00),
([c7,c6,c5,a0,w8,c0],0x100000000000001b00),
([c7,c6,c5,a0,e9,c0],0x1000000002e501900003f003f),
([e7,c6,d7,a0,b0,c0],0x100000000001d00000),
([c7,d6,d7,a0,b0,c0],0x100000000000005f00),
([e8,c6,d7,a0,b0,c0],0x100000000000000390),
([e0,c6,d7,a0,b0,c0],0x1000000000000000),
([c7,c6,c5,s0,b0,c0],0x100000000000001b00),
([c7,c6,p6,a0,b0,c0],0x1000000000000000),
([c7,c6,c5,x2,b0,c0],0x100000000000005b00),
([e7,e3,c5,a0,b0,c0],0x100190010010000000006),
([c7,c6,j3,a0,b0,c0],0x10000000054b01000000),
([p8,d6,c5,a0,b0,c0],0x1000000000000000),
([e7,d6,c5,a0,b0,c0],0x1000000000000000),
([F0,c6,c5,a0,b0,c0],0x10050000000000000),
([p8,c6,c5,a0,b0,c0],0x1000000000000000),
([c7,p5,c5,a0,b0,c0],0x10000004000000000),
([c7,c6,G4,a0,b0,c0],0x1000000000000000),
([e8,d6,c5,a0,b0,c0],0x1000000000000000),
([e0,d6,c5,a0,b0,c0],0x1000000000000000),
([c7,F7,c5,a0,b0,c0],0x1000000000000000),
([l0,c6,c5,a0,b0,c0],0x1000000000000000),
([c7,j2,c5,a0,b0,c0],0x1000000000000000),
([F4,c6,c5,a0,b0,c0],0x100000000000001b00),
([G0,c6,c5,a0,b0,c0],0x100000000000003c00),
([c7,G3,c5,a0,b0,c0],0x1000000000000000),
([w7,c6,c5,a0,b0,c0],0x100000000000001b00),
([s1,c6,c5,a0,b0,c0],0x100000000000003e00),
([G2,c6,c5,a0,b0,c0],0x1000000000000000),
([c6,c5,j7,a0,b0,c0],0x1000000000000000),
([c6,c5,r9,a0,b0,c0],0x10000060000000000),
([c6,c5,v5,a0,b0,c0],0x1000000000000000),
([c7,d7,q8,a0,b0,c0],0x10002f001d01d000000001d0),
([c6,c5,a0,m6,b0,c0],0x10070019000101c070100706700),
([c6,c5,a0,k9,b0,c0],0x102020603000301e040400000),
([c6,c5,a0,m7,b0,c0],0x104f06000000380000000),
([c7,c6,a0,n6,b0,c0],0x1000000000000001b0),
([c7,c6,c5,d3,a0,d8,b0],0x1000000000000000000000),
([c7,c6,c5,e5,a0,d8,c0],0x1000000000000000000000),
([e7,c6,e4,c5,a0,b0,c0],0x1000000000000010000010070),
([e8,c6,e4,c5,a0,b0,c0],0x10000000000000000004000),
([e7,c6,d7,c5,a0,b0,c0],0x100000000010000000001c0070),
([e8,c6,d7,c5,a0,b0,c0],0x100000000040000000001e0060),
([e7,c6,d0,c5,a0,b0,c0],0x10000000001000010000010070),
([e8,c6,d0,c5,a0,b0,c0],0x100000000030000000003000),
([c7,d6,c5,F3,a0,b0,c0],0x1000000000000000000000),
([c7,c6,c5,e5,d3,b0,c0],0x1000000000000000000000),
([c7,c6,c5,F9,a0,b0,c0],0x1000000000000000000000),
([c7,c6,d7,e5,a0,b0,c0],0x100000000001c00001d02f000000),
([e7,c6,c5,e5,a0,b0,c0],0x10000000000000000000700),
([c7,d6,c5,e5,a0,b0,c0],0x1000000000000000000000),
([e8,c6,c5,e5,a0,b0,c0],0x10000000000000000000600),
([e0,c6,c5,e5,a0,b0,c0],0x1000000000000000000000),
([c7,c6,c5,F5,a0,b0,c0],0x1000000000000000000000),
([c7,c6,d7,d3,a0,b0,c0],0x1000000000000000000000),
([e7,c6,c5,d3,a0,b0,c0],0x10000000000000000000700),
([c7,d6,c5,d3,a0,b0,c0],0x10000000000000580180000000),
([e8,c6,c5,d3,a0,b0,c0],0x1000000000000000000000),
([e0,c6,c5,d3,a0,b0,c0],0x10000000000000000000600),
([c7,c6,c5,s0,a0,b0,c0],0x10000000000000000001b000),
([c7,c6,c5,x2,a0,b0,c0],0x10000000000000000005b000),
([e8,c6,c5,a0,k9,b0,c0],0x10020000000000000000000),
([e0,c6,c5,a0,m7,b0,c0],0x1000000000000000000000),
([c7,c5,e5,a0,F8,b0,c0],0x10000000000000000000070),
([c7,c6,c5,a0,F2,b0,c0],0x1001a0000000000000000000),
([c7,d6,c5,a0,w6,b0,c0],0x10018005800000000000000000),
([c7,c6,c5,a0,w6,b0,c0],0x1000000000000000000000),
([c7,c6,c5,a0,p9,b0,c0],0x100100040001c01c0000000001b01b00),
([c7,c6,d7,a0,n5,b0,c0],0x10001c000000000000000000),
([c7,c6,c5,a0,n5,b0,c0],0x100000000000000000400001),
([c7,c6,c5,a0,q0,b0,c0],0x10001000000000000000000),
([c7,c6,d3,a0,n6,b0,c0],0x1000000000000000000001b0),
([c7,c6,c5,a0,j8,b0,c0],0x1000000000000001000300001),
([c7,c6,e4,a0,i3,b0,c0],0x1000000000000000000000),
([c7,c6,d7,a0,i3,b0,c0],0x10001c000000000000000000),
([c7,d6,c5,a0,i3,b0,c0],0x1000000000000000000000),
([c7,c6,d7,a0,d8,b0,c0],0x100000000000000000005a00),
([e7,c6,c5,a0,d8,b0,c0],0x1000000300000002c00000000),
([c7,d6,c5,a0,d8,b0,c0],0x100000000000000000002b00),
([l0,c6,c5,a0,d8,b0,c0],0x10000004000000000000000),
([e8,c6,c5,a0,d8,b0,c0],0x10000000000000000000200),
([e0,c6,c5,a0,d8,b0,c0],0x100000000000000000004f00),
([c7,c6,c5,a0,w8,b0,c0],0x100000000000000000001b00),
([c7,c6,c5,a0,e9,b0,c0],0x100000000000052e00000003f00),
([c7,c6,c5,a0,b0,F6,c0],0x1000000000000000000000),
([c7,c6,c5,a0,b0,w9,c0],0x100000000000000000003d00),
([c7,c6,c5,a0,b0,G1,c0],0x1000000000000000000068003),
([e8,c6,c5,a0,b0,c0,F1],0x1000000000000000000000),
([e7,c6,c5,a0,b0,c0,h9],0x100000000000004e0190000501900),
([e8,c6,c5,a0,b0,c0,h9],0x100000000000000000003005),
([c7,c6,d7,c5,e5,a0,b0,c0],0x1000000000000000000000590000000),
([c7,d6,c6,c5,d3,a0,b0,c0],0x10000000000000000000000000000),
([c7,c6,c5,e5,a0,d8,b0,c0],0x1000000000000000000002c00000000),
([c7,c6,c5,d3,a0,d8,b0,c0],0x1000000000000000000000000002a00),
([c7,c6,c5,a0,i3,d8,b0,c0],0x1000000100000000000000000002a000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D6 : List StD := ([
([c7,d6,d7,a0,d8],0x101a00000005e00),
([x5,c5,a0,b0,c0],0x10030030040000),
([x6,c5,a0,b0,c0],0x10000000000),
([d6,n7,a0,b0,c0],0x1000050050000),
([c6,n7,a0,b0,c0],0x10000000000),
([c7,c6,c5,e5,d3,d8],0x1000000000000000),
([c7,d6,c5,e5,a0,d8],0x1000000000000000),
([c7,c6,d7,d3,a0,d8],0x1000000000001f0000),
([c7,d6,c5,a0,q0,b0],0x10100000000000000),
([e8,c6,d7,e5,a0,c0],0x1000003a000002f00000),
([e7,c6,d7,a0,d8,c0],0x1000000002d0000000),
([l0,c6,d7,a0,d8,c0],0x1001f04000000000000),
([e8,c6,d7,a0,d8,c0],0x10000000000000200),
([e7,c6,c5,a0,e9,c0],0x1000000002e019000501900),
([H9,c6,c5,a0,e9,c0],0x100000000000003005),
([e8,c6,c5,a0,e9,c0],0x100000000000003005),
([e7,c6,j3,a0,b0,c0],0x1000000004b0100050100),
([e8,c6,j3,a0,b0,c0],0x100000000000003005),
([c6,c5,s2,a0,b0,c0],0x104a0003004000000000),
([c6,d7,G7,a0,b0,c0],0x100000029000000000),
([c6,e4,j7,a0,b0,c0],0x10000000000000100),
([c6,c5,G5,a0,b0,c0],0x100300030190000000300),
([c6,d7,j7,a0,b0,c0],0x1000000000000000),
([d6,c5,n7,a0,b0,c0],0x1000000000000000),
([e3,c5,j7,a0,b0,c0],0x100003000001000000),
([d6,c5,j7,a0,b0,c0],0x1000000000000000),
([c6,c5,H0,a0,b0,c0],0x1000000000000000),
([c6,c5,H3,a0,b0,c0],0x1000000000000000),
([c6,c5,G8,a0,b0,c0],0x1000000000000000),
([c6,c5,H1,a0,b0,c0],0x1000000000000000),
([c6,d7,r9,a0,b0,c0],0x1000000000000000),
([d6,c5,r9,a0,b0,c0],0x1000000000000000),
([e8,d7,q8,a0,b0,c0],0x10002f00000000001e00),
([c6,c5,a0,x3,b0,c0],0x101a040000001c0000000),
([c6,c5,a0,G6,b0,c0],0x10000500000000000),
([c6,c5,a0,q1,b0,c0],0x100040190001002800280702800),
([d6,c5,a0,x4,b0,c0],0x10028004c00000000000),
([c6,c5,a0,x4,b0,c0],0x10070000000000000),
([c6,d7,a0,m6,b0,c0],0x10000000002900000029),
([e3,c5,a0,m6,b0,c0],0x1000019000000100000),
([d6,c5,a0,m6,b0,c0],0x100280000000000000),
([c6,c5,a0,x7,b0,c0],0x1000000000000000),
([c6,c5,a0,H4,b0,c0],0x1000000000000000),
([c6,c5,a0,G9,b0,c0],0x10200030200302000200200),
([c6,c5,a0,H2,b0,c0],0x100200000000020000),
([c6,c5,e5,k9,b0,c0],0x102020000001e0000000),
([c6,c5,a0,s3,b0,c0],0x10020000000000000),
([c6,d7,a0,k9,b0,c0],0x1020200000000000001e),
([x5,c5,a0,k9,b0,c0],0x100200000004000000),
([d6,c5,a0,k9,b0,c0],0x10020000000000000),
([c6,c5,d3,m7,b0,c0],0x1000000000000000),
([c6,d7,a0,m7,b0,c0],0x1038000000000380000038),
([x6,c5,a0,m7,b0,c0],0x1000000000000000),
([d6,c5,a0,m7,b0,c0],0x1000000000000000),
([c6,c5,a0,I0,b0,c0],0x1000000000000000),
([c7,c5,a0,H5,b0,c0],0x1000000000000000),
([c7,c6,a0,H8,b0,c0],0x101a0000001a00000000),
([c7,c6,a0,H6,b0,c0],0x1000000000000000),
([c7,d6,a0,n6,b0,c0],0x10001a000000000000),
([c7,d6,c5,d3,a0,d8,b0],0x100000000000000000002b00),
([l0,c6,c5,d3,a0,d8,b0],0x100000001f000000000000200),
([e0,c6,c5,d3,a0,d8,b0],0x100000000000000000002a00),
([c7,c6,c5,a0,q0,d8,b0],0x1000000000000000000000),
([c7,d6,c5,a0,i3,d8,b0],0x1003b010000000000000002b000),
([e8,c6,d7,c5,e5,a0,c0],0x1000000000000000001e0000),
([c7,c6,d7,e5,a0,d8,c0],0x1000000000000002d0000000),
([e7,c6,c5,e5,a0,d8,c0],0x1000000000000000000000),
([l0,c6,c5,e5,a0,d8,c0],0x10000000000000000004d000),
([e8,c6,c5,e5,a0,d8,c0],0x10000000000000000002000),
([c6,c5,j7,e5,a0,b0,c0],0x1000000000000000000000),
([p8,d6,c5,d3,a0,b0,c0],0x10000000000000000004c02800),
([e7,d6,c5,d3,a0,b0,c0],0x10000000000000000000700),
([p8,c6,c5,d3,a0,b0,c0],0x10000000000000000000700),
([e8,d6,c5,d3,a0,b0,c0],0x10000000000000000000200),
([l0,c6,c5,d3,a0,b0,c0],0x10000000000000000000200),
([c6,c5,j7,d3,a0,b0,c0],0x10000000300000000000000),
([c7,c6,c5,a0,p9,d8,c0],0x1000000000003b0000000000),
([c7,c6,c5,a0,H7,b0,c0],0x10000000000000000030000),
([c7,c6,e4,a0,p9,b0,c0],0x1000000000000000000000),
([c7,d6,c5,a0,p9,b0,c0],0x103b01000000000001a00000000),
([c7,c6,d7,e5,n5,b0,c0],0x1000000000000000003a0000),
([e7,c6,d7,a0,n5,b0,c0],0x100000000000000000029000),
([e8,c6,d7,a0,n5,b0,c0],0x1000003a0000000000000000),
([c6,c5,j7,a0,d8,b0,c0],0x1000000004a03000000000000),
([e7,c6,c5,a0,e9,b0,c0],0x10000000000002e0000050000),
([c6,c5,a0,m6,d8,b0,c0],0x1000001a040003000000000000),
([c6,c5,a0,s3,d8,b0,c0],0x10000200004d0000000000000),
([c7,c6,a0,n6,d8,b0,c0],0x1000001a0000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
noncomputable def b12_D5 : List StD := ([
([c6,d7,a0,x3,c0],0x10400000000029),
([c6,d7,a0,x7,c0],0x10000000000),
([c6,d7,e5,k9,c0],0x1020000000001e),
([l0,c6,c5,e5,d3,d8],0x10000000000002000),
([c6,c5,a0,q1,d8,b0],0x1000003001f00000000),
([c7,d6,a0,n6,d8,b0],0x1001a0000000000000),
([c6,c5,s2,e5,a0,c0],0x1000000000000000),
([c6,e4,s2,a0,b0,c0],0x10000004000000000),
([d6,n7,d3,a0,b0,c0],0x1000000000000000),
([c6,n7,d3,a0,b0,c0],0x1000000000000000),
([c6,d7,a0,m6,d8,c0],0x1001f04000000000000),
([c6,c5,a0,I1,b0,c0],0x10000500000000000),
([c6,d7,a0,q1,b0,c0],0x101f0040000005d000000),
([e3,c5,a0,q1,b0,c0],0x100001900000000000),
([c6,d7,a0,s3,d8,c0],0x10020000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D4 : List StD := []
theorem b12_I4 : LevelN false b12_T 4 b12_D4 := by intro s h; cases h
theorem b12_C5x0:lv false b12_T b12_t 4 b12_D4 b12_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN false b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 24 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
theorem b12_C6x0:lv false b12_T b12_t 5 b12_D5 b12_D6 0:=lF (by decide +kernel)
theorem b12_C6x1:lv false b12_T b12_t 5 b12_D5 b12_D6 1:=lF (by decide +kernel)
theorem b12_C6x2:lv false b12_T b12_t 5 b12_D5 b12_D6 2:=lF (by decide +kernel)
theorem b12_C6x3:lv false b12_T b12_t 5 b12_D5 b12_D6 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN false b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 24 b12_D6 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  · exact b12_C6x1
  · exact b12_C6x2
  · exact b12_C6x3
  ))
theorem b12_C7x0:lv false b12_T b12_t 6 b12_D6 b12_D7 0:=lF (by decide +kernel)
theorem b12_C7x1:lv false b12_T b12_t 6 b12_D6 b12_D7 1:=lF (by decide +kernel)
theorem b12_C7x2:lv false b12_T b12_t 6 b12_D6 b12_D7 2:=lF (by decide +kernel)
theorem b12_C7x3:lv false b12_T b12_t 6 b12_D6 b12_D7 3:=lF (by decide +kernel)
theorem b12_C7x4:lv false b12_T b12_t 6 b12_D6 b12_D7 4:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I7 : LevelN false b12_T 7 b12_D7 := levelStep b12_B b12_W b12_I6 (chunks 24 b12_D7 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C7x0
  · exact b12_C7x1
  · exact b12_C7x2
  · exact b12_C7x3
  · exact b12_C7x4
  ))
theorem b12_C8x0:lv false b12_T b12_t 7 b12_D7 b12_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I8 : LevelN false b12_T 8 b12_D8 := levelStep b12_B b12_W b12_I7 (chunks 24 b12_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C8x0
  ))
theorem b12_C9x0:lv false b12_T b12_t 8 b12_D8 b12_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I9 : LevelN false b12_T 9 b12_D9 := levelStep b12_B b12_W b12_I8 (chunks 24 b12_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C9x0
  ))
theorem b12_L : LowN false b12_R b12_T 10 := lowSearch b12_B b12_I9 (by decide +kernel)
def b13_T : Nat := 0xf8800000f8800000f8800000f8800000
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,19,27),(4,7,23)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b13_B b6_B b6_L (by decide +kernel)
def b13_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xf8800000f8800000f8800000f88000000000000000000000000000000000000078800000788000007880000078800000000000000000000000000000000000007080000070800000708000007080000000000000000000000000000000000000188000001880000018800000188000000000000000000000000000000000000008800000088000000880000008800000))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [0]
noncomputable def b13_D5 : List StD := ([
([c7,c6,c5,a0,b0],0x1010100100010001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D4 : List StD := []
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := by intro s h; cases h
theorem b13_C5x0:lv true b13_T b13_t 4 b13_D4 b13_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN true b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 24 b13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  ))
theorem b13_L : LowN true b13_R b13_T 6 := lowSearch b13_B b13_I5 (by decide +kernel)
def b14_T : Nat := 0xffc08000ffc08000ffc08000ffc08000
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,6,22)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b14_B b0_B b0_L (by decide +kernel)
def b14_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7fc000007fc000007fc000007fc00000000000000000000000000000000000003f4080003f4080003f4080003f4080000000000000000000000000000000000003c0800003c0800003c0800003c080000000000000000000000000000000000000c0800000c0800000c0800000c080000000000000000000000000000000000000408000004080000040800000408000))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D5 : List StD := ([
([c7,c6,c5,a0,b0],0x1000000101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D4 : List StD := []
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := by intro s h; cases h
theorem b14_C5x0:lv true b14_T b14_t 4 b14_D4 b14_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I5 : LevelN true b14_T 5 b14_D5 := levelStep b14_B b14_W b14_I4 (chunks 24 b14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C5x0
  ))
theorem b14_L : LowN true b14_R b14_T 6 := lowSearch b14_B b14_I5 (by decide +kernel)
def b15_T : Nat := 0xfac0c000fac0c000fac0c000fac0c000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,6,22)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x55555555,5,[1, 3, 4, 2]) := mkSlice (w:=0) b15_B b6_B b6_L (by decide +kernel)
theorem b15_S1 : SliceN true b15_R b15_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b15_B b0_B b0_L (by decide +kernel)
theorem b15_S2 : SliceN true b15_R b15_T (0xcccccccc,5,[0, 3, 4, 2]) := mkSlice (w:=2) b15_B b7_B b7_L (by decide +kernel)
theorem b15_S3 : SliceN true b15_R b15_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b15_B b2_B b2_L (by decide +kernel)
def b15_Z : List SliceD := [(0x55555555,5,[1, 3, 4, 2]),(0xaaaaaaaa,5,[1, 2, 3, 4]),(0xcccccccc,5,[0, 3, 4, 2]),(0x50505050,4,[1, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,b15_S1,b15_S2,b15_S3,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ac000003ac000003ac000003ac00000000000000000000000000000000000003a00c0003a00c0003a00c0003a00c0000000000000000000000000000000000052c0c00052c0c00052c0c00052c0c0000000000000000000000000000000000010c0c00010c0c00010c0c00010c0c000000000000000000000000000000000000a4040000a4040000a4040000a404000))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := [0,1,2,3,558]
def b15_P : List Nat := []
noncomputable def b15_D6 : List StD := ([
([c7,c6,c5,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D5 : List StD := ([
([p3,c7,c6,c5,a0,b0],0x1000000000000000),
([p4,c7,c6,c5,a0,b0],0x1000000000000000),
([c7,c6,c5,e5,a0,b0],0x1000000000000000),
([c7,c6,c5,a0,b0,p0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D4 : List StD := ([
([p3,p4,c7,c6,c5],0x10000000000),
([u3,c7,c5,a0,b0],0x10000000000),
([c7,c6,p6,a0,b0],0x10000000000),
([c7,p5,c5,a0,b0],0x10000000000),
([c7,c6,c5,e5,p0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D3 : List StD := ([
([I2,c7,c6,c5],0x1000000),
([c7,c6,p6,e5],0x1000000),
([c7,p5,c5,e5],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D2 : List StD := []
theorem b15_I2 : LevelN true b15_T 2 b15_D2 := by intro s h; cases h
theorem b15_C3x0:lv true b15_T b15_t 2 b15_D2 b15_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I3 : LevelN true b15_T 3 b15_D3 := levelStep b15_B b15_W b15_I2 (chunks 24 b15_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C3x0
  ))
theorem b15_C4x0:lv true b15_T b15_t 3 b15_D3 b15_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := levelStep b15_B b15_W b15_I3 (chunks 24 b15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C4x0
  ))
theorem b15_C5x0:lv true b15_T b15_t 4 b15_D4 b15_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 24 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
theorem b15_C6x0:lv true b15_T b15_t 5 b15_D5 b15_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I6 : LevelN true b15_T 6 b15_D6 := levelStep b15_B b15_W b15_I5 (chunks 24 b15_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C6x0
  ))
theorem b15_L : LowN true b15_R b15_T 7 := lowSearch b15_B b15_I6 (by decide +kernel)
def b16_T : Nat := 0xffa0c000ffa0c000ffa0c000ffa0c000
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b16_B b7_B b7_L (by decide +kernel)
def b16_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa00000000000000000000000000000000000005f20c0005f20c0005f20c0005f20c0000000000000000000000000000000000005a0c00005a0c00005a0c00005a0c000000000000000000000000000000000000120c0000120c0000120c0000120c0000000000000000000000000000000000000a0400000a0400000a0400000a04000))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := [0]
noncomputable def b16_D5 : List StD := ([
([c7,c6,c5,a0,b0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D4 : List StD := []
theorem b16_I4 : LevelN true b16_T 4 b16_D4 := by intro s h; cases h
theorem b16_C5x0:lv true b16_T b16_t 4 b16_D4 b16_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I5 : LevelN true b16_T 5 b16_D5 := levelStep b16_B b16_W b16_I4 (chunks 24 b16_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C5x0
  ))
theorem b16_L : LowN true b16_R b16_T 6 := lowSearch b16_B b16_I5 (by decide +kernel)
def b17_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b17_R : List Nat := [0, 1, 2, 3]
def b17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
def b17_Z : List SliceD := []
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  intro s h; cases h
def b17_C : List (Nat × List (Nat × Nat × Nat)) := []
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := []
noncomputable def b17_D3 : List StD := ([
([c7,c6,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D2 : List StD := []
theorem b17_I2 : LevelN true b17_T 2 b17_D2 := by intro s h; cases h
theorem b17_C3x0:lv true b17_T b17_t 2 b17_D2 b17_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I3 : LevelN true b17_T 3 b17_D3 := levelStep b17_B b17_W b17_I2 (chunks 24 b17_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C3x0
  ))
theorem b17_L : LowN true b17_R b17_T 4 := lowSearch b17_B b17_I3 (by decide +kernel)
def b18_T : Nat := 0xffeca0a0cc000000f000000000000000
def b18_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b18_E : List (Nat × Nat × Nat) := [(0,100,101),(1,88,90),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,26,90)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN false b18_R b18_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 2, 4, 5, 6]) := mkSlice (w:=1) b18_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b18_S1 : SliceN false b18_R b18_T (0xcccccccccccccccccccccccccccccccc,9,[0, 2, 3, 5, 4, 6]) := mkSlice (w:=2) b18_B b11_B b11_L (by decide +kernel)
theorem b18_S2 : SliceN false b18_R b18_T (0xffff0000ffff0000ffff0000ffff0000,10,[0, 2, 1, 3, 6, 5]) := mkSlice (w:=16) b18_B b12_B b12_L (by decide +kernel)
theorem b18_S3 : SliceN false b18_R b18_T (0x22222222222222222222222222222222,6,[3, 4, 2, 6, 5]) := mkSlice (w:=1) b18_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b18_S4 : SliceN false b18_R b18_T (0x50505050505050505050505050505050,6,[1, 6, 3, 5, 4]) := mkSlice (w:=4) b18_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b18_S5 : SliceN false b18_R b18_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,6,[1, 3, 4, 6, 5]) := mkSlice (w:=5) b18_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b18_S6 : SliceN false b18_R b18_T (0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[1, 2, 5, 4, 6]) := mkSlice (w:=9) b18_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b18_S7 : SliceN false b18_R b18_T (0x55550000555500005555000055550000,7,[2, 1, 6, 3, 5]) := mkSlice (w:=16) b18_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b18_S8 : SliceN false b18_R b18_T (0xaaaaaaaa00000000aaaaaaaa00000000,7,[1, 3, 4, 2, 6]) := mkSlice (w:=33) b18_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b18_S9 : SliceN false b18_R b18_T (0x5050505050505050000000000000000,5,[1, 3, 5, 4]) := mkSlice (w:=64) b18_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b18_S10 : SliceN false b18_R b18_T (0xaaaaaaaaaaaaaaaa0000000000000000,7,[1, 3, 2, 4, 5]) := mkSlice (w:=65) b18_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b18_S11 : SliceN false b18_R b18_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,7,[0, 3, 4, 5, 6]) := mkSlice (w:=6) b18_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b18_S12 : SliceN false b18_R b18_T (0xcc00cc00cc00cc00cc00cc00cc00cc00,6,[0, 2, 5, 6, 4]) := mkSlice (w:=10) b18_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b18_S13 : SliceN false b18_R b18_T (0x44440000444400004444000044440000,5,[2, 3, 5, 6]) := mkSlice (w:=18) b18_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b18_S14 : SliceN false b18_R b18_T (0xcccccccc00000000cccccccc00000000,6,[0, 3, 2, 4, 6]) := mkSlice (w:=34) b18_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b18_S15 : SliceN false b18_R b18_T (0xf000f000f000f000f000f000f000f000,6,[0, 1, 6, 4, 5]) := mkSlice (w:=12) b18_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b18_S16 : SliceN false b18_R b18_T (0x5050000050500000505000005050000,5,[1, 3, 5, 6]) := mkSlice (w:=16) b18_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b18_S17 : SliceN false b18_R b18_T (0xf0f00000f0f00000f0f00000f0f00000,7,[0, 1, 6, 3, 5]) := mkSlice (w:=20) b18_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b18_S18 : SliceN false b18_R b18_T (0xf0f0f0f0f0f0f0f00000000000000000,7,[1, 3, 0, 4, 5]) := mkSlice (w:=68) b18_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b18_S19 : SliceN false b18_R b18_T (0x55000000550000005500000055000000,4,[1, 2, 5, 6]) := mkSlice (w:=24) b18_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b18_S20 : SliceN false b18_R b18_T (0x33003300000000003300330000000000,5,[0, 2, 6, 4]) := mkSlice (w:=40) b18_B b7_B (lower_down b7_L) (by decide +kernel)
def b18_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1, 3, 2, 4, 5, 6]),(0xcccccccccccccccccccccccccccccccc,9,[0, 2, 3, 5, 4, 6]),(0xffff0000ffff0000ffff0000ffff0000,10,[0, 2, 1, 3, 6, 5]),(0x22222222222222222222222222222222,6,[3, 4, 2, 6, 5]),(0x50505050505050505050505050505050,6,[1, 6, 3, 5, 4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,6,[1, 3, 4, 6, 5]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,7,[1, 2, 5, 4, 6]),(0x55550000555500005555000055550000,7,[2, 1, 6, 3, 5]),(0xaaaaaaaa00000000aaaaaaaa00000000,7,[1, 3, 4, 2, 6]),(0x5050505050505050000000000000000,5,[1, 3, 5, 4]),(0xaaaaaaaaaaaaaaaa0000000000000000,7,[1, 3, 2, 4, 5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,7,[0, 3, 4, 5, 6]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,6,[0, 2, 5, 6, 4]),(0x44440000444400004444000044440000,5,[2, 3, 5, 6]),(0xcccccccc00000000cccccccc00000000,6,[0, 3, 2, 4, 6]),(0xf000f000f000f000f000f000f000f000,6,[0, 1, 6, 4, 5]),(0x5050000050500000505000005050000,5,[1, 3, 5, 6]),(0xf0f00000f0f00000f0f00000f0f00000,7,[0, 1, 6, 3, 5]),(0xf0f0f0f0f0f0f0f00000000000000000,7,[1, 3, 0, 4, 5]),(0x55000000550000005500000055000000,4,[1, 2, 5, 6]),(0x33003300000000003300330000000000,5,[0, 2, 6, 4])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN false b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,b18_S1,b18_S2,b18_S3,b18_S4,b18_S5,b18_S6,b18_S7,b18_S8,b18_S9,b18_S10,b18_S11,b18_S12,b18_S13,b18_S14,b18_S15,b18_S16,b18_S17,b18_S18,b18_S19,b18_S20,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(20,[]),(8,[]),(20,[(0,0,1)]),(6,[]),(20,[(0,0,2)]),(11,[]),(8,[(0,0,4)]),(3,[]),(18,[]),(10,[]),(16,[]),(0,[]),(1,[]),(2,[]),(7,[]),(2,[(0,0,1)]),(1,[(0,0,3)]),(2,[(0,0,5)]),(1,[(0,0,5)]),(2,[(0,0,4)]),(2,[(0,1,2)]),(0,[(0,0,1)]),(2,[(0,2,3)]),(12,[]),(0,[(0,0,4)]),(2,[(0,2,5)]),(14,[]),(0,[(0,0,5)]),(2,[(0,2,4)]),(0,[(0,1,2)]),(2,[(0,1,3)]),(15,[]),(17,[]),(0,[(0,2,4)]),(1,[(0,1,3)]),(2,[(0,1,5)]),(2,[(0,1,4)]),(0,[(0,1,4)]),(1,[(0,2,3)]),(2,[(0,3,5)]),(2,[(1,3,5)]),(0,[(0,1,5)]),(1,[(0,2,5)]),(2,[(0,3,4)]),(2,[(1,3,4)]),(0,[(0,4,5)]),(1,[(0,3,5)]),(2,[(0,4,5)]),(2,[(1,4,5)]),(4,[]),(13,[]),(5,[]),(12,[(0,0,1)]),(18,[(0,0,1)]),(2,[(0,0,1),(0,2,3)]),(14,[(0,0,2)]),(18,[(0,0,4)]),(2,[(0,0,1),(0,2,5)]),(2,[(0,0,1),(0,2,4)]),(2,[(0,0,1),(0,1,3)]),(2,[(0,0,1),(0,1,5)]),(11,[(0,1,3)]),(7,[(0,3,4)]),(18,[(0,1,4)]),(2,[(0,0,1),(0,3,5)]),(19,[]),(18,[(1,1,4)]),(2,[(0,0,1),(1,3,5)]),(11,[(0,1,4)]),(7,[(0,2,3)]),(2,[(0,0,1),(0,3,4)]),(11,[(0,3,4)]),(7,[(0,2,4)]),(2,[(0,0,1),(0,4,5)]),(8,[(0,0,1)]),(2,[(0,0,5),(0,2,3)]),(11,[(0,0,3)]),(2,[(0,0,5),(0,2,5)]),(2,[(0,0,5),(0,2,4)]),(18,[(0,2,4)]),(17,[(0,0,4)]),(2,[(0,0,5),(0,1,5)]),(8,[(0,3,4)]),(2,[(0,0,5),(0,3,5)]),(8,[(0,1,4)]),(1,[(0,0,3),(0,2,5)]),(2,[(0,0,5),(0,3,4)]),(2,[(0,0,5),(1,3,4)]),(2,[(0,0,5),(0,4,5)]),(10,[(0,0,1)]),(2,[(0,0,4),(0,2,3)]),(10,[(0,0,4)]),(2,[(0,0,4),(0,2,5)]),(2,[(0,0,4),(0,2,4)]),(11,[(0,0,4)]),(10,[(0,2,4)]),(1,[(0,0,5),(0,1,3)]),(2,[(0,0,4),(0,1,5)]),(10,[(0,1,4)]),(2,[(0,0,4),(0,3,5)]),(10,[(1,1,4)]),(2,[(0,0,4),(1,3,5)]),(2,[(0,0,4),(0,3,4)]),(2,[(0,0,4),(0,4,5)]),(2,[(0,1,2),(0,2,4)]),(2,[(0,1,2),(0,3,4)]),(2,[(0,1,2),(0,4,5)]),(2,[(0,2,3),(0,5,6)]),(2,[(0,2,3),(0,4,6)]),(2,[(0,2,3),(0,2,5)]),(2,[(0,2,3),(0,2,4)]),(2,[(0,2,3),(0,1,3)]),(0,[(0,0,1),(0,2,4)]),(2,[(0,2,3),(0,1,5)]),(2,[(0,2,3),(0,1,4)]),(0,[(0,0,1),(0,1,4)]),(2,[(0,2,3),(0,3,5)]),(2,[(0,2,3),(0,3,4)]),(2,[(0,2,3),(0,4,5)]),(2,[(0,2,5),(0,4,6)]),(2,[(0,2,5),(0,2,4)]),(0,[(0,0,4),(0,1,2)]),(2,[(0,2,5),(0,1,3)]),(2,[(0,2,5),(0,1,5)]),(2,[(0,2,5),(0,1,4)]),(2,[(0,2,5),(0,3,4)]),(2,[(0,2,5),(0,4,5)]),(2,[(0,2,4),(0,1,3)]),(2,[(0,2,4),(0,1,5)]),(2,[(0,2,4),(0,3,4)]),(2,[(0,2,4),(0,4,5)]),(0,[(0,0,5),(0,4,5)]),(2,[(0,2,4),(0,1,6)]),(2,[(0,2,4),(0,3,6)]),(6,[(0,0,4)]),(2,[(0,2,4),(1,3,6)]),(18,[(1,0,1)]),(2,[(0,2,4),(0,5,6)]),(2,[(0,2,4),(1,5,6)]),(18,[(1,0,4)]),(0,[(0,0,5),(0,1,4)]),(2,[(0,2,4),(0,3,5)]),(2,[(0,2,4),(1,3,5)]),(2,[(0,1,3),(0,3,5)]),(2,[(0,1,3),(0,3,4)]),(2,[(0,1,3),(0,4,5)]),(1,[(0,1,3),(0,0,6)]),(2,[(0,1,5),(0,3,5)]),(2,[(0,1,5),(0,3,4)]),(2,[(0,1,5),(0,4,5)]),(2,[(0,1,5),(0,0,6)]),(2,[(0,1,5),(1,3,6)]),(1,[(0,1,3),(0,5,6)]),(2,[(0,1,5),(1,4,6)]),(1,[(0,1,3),(0,2,5)]),(2,[(0,1,5),(1,3,4)]),(1,[(0,1,3),(0,3,5)]),(2,[(0,1,4),(0,3,5)]),(2,[(0,1,4),(1,3,5)]),(17,[(0,3,4)]),(0,[(0,1,4),(1,0,6)]),(2,[(0,3,5),(1,2,6)]),(2,[(0,3,5),(0,1,6)]),(0,[(0,1,4),(0,5,6)]),(2,[(0,3,5),(0,4,6)]),(1,[(0,2,3),(0,5,6)]),(2,[(0,3,5),(0,3,4)]),(0,[(0,1,4),(0,1,5)]),(1,[(0,2,3),(0,2,5)]),(2,[(0,3,5),(0,4,5)]),(0,[(0,1,4),(0,4,5)]),(1,[(0,2,3),(0,3,5)]),(2,[(1,3,5),(0,2,6)]),(2,[(1,3,5),(0,1,6)]),(2,[(1,3,5),(0,4,6)]),(0,[(0,1,5),(0,0,6)]),(2,[(0,3,4),(0,2,6)]),(2,[(0,3,4),(0,1,6)]),(0,[(0,1,5),(0,4,6)]),(1,[(0,2,5),(0,3,6)]),(2,[(0,3,4),(0,5,6)]),(2,[(0,3,4),(1,5,6)]),(2,[(0,3,4),(0,4,5)]),(0,[(0,1,5),(0,4,5)]),(1,[(0,2,5),(0,3,5)]),(2,[(1,3,4),(0,2,6)]),(2,[(1,3,4),(0,1,6)]),(2,[(1,3,4),(0,5,6)]),(1,[(0,3,5),(0,0,6)]),(2,[(0,4,5),(0,0,6)]),(2,[(0,4,5),(0,2,6)]),(2,[(0,4,5),(0,1,6)]),(2,[(0,4,5),(0,3,6)]),(1,[(0,3,5),(0,2,6)]),(2,[(0,4,5),(1,3,6)]),(2,[(1,4,5),(0,2,6)]),(2,[(1,4,5),(0,1,6)]),(2,[(1,4,5),(0,3,6)]),(5,[(0,0,3)]),(7,[(0,1,2)]),(2,[(0,0,1),(0,2,3),(0,5,7)]),(2,[(0,0,1),(0,2,3),(0,4,7)]),(5,[(0,0,1)]),(2,[(0,0,1),(0,2,3),(0,2,5)]),(2,[(0,0,1),(0,2,3),(0,2,4)]),(2,[(0,0,1),(0,2,3),(0,1,3)]),(2,[(0,0,1),(0,2,3),(0,1,5)]),(2,[(0,0,1),(0,2,3),(0,3,5)]),(2,[(0,0,1),(0,2,5),(0,4,7)]),(2,[(0,0,1),(0,2,5),(0,2,4)]),(2,[(0,0,1),(0,2,5),(0,1,3)]),(2,[(0,0,1),(0,2,5),(0,1,5)]),(2,[(0,0,1),(0,2,4),(0,1,3)]),(2,[(0,0,1),(0,2,4),(0,1,5)]),(2,[(0,0,1),(0,2,4),(0,4,5)]),(2,[(0,0,1),(0,2,4),(0,3,7)]),(2,[(0,0,1),(0,2,4),(1,3,7)]),(2,[(0,0,1),(0,2,4),(0,5,7)]),(2,[(0,0,1),(0,2,4),(1,5,7)]),(2,[(0,0,1),(0,2,4),(0,3,5)]),(2,[(0,0,1),(0,2,4),(1,3,5)]),(2,[(0,0,1),(0,1,3),(0,3,5)]),(2,[(0,0,1),(0,1,3),(0,3,4)]),(2,[(0,0,1),(0,1,3),(0,4,5)]),(2,[(0,0,1),(0,1,5),(0,3,5)]),(2,[(0,0,1),(0,1,5),(0,3,4)]),(2,[(0,0,1),(0,1,5),(0,4,5)]),(2,[(0,0,1),(0,3,5),(1,2,7)]),(2,[(0,0,1),(0,3,5),(0,1,7)]),(2,[(0,0,1),(0,3,5),(0,4,7)]),(2,[(0,0,1),(0,3,5),(0,3,4)]),(2,[(0,0,1),(0,3,5),(0,4,5)]),(2,[(0,0,1),(1,3,5),(0,2,7)]),(18,[(1,1,4),(0,0,5)]),(18,[(1,1,4),(0,3,5)]),(2,[(0,0,1),(1,3,5),(0,4,7)]),(2,[(0,0,1),(0,3,4),(0,4,5)]),(0,[(0,4,5),(0,0,5)]),(0,[(0,4,5),(0,1,4)]),(0,[(0,4,5),(0,1,5)]),(2,[(0,0,5),(0,2,4),(0,1,5)]),(2,[(0,0,5),(0,2,4),(0,3,4)]),(2,[(0,0,5),(0,2,4),(0,4,5)]),(2,[(0,0,5),(0,1,5),(0,3,4)]),(2,[(0,0,5),(0,1,5),(0,4,5)]),(2,[(0,0,5),(0,3,5),(0,4,7)]),(2,[(0,0,5),(0,3,5),(0,3,4)]),(2,[(0,0,5),(0,3,5),(0,4,5)]),(2,[(0,0,5),(0,3,4),(0,4,5)]),(2,[(0,0,5),(1,3,4),(0,2,7)]),(2,[(0,0,5),(1,3,4),(0,5,7)]),(2,[(0,0,4),(0,2,3),(0,5,7)]),(2,[(0,0,4),(0,2,3),(0,4,7)]),(2,[(0,0,4),(0,2,3),(0,2,5)]),(2,[(0,0,4),(0,2,3),(0,2,4)]),(2,[(0,0,4),(0,2,3),(0,1,5)]),(2,[(0,0,4),(0,2,3),(0,3,5)]),(2,[(0,0,4),(0,2,5),(0,4,7)]),(2,[(0,0,4),(0,2,5),(0,2,4)]),(2,[(0,0,4),(0,2,5),(0,1,5)]),(2,[(0,0,4),(0,2,4),(0,1,5)]),(1,[(0,0,5),(0,2,5)]),(2,[(0,0,4),(0,2,4),(0,3,4)]),(1,[(0,0,5),(0,3,5)]),(2,[(0,0,4),(0,2,4),(0,4,5)]),(2,[(0,0,4),(0,2,4),(0,3,7)]),(2,[(0,0,4),(0,2,4),(1,3,7)]),(2,[(0,0,4),(0,2,4),(0,5,7)]),(2,[(0,0,4),(0,2,4),(1,5,7)]),(2,[(0,0,4),(0,2,4),(0,3,5)]),(2,[(0,0,4),(0,2,4),(1,3,5)]),(13,[(0,0,2)]),(2,[(0,0,4),(0,1,5),(0,3,5)]),(2,[(0,0,4),(0,1,5),(0,3,4)]),(2,[(0,0,4),(0,1,5),(0,4,5)]),(2,[(0,0,4),(0,3,5),(1,2,7)]),(2,[(0,0,4),(0,3,5),(0,4,7)]),(2,[(0,0,4),(0,3,5),(0,3,4)]),(2,[(0,0,4),(0,3,5),(0,4,5)]),(12,[(0,0,3)]),(2,[(0,0,4),(1,3,5),(0,2,7)]),(2,[(0,0,4),(1,3,5),(0,4,7)]),(2,[(0,0,4),(0,3,4),(0,4,5)]),(12,[(0,1,2)]),(2,[(0,2,3),(0,1,5),(0,0,7)]),(2,[(0,2,3),(0,1,5),(1,6,7)]),(2,[(0,2,3),(0,1,5),(0,4,5)]),(2,[(0,2,3),(0,3,5),(0,4,5)]),(2,[(0,2,5),(0,1,5),(0,0,7)]),(2,[(0,2,5),(0,1,5),(0,4,5)]),(2,[(0,2,4),(0,1,5),(1,6,7)]),(2,[(0,2,4),(0,1,5),(0,4,5)]),(2,[(0,2,4),(0,1,5),(0,0,7)]),(2,[(0,2,4),(0,4,5),(0,0,7)]),(2,[(0,2,4),(0,3,6),(1,3,6)]),(18,[(0,0,1),(1,0,1)]),(2,[(0,2,4),(1,3,6),(0,3,4)]),(15,[(0,1,2)]),(18,[(1,0,1),(0,3,5)]),(2,[(0,2,4),(0,5,6),(1,3,7)]),(18,[(0,0,4),(1,1,5)]),(2,[(0,2,4),(1,5,6),(0,1,7)]),(2,[(0,2,4),(1,5,6),(0,3,7)]),(18,[(1,0,4),(0,1,5)]),(18,[(1,0,4),(0,3,5)]),(2,[(0,2,4),(1,5,6),(0,4,5)]),(2,[(0,2,4),(0,1,3),(1,6,7)]),(2,[(0,2,4),(0,1,3),(0,4,5)]),(2,[(0,2,4),(0,1,5),(0,3,4)]),(0,[(0,0,5),(0,1,4),(1,6,7)]),(2,[(0,2,4),(0,3,5),(1,6,7)]),(18,[(0,1,4),(1,0,5)]),(2,[(0,2,4),(0,3,5),(0,4,7)]),(2,[(0,2,4),(0,3,5),(0,3,4)]),(2,[(0,2,4),(0,3,5),(0,4,5)]),(0,[(0,0,5),(0,1,4),(0,4,5)]),(2,[(0,2,4),(1,3,5),(0,6,7)]),(2,[(0,2,4),(1,3,5),(0,1,7)]),(2,[(0,2,4),(1,3,5),(0,4,7)]),(2,[(0,2,4),(0,3,4),(0,4,5)]),(2,[(0,2,4),(0,4,5),(1,6,7)]),(2,[(0,2,4),(0,4,5),(0,1,7)]),(2,[(0,2,4),(0,4,5),(0,3,7)]),(2,[(0,1,3),(0,3,4),(0,4,5)]),(2,[(0,1,5),(0,3,4),(1,6,7)]),(2,[(0,1,5),(0,3,4),(0,4,5)]),(2,[(0,1,5),(0,0,6),(1,4,6)]),(2,[(0,1,5),(0,0,6),(0,3,5)]),(2,[(0,1,5),(0,0,6),(0,3,4)]),(2,[(0,1,5),(0,0,6),(0,4,5)]),(1,[(0,1,3),(0,0,6),(0,3,5)]),(2,[(0,1,5),(1,3,6),(0,4,7)]),(2,[(0,1,5),(1,3,6),(0,4,5)]),(2,[(0,1,5),(1,4,6),(0,2,7)]),(2,[(0,1,5),(1,4,6),(0,3,7)]),(2,[(0,1,5),(1,4,6),(0,4,5)]),(2,[(0,1,5),(0,3,5),(0,4,7)]),(2,[(0,1,5),(0,3,5),(0,3,4)]),(2,[(0,1,5),(0,3,5),(0,4,5)]),(1,[(0,1,3),(0,2,5),(0,3,5)]),(2,[(0,1,5),(1,3,4),(0,2,7)]),(2,[(0,1,5),(1,3,4),(0,5,7)]),(2,[(0,1,5),(0,4,5),(0,0,7)]),(2,[(0,1,5),(0,4,5),(0,2,7)]),(2,[(0,1,5),(0,4,5),(1,6,7)]),(2,[(0,1,5),(0,4,5),(0,3,7)]),(2,[(0,1,5),(0,4,5),(1,3,7)]),(2,[(0,1,4),(1,3,5),(0,2,7)]),(2,[(0,1,4),(1,3,5),(0,4,7)]),(0,[(0,1,4),(1,0,6),(0,2,6)]),(2,[(0,3,5),(1,2,6),(0,1,6)]),(2,[(0,3,5),(1,2,6),(0,4,6)]),(2,[(0,3,5),(1,2,6),(0,3,4)]),(0,[(0,1,4),(1,0,6),(0,3,7)]),(2,[(0,3,5),(1,2,6),(0,4,7)]),(2,[(0,3,5),(1,2,6),(0,4,5)]),(6,[(0,2,4),(1,0,5)]),(2,[(0,3,5),(0,4,6),(1,2,7)]),(2,[(0,3,5),(0,3,4),(0,6,7)]),(6,[(0,2,4)]),(2,[(0,3,5),(0,3,4),(0,4,5)]),(0,[(0,1,4),(0,1,5),(0,4,5)]),(1,[(0,2,3),(0,2,5),(0,3,5)]),(2,[(0,3,5),(0,4,5),(0,0,7)]),(2,[(0,3,5),(0,4,5),(1,3,7)]),(6,[(0,0,3)]),(15,[(0,1,3)]),(8,[(0,2,3)]),(8,[(0,2,4)]),(6,[(0,3,4)]),(8,[(1,2,4)]),(2,[(1,3,5),(0,4,6),(0,0,7)]),(2,[(1,3,5),(0,4,6),(0,2,7)]),(15,[(0,0,2)]),(2,[(1,3,5),(0,4,6),(0,1,7)]),(2,[(0,3,4),(1,5,6),(0,2,7)]),(2,[(0,3,4),(1,5,6),(0,1,7)]),(2,[(0,3,4),(0,4,5),(0,0,7)]),(18,[(0,0,3)]),(18,[(0,3,4)]),(2,[(1,3,4),(0,5,6),(0,0,7)]),(2,[(1,3,4),(0,5,6),(0,1,7)]),(2,[(0,4,5),(0,0,6),(0,2,6)]),(2,[(0,4,5),(0,0,6),(0,3,6)]),(1,[(0,3,5),(1,2,6)]),(2,[(0,4,5),(0,2,6),(1,3,7)]),(2,[(0,4,5),(1,3,6),(0,2,7)]),(2,[(0,4,5),(1,3,6),(0,1,7)]),(8,[(0,0,2)]),(18,[(0,1,3)]),(8,[(0,1,2)]),(14,[(0,1,3)]),(7,[(0,1,2),(0,2,3)]),(7,[(0,1,2),(0,2,4)]),(12,[(0,0,1),(0,1,2)]),(2,[(0,0,1),(0,2,4),(0,1,5),(1,7,8)]),(2,[(0,0,1),(0,2,4),(0,1,5),(0,4,5)]),(2,[(0,0,1),(0,2,4),(0,3,7),(1,3,7)]),(2,[(0,0,1),(0,2,4),(0,5,7),(1,3,8)]),(2,[(0,0,1),(0,2,4),(1,5,7),(0,3,8)]),(2,[(0,0,1),(0,2,4),(1,5,7),(0,4,5)]),(2,[(0,0,1),(0,2,4),(0,1,3),(1,7,8)]),(2,[(0,0,1),(0,2,4),(0,1,3),(0,4,5)]),(2,[(0,0,1),(0,2,4),(0,3,5),(1,7,8)]),(2,[(0,0,1),(0,2,4),(0,3,5),(0,4,5)]),(2,[(0,0,1),(0,2,4),(1,3,5),(0,7,8)]),(2,[(0,0,1),(0,2,4),(1,3,5),(0,4,8)]),(2,[(0,0,1),(0,1,3),(0,3,4),(0,4,5)]),(2,[(0,0,1),(0,1,5),(0,3,4),(1,7,8)]),(2,[(0,0,1),(0,1,5),(0,3,4),(0,4,5)]),(2,[(0,0,1),(0,3,5),(1,2,7),(0,1,7)]),(2,[(0,0,1),(0,3,5),(0,3,4),(0,4,5)]),(2,[(0,0,1),(1,3,5),(0,4,7),(0,2,8)]),(2,[(0,0,5),(0,2,4),(0,1,5),(0,4,5)]),(2,[(0,0,5),(0,1,5),(0,3,4),(0,4,5)]),(2,[(0,0,5),(0,3,5),(0,3,4),(0,4,5)]),(16,[(0,0,3),(0,2,3)]),(1,[(0,0,5),(0,1,3),(0,3,5)]),(2,[(0,0,4),(0,2,4),(0,1,5),(0,4,5)]),(2,[(0,0,4),(0,2,4),(0,3,7),(1,3,7)]),(2,[(0,0,4),(0,2,4),(1,3,7),(0,3,4)]),(10,[(1,0,1),(0,3,5)]),(2,[(0,0,4),(0,2,4),(0,5,7),(1,3,8)]),(2,[(0,0,4),(0,2,4),(1,5,7),(0,3,8)]),(2,[(0,0,4),(0,2,4),(1,5,7),(0,4,5)]),(2,[(0,0,4),(0,2,4),(0,1,5),(0,3,4)]),(2,[(0,0,4),(0,2,4),(0,3,5),(1,7,8)]),(2,[(0,0,4),(0,2,4),(0,3,5),(0,4,8)]),(2,[(0,0,4),(0,2,4),(0,3,5),(0,3,4)]),(2,[(0,0,4),(0,2,4),(0,3,5),(0,4,5)]),(2,[(0,0,4),(0,2,4),(1,3,5),(0,7,8)]),(2,[(0,0,4),(0,2,4),(1,3,5),(0,4,8)]),(2,[(0,0,4),(0,1,5),(0,3,4),(0,4,5)]),(2,[(0,0,4),(0,3,5),(1,2,7),(0,4,8)]),(2,[(0,0,4),(0,3,5),(0,3,4),(0,4,5)]),(2,[(0,0,4),(1,3,5),(0,4,7),(0,2,8)]),(12,[(0,1,2),(0,0,5)]),(2,[(0,2,4),(0,1,5),(1,6,7),(0,4,5)]),(2,[(0,2,4),(0,1,5),(0,0,7),(1,6,7)]),(2,[(0,2,4),(0,1,5),(0,0,7),(0,4,5)]),(1,[(0,1,3),(1,5,6),(0,3,5)]),(1,[(0,1,3),(0,3,5),(0,0,7)]),(2,[(0,2,4),(0,1,5),(0,4,5),(0,0,8)]),(8,[(1,3,4)]),(18,[(0,0,1),(1,0,1),(0,3,6)]),(2,[(0,2,4),(1,3,6),(0,4,7)]),(18,[(0,0,4),(1,1,5),(0,3,6)]),(2,[(0,2,4),(1,5,6),(0,1,7),(0,4,5)]),(2,[(0,2,4),(1,5,6),(0,3,7),(0,4,5)]),(8,[(0,0,4),(0,1,2)]),(2,[(0,2,4),(1,5,6),(0,4,5),(0,0,8)]),(2,[(0,2,4),(0,1,5),(0,3,4),(0,4,5)]),(2,[(0,2,4),(0,1,5),(0,4,5),(1,6,8)]),(2,[(0,2,4),(0,1,5),(0,4,5),(1,7,8)]),(2,[(0,2,4),(0,1,5),(0,4,5),(0,3,8)]),(2,[(0,2,4),(0,3,5),(1,6,7),(0,3,4)]),(0,[(0,0,5),(0,1,4),(1,6,7),(0,3,8)]),(18,[(0,1,4),(1,0,5),(0,3,6)]),(2,[(0,2,4),(0,3,5),(1,6,7),(0,4,5)]),(2,[(0,2,4),(0,3,5),(0,3,4),(0,4,5)]),(2,[(0,2,4),(0,3,5),(0,4,5),(0,0,8)]),(4,[(0,0,1)]),(2,[(0,2,4),(1,3,5),(0,4,7),(0,0,8)]),(2,[(0,2,4),(0,4,5),(0,0,7),(0,3,7)]),(2,[(0,1,5),(0,0,6),(1,4,6),(0,3,8)]),(2,[(0,1,5),(0,0,6),(1,4,6),(0,4,5)]),(2,[(0,1,5),(0,0,6),(0,3,4),(1,6,8)]),(2,[(0,1,5),(0,0,6),(0,3,4),(0,4,5)]),(2,[(0,1,5),(0,0,6),(0,4,5),(1,6,8)]),(15,[(0,0,4)]),(2,[(0,1,5),(1,3,6),(0,4,7),(0,4,5)]),(2,[(0,1,5),(1,4,6),(0,2,7),(0,4,5)]),(2,[(0,1,5),(1,4,6),(0,3,7),(0,4,5)]),(10,[(0,2,4),(0,0,3)]),(9,[(0,0,3)]),(9,[(0,1,3)]),(10,[(0,2,4),(0,1,3)]),(9,[(0,2,3)]),(2,[(0,1,5),(0,3,5),(0,3,4),(0,4,5)]),(2,[(0,1,5),(0,3,4),(1,6,7),(0,4,5)]),(2,[(0,1,5),(0,3,4),(0,4,5),(0,0,8)]),(1,[(0,1,3),(0,3,5),(1,2,7)]),(2,[(0,1,5),(0,4,5),(0,2,7),(1,3,8)]),(2,[(0,1,5),(0,4,5),(1,3,7),(0,2,8)]),(0,[(0,1,4),(1,0,6),(0,2,6),(0,3,7)]),(0,[(0,1,4),(1,0,6),(0,5,6),(0,3,7)]),(0,[(0,1,4),(1,0,6),(0,1,5),(0,3,7)]),(2,[(0,3,5),(1,2,6),(0,3,4),(0,4,5)]),(0,[(0,1,4),(1,0,6),(0,3,7),(0,1,8)]),(2,[(0,3,5),(1,2,6),(0,3,7)]),(0,[(0,1,4),(1,0,6),(0,3,7),(0,4,5)]),(2,[(0,3,5),(1,2,6),(0,4,7),(0,4,5)]),(2,[(0,3,5),(0,3,4),(0,4,5),(0,0,8)]),(2,[(0,3,5),(0,4,5),(1,3,7),(0,2,8)]),(8,[(1,2,4),(0,3,5)]),(15,[(0,0,2),(0,1,2)]),(2,[(1,3,5),(0,4,6),(0,0,7),(0,2,7)]),(1,[(0,3,5),(1,2,6),(0,4,7)]),(18,[(0,0,3),(0,1,3)]),(8,[(0,0,2),(0,1,2)]),(2,[(0,0,1),(0,2,4),(0,1,5),(1,7,8),(0,4,5)]),(2,[(0,0,1),(0,2,4),(1,5,7),(0,3,8),(0,4,5)]),(10,[(0,0,1),(1,0,1),(0,3,6)]),(10,[(0,0,4),(1,1,5),(0,3,6)]),(2,[(0,0,4),(0,2,4),(1,5,7),(0,3,8),(0,4,5)]),(10,[(0,1,4),(1,0,5),(0,3,6)]),(2,[(0,2,4),(0,1,5),(0,0,7),(1,6,7),(0,4,5)]),(1,[(0,1,3),(0,0,6),(1,5,6),(0,3,5)]),(2,[(0,2,4),(1,5,6),(0,3,7),(0,4,5),(0,0,9)]),(2,[(0,2,4),(0,1,5),(0,0,7),(0,4,5),(1,7,9)]),(0,[(0,0,5),(0,1,4),(1,6,7),(0,3,8),(0,1,9)]),(2,[(0,1,5),(0,0,6),(1,4,6),(0,3,8),(0,4,5)]),(8,[(1,3,4),(0,1,5)]),(8,[(1,3,4),(0,2,5)]),(10,[(0,2,4),(0,0,3),(0,1,3)]),(9,[(0,0,3),(0,1,3)]),(10,[(0,2,4),(0,0,3),(0,3,4)]),(9,[(0,0,3),(0,2,3)]),(9,[(0,1,3),(0,2,3)]),(10,[(0,2,4),(0,1,3),(0,3,4)]),(6,[(0,1,2),(0,2,4)]),(1,[(0,1,3),(0,3,5),(1,2,7),(0,4,8)]),(0,[(0,1,4),(1,0,6),(0,1,5),(0,3,7),(0,4,5)])]
def b18_t : Tabs := (b18_C.map (mkCut false b18_Z),[],[(114,93,113,90,87,60),(60,79,47,90,31,101),(90,47,79,60,31,101),(114,93,113,90,87,101),(60,79,47,90,93,101),(90,113,93,114,87,120),(90,116,93,114,87,60),(120,55,113,60,59,114),(60,107,59,101,47,90),(114,47,107,60,55,101),(120,31,93,60,59,90),(114,79,107,90,87,101),(120,55,113,60,59,101),(60,113,59,101,55,120),(90,113,59,114,87,120),(114,59,113,90,87,120),(60,87,55,90,31,114),(120,87,113,90,93,114),(114,93,113,90,87,120),(60,113,93,101,55,120),(60,113,93,101,116,120),(120,79,107,90,93,101),(101,59,107,60,47,114),(60,113,59,101,116,120),(60,107,59,101,47,114),(114,47,107,60,87,101),(90,47,79,60,59,101),(90,47,87,60,31,114),(101,93,107,60,47,120),(90,110,87,60,31,114),(60,107,59,101,110,90),(90,47,87,60,59,114),(90,110,87,60,59,114)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(33,0),(0,22),(56,0),(0,31),(0,59),(0,3),(0,55),(0,27),(50,0),(6,0),(27,0),(0,54),(0,14),(0,35),(0,46)],0xffec80a0cc000000f000000000000000000000000000000000000000000000009feca0a04c000000f00000000000000000000000000000000000000000000000d7c480a0cc000000f00000000000000000000000000000000000000000000000ffc0a0a0cc000000f000000000000000000000000000000000000000000000000000000003800000000000000000000000000000000000000000000000000000000008130000003c0000000000000000000000000000000000000000000000000003400000000000000000000000000000000000000000000000000000000000f98ca0a0c8000000f00000000000000000000000000000000000000000000000ff84a0a0cc000000f000000000000000000000000000000000000000000000000088a0a08c000000700000000000000000000000000000000000000000000000f86ca0a0cc000000f0000000000000000000000000000000000000000000000099eca0a084000000f000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000d7cca0a0cc000000f0000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000feca0a0cc00000000000000000000000000000000000000000000000000000033eca0a00c000000f000000000000000000000000000000000000000000000005f4c20a0cc000000f00000000000000000000000000000000000000000000000134c0020cc000000f000000000000000000000000000000000000000000000000124a0a00c000000f00000000000000000000000000000000000000000000000004c2020cc0000003000000000000000000000000000000000000000000000000024a0a0440000001000000000000000))
theorem b18_W : TabsP false b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,558]
def b18_P : List Nat := [533,528,526,527,99,66,534,32,51,15,525,33,83,532,64,531,62,81,52,63,77,160,24,530,292,235,72,19,157,53,150,67,200,73,29,131,50,140,298,135,538,80,47,70,54,57,478,147,326,312,280,542,458,535,129,361,305,101,59,27,17,294,44,48,374,92,529,94,291,390,34,13,516,536,304,476,234,85,43,183,519,539,537,199,236,137,282,438,189,90,132,175,35,149,170,36,475,506,550,473,394,46,40,148,28,465,336,499,215,227,79,171,184,97,275,325,330,343,372,391,12,23,26,165,167,299,354,233,419,281,369,443,306,545,335,243,162,173,41,379,188,114,124,164,518,470,422,544,540,368,362,331,261,265,315,159,195,198,504,546,449,95,397,439,440,347,223,68,263,102,319,161,373,186,55,58,65,74,87,89,91,93,100,115,125,130,145,39,158,168,190,193,37,496,457,515,547,284,541,543,228,276,469,356,371,214,224,232,237,274,283,293,136,143,345,346,348,349,364,366,375,378,380,384,60,61,71,84,103,104,146,151,45,192,16,18,20,21,31,42,14,548,501,445,447,411,434,507,444,451,488,492,393,396,296,217,301,221,412,251,267,271,433,466,467,481,342,351,352,353,355,493,365,497,360,69,213,225,226,230,231,245,248,88,96,273,277,278,279,311,321,322,327,328,329,332,333,339,156,174,182,386,387,388,196,76,78,82,98,107,113,119,127,128,139,142,152,154,181,191,22,25,38,395,503,556,557,437,421,552,510,512,474,490,554,401,404,405,408,409,410,426,427,272,435,297,453,454,459,461,462,464,468,471,480,483,484,489,500,207,212,219,220,222,229,242,244,246,247,249,256,260,269,270,285,286,287,289,290,295,300,303,309,310,316,317,320,323,324,153,337,338,340,344,358,383,108,109,110,111,116,117,120,121,134,138,141,144,163,178,187,49,551,502,549,509,450,511,517,477,522,553,398,399,400,402,403,406,407,367,413,414,415,416,417,420,423,424,425,428,429,430,431,432,436,448,452,455,456,460,463,472,479,482,485,494,495,201,202,203,204,205,206,208,209,210,211,216,218,241,250,252,253,254,255,257,258,259,262,264,266,268,288,307,308,313,314,334,341,359,363,376,377,381,382,392,56,75,86,106,112,118,123,126,155,166,169,172,177,185,197,505,508,513,514,520,521,523,555,418,441,442,446,486,487,491,498,238,239,240,302,318,350,357,370,385,389,105,122,133,176,179,180,194,30]
noncomputable def b18_D11 : List StD := ([
([c7,c6,c5,a0,b0,c0,c8],0x1003e903e90003e90003e900198019803e90198019801f901f901f901f901f901f9)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D10 : List StD := ([
([c7,c6,d0,a0,b0,c0,c8],0x1001c801c80001c80001c8001bd001c801bd01bd018f0018f018f018f018f),
([d2,c6,c5,a0,b0,c0,c8],0x1003db03db0003db0003db00003db0001a01a01a01a001a),
([e0,c6,c5,a0,b0,c0,c8],0x1003dc03dc0003dc0003dc007d003dc07d07d01a001a01a01a01a),
([c7,d1,c5,a0,b0,c0,c8],0x1004b04b0004b0004b00004b00001d901d901d901d901d9),
([d4,c6,c5,a0,b0,c0,c8],0x1003dd03dd0003dd0003dd0003c03dd03c0001a01a01a01a01a),
([c7,j1,c6,c5,a0,b0,c0,c8],0x1003de03de0003de00000003de000003de00000000001a),
([c7,e3,c6,c5,a0,b0,c0,c8],0x1001fa01fa0001fa0001fa00001fa0198002f001fa00005890589058900589001a),
([c7,d6,c6,c5,a0,b0,c0,c8],0x1001fb01fb0001fb0001fb00001fb0007c001fb000058a0058a058a058a001a),
([c7,d1,c6,c5,a0,b0,c0,c8],0x1004b04b0004b0004b00019804b019800004b000001d901d901d901d901d901a),
([c7,c6,e4,c5,a0,b0,c0,c8],0x1003df03df0003df0000001803df000003df0000000018c901a0),
([c7,c6,d0,c5,a0,b0,c0,c8],0x1001c801c80001c80001c800001c8000001c8001bd00000018f01a0),
([c7,c6,g5,c5,a0,b0,c0,c8],0x10038903890003890003890000389000003890000000001a0),
([c7,c6,c5,d3,a0,b0,c0,c8],0x1001cf01cf0001cf0001cf00001cf0002fc002fc1cf0019802fc058b0058b0058b058b0),
([c7,c6,c5,d5,a0,b0,c0,c8],0x1007f07f0007f0007f00007f000019f07f0019f0003e803e8003e803e803e8),
([c7,c6,c5,a0,i3,b0,c0,c8],0x10001c0001c0001c0000000001c0000000000),
([c7,c6,c5,a0,b0,c9,c0,c8],0x10000188018801880000188000018800005b018805b00001ce01ce01ce01ce01ce),
([c7,c6,c5,a0,b0,c0,w5,c8],0x1000001c000001c0000000001c000000000),
([c7,c6,c5,a0,b0,c0,h9,c8],0x1000029b029b0000029b01800029b002f0002f29b002f0000000),
([c7,c6,c5,a0,b0,c0,c8,l4],0x100001c001c0001801c0000000001c000000000),
([c7,c6,c5,a0,b0,c0,c8,s4],0x100003d9003d900003d90000000002f3d9000000000),
([c7,c6,c5,a0,b0,c0,c8,I3],0x100006bc0000006bc0000000007c6bc000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D9 : List StD := ([
([c7,d1,c5,a0,b0,c9,c0],0x1004c04c0004c0004c00019804c00001bb01bb01bb01bb0),
([c7,c6,c5,a0,b0,c0,f3],0x1001bc00001bc018001bc002f001bc002f000000),
([c7,c6,c5,a0,e9,c0,c8],0x100000029b0180018002f002f002f000000),
([c7,c6,d0,a0,b0,c9,c8],0x1003f03f0003f0003f0003d03f03d03d000000),
([d2,c6,e4,a0,b0,c0,c8],0x1003c903c90003c9001803c900003c900000001f90),
([c7,c6,c5,a0,b0,f2,c8],0x10001c001801c00000001c00000000),
([c7,c6,c5,a0,b0,m8,c8],0x100029d00029d000000029d00000000),
([c7,c6,c5,a0,l5,c0,c8],0x10001c001801c00000001c00000000),
([d9,c6,d0,a0,b0,c0,c8],0x1003d803d80003d80003d800003d806806800000068),
([d2,c6,d0,a0,b0,c0,c8],0x1003ca03ca0003ca0003ca00003ca000018f00018f0),
([e0,c6,d0,a0,b0,c0,c8],0x1004ec04ec0004ec00000004ec007c0000018f0),
([c7,d1,d0,a0,b0,c0,c8],0x1006f06f0006f0006f00006f00000000),
([d4,c6,d0,a0,b0,c0,c8],0x1004ed04ed0004ed00000004ed01ea01ea00004bd004bd),
([c7,c6,c5,a0,l6,c0,c8],0x10000003d900000002f00000000),
([c7,c6,j3,a0,b0,c0,c8],0x1004dc00004dc00000004dc002f000000),
([d9,c6,c5,a0,b0,c0,c8],0x1001a01a0001a0018f01a04d0001a01904d01a0001a001a),
([d2,d1,c5,a0,b0,c0,c8],0x10007b0007b0007b00007b000007b000),
([i0,c6,c5,a0,b0,c0,c8],0x1001a01a0001a0001a0001901a0190001a001a001a),
([c7,c6,c5,g0,b0,c0,c8],0x10001c001801c00000001c00000000),
([y1,c6,c5,a0,b0,c0,c8],0x10001a0001a00000001a00001a0000),
([c7,c6,c5,a0,n9,c0,c8],0x100000000000007c00000000),
([c7,j2,c5,a0,b0,c0,c8],0x10029a000029a0180029a002f0029a002f000000),
([c7,c6,y3,a0,b0,c0,c8],0x10006bb0006bb00000006bb00000000),
([e0,d1,c5,a0,b0,c0,c8],0x1001df01df0001df0001df00001df005a000000),
([e6,c6,c5,a0,b0,c0,c8],0x101ce01a01a0001a00004d0001a01904d00001a01a01a),
([c7,c6,c5,y5,b0,c0,c8],0x10000002be00000002be00000000),
([w7,c6,c5,a0,b0,c0,c8],0x10000001a00000001a00000000),
([s1,c6,c5,a0,b0,c0,c8],0x1001a00001a00000001a004d01a00001a0),
([d4,d1,c5,a0,b0,c0,c8],0x10018c018c00018c000000018c00000000),
([c7,s8,c5,a0,b0,c0,c8],0x10001c0001c00000001c00000000),
([c7,q3,c5,a0,b0,c0,c8],0x10002de0002de00000002de00000000),
([c7,c6,I7,a0,b0,c0,c8],0x10000007ff00000007ff00000000),
([s7,c6,c5,a0,b0,c0,c8],0x10001a001801a00000001a00001a0000),
([y2,c6,c5,a0,b0,c0,c8],0x10001a0001a00000001a00001a0000),
([c7,y4,c5,a0,b0,c0,c8],0x10000004e900000004e900000000),
([I6,c6,c5,a0,b0,c0,c8],0x10000001a00000001a00000000),
([d2,c6,a0,b0,c0,c8,l4],0x100001c001c0001801c00001c00002b02b02b0),
([c7,d1,c6,c5,a0,b0,c9,c0],0x1004c04c0004c0004c0005b05b00000000001bb01bb001bb00),
([c7,c6,c5,d5,a0,b0,c9,c0],0x1001a801a800101a8010101a8007001a80701007fe01a8007fe001e901e901e901e901e901e90),
([c7,c6,d0,c5,a0,b0,c9,c8],0x1003f03f002803f000000000003b03f03b000000000),
([c7,e3,c6,c5,d3,b0,c0,c8],0x1006aa00006aa0291e00296aa00000000000006a9006a9006a900),
([c7,x8,c6,d0,a0,b0,c0,c8],0x10000000000000000000000000000),
([c7,j1,c6,d0,a0,b0,c0,c8],0x10000000000000000000000000000),
([c7,e3,c6,d0,a0,b0,c0,c8],0x10029e029e00029e01e70029e000001bd000000004ef004ef004ef00),
([c7,d6,c6,d0,a0,b0,c0,c8],0x10029f029f00029f01e70029f0000001bd000001bd00000000),
([c7,d1,c6,d0,a0,b0,c0,c8],0x1006f06f0006f0006f00001bd001bd0000000000000),
([c7,I4,c6,c5,a0,b0,c0,c8],0x10000000000000000000000000000),
([c7,x8,c6,c5,a0,b0,c0,c8],0x10000000000000000000000000000),
([c7,x9,d1,c5,a0,b0,c0,c8],0x100000018bc0000000000004b0000000000),
([c7,j1,d1,c5,a0,b0,c0,c8],0x100000018ba0000000000000000000000),
([e0,j1,c6,c5,a0,b0,c0,c8],0x10000000000000000000000000000),
([c7,x9,c6,c5,a0,b0,c0,c8],0x10000000000000000000000000000),
([d4,j1,c6,c5,a0,b0,c0,c8],0x10000000000000000000000000000),
([c7,e3,d6,c5,a0,b0,c0,c8],0x10069f000069f030069f0000000000000000000),
([d2,e3,c6,c5,a0,b0,c0,c8],0x1002df02df03002df0002df00002df0003e003e2df0000195d0190190190002b3e),
([c7,s6,c6,c5,a0,b0,c0,c8],0x10069d000069d01b002969d0000000000000000000),
([c7,f8,d1,c5,a0,b0,c0,c8],0x1006ad00006ad05d005d6ad0000000004b0000000000),
([c7,e3,d1,c5,a0,b0,c0,c8],0x1006a800006a805d006a80000000004b0000000000),
([e0,e3,c6,c5,a0,b0,c0,c8],0x1004ea04ea0004ea02d1e00194ea000007d0000004d007ea19001900197ea00),
([c7,f8,c6,c5,a0,b0,c0,c8],0x10069e000069e05d004ac69e0000000000000000000),
([d4,e3,c6,c5,a0,b0,c0,c8],0x10102ed02ed03002ed05d01e02ed0303c002ed03c03c01ba00192ed005d0001901901901ba1903c01ba),
([d2,d6,c6,c5,a0,b0,c0,c8],0x1002e802e803002e80002e800002e80007e900192e80000195e0190190190002b7e9),
([d2,d1,c6,c5,a0,b0,c0,c8],0x10007b0007b0007b00007b00000197b0000001900002b3),
([c7,g6,d1,c5,a0,b0,c0,c8],0x1006ae00006ae05e005e6ae0000000004b0000000000),
([c7,d6,d1,c5,a0,b0,c0,c8],0x1006ac00006ac05e006ac0000000004b0000000000),
([e0,d6,c6,c5,a0,b0,c0,c8],0x1004eb04eb0004eb02d1e002d4eb000000000004d00000000),
([c7,g6,c6,c5,a0,b0,c0,c8],0x1006ab00006ab05e003b6ab0000000000000000000),
([d4,d6,c6,c5,a0,b0,c0,c8],0x10102ee02ee03002ee05e01e02ee0303c002ee003c018a00192ee005e00019019019018a1903c018a),
([c7,j2,c6,c5,a0,b0,c0,c8],0x10029a000029a03001829a002f002f002f0000000000000),
([e0,d1,c6,c5,a0,b0,c0,c8],0x1001df01df0001df0002d00007d007d000004d00000000),
([d4,d1,c6,c5,a0,b0,c0,c8],0x10018c018c00018c0000003c018c03c00001918c0000000000),
([c7,q3,c6,c5,a0,b0,c0,c8],0x10000002de00000002f000000000000000),
([c7,y4,c6,c5,a0,b0,c0,c8],0x10000004e900000007c000000000000000),
([c7,c6,g8,d0,a0,b0,c0,c8],0x10000000000000000000001bd0000000),
([c7,c6,e4,d0,a0,b0,c0,c8],0x10000000000000000000000000000),
([c7,c6,e4,c5,d5,b0,c0,c8],0x10002fb0018b02fb00000000000302fb03000000000),
([c7,c6,g8,c5,a0,b0,c0,c8],0x10000000000000000000000000000),
([c7,c6,e4,g5,a0,b0,c0,c8],0x1000001820000000000003003000000000),
([d2,c6,e4,c5,a0,b0,c0,c8],0x1000001800000000000000000000000),
([c7,c6,y0,c5,a0,b0,c0,c8],0x10000040000000000003003000000000),
([e0,c6,e4,c5,a0,b0,c0,c8],0x10000000000000000000007d0000000),
([c7,d1,e4,c5,a0,b0,c0,c8],0x10004fa0004fa00000004b000004fa0000000000),
([d4,c6,e4,c5,a0,b0,c0,c8],0x10000020000000000003003003c0000000),
([c7,c6,i4,d0,a0,b0,c0,c8],0x1000001d0000000000001e001e68e000000000),
([c7,c6,d0,g5,a0,b0,c0,c8],0x1000001d0000000000001e001e000000000),
([d9,c6,d0,c5,a0,b0,c0,c8],0x1000004000000000000400406802d0000000),
([d2,c6,d0,c5,a0,b0,c0,c8],0x1000004000000000000000000000018f0),
([c7,c6,i4,c5,a0,b0,c0,c8],0x1000001d0000000000001e003b1e000000001a0),
([e0,c6,d0,c5,a0,b0,c0,c8],0x1000000000000000000007c07d0000018f018f0),
([c7,d1,d0,c5,a0,b0,c0,c8],0x10006f0006f00000004b000006f0000000000),
([d4,c6,d0,c5,a0,b0,c0,c8],0x1000000000000000001e001e2ca003c0000001a0),
([c7,c6,j3,c5,a0,b0,c0,c8],0x1000000000000000000002f00000001a0),
([e0,c6,g5,c5,a0,b0,c0,c8],0x1000001d0000000000001e002d1e007d0000001a0),
([c7,c6,c5,d3,a0,b0,c9,c8],0x1001bf01bf020201bf020201bf001f01f01bf020207fc07fc01bf0001f01e801e801e801e801e801e80),
([c7,c6,c5,d3,d5,b0,c0,c8],0x10101fd01fd00201fd02001fd0201f0701fd020207fb001fd07fb001f02fe02fe02fe02fe02fe02fe0),
([c7,c6,d0,d3,a0,b0,c0,c8],0x1001d801d80001d80001d8007001d800000001bd00000000),
([c7,c6,c5,f4,a0,b0,c0,c8],0x102801fc01fc01b001fc0001fc001f0401fc01b01b07fa001fc007fa01f02a802a802a802a802a802a802a8),
([d2,c6,c5,d3,a0,b0,c0,c8],0x1002e902e902002e904002e9001f0402e901804029002c2e90002902c1f02c02c02c02b2c0029),
([e0,c6,c5,d3,a0,b0,c0,c8],0x1003cc03cc0003cc0003cc004002c3cc00000007d00000000),
([c7,d1,c5,d3,a0,b0,c0,c8],0x1004fc00004fc0004fc001f001f4fc0000000006af006af0006af0),
([d4,c6,c5,d3,a0,b0,c0,c8],0x10102ef02ef02002ef02002ef001f002ef020205002c2ef003c01f002c02c02c02c02c505),
([c7,c6,c5,s0,a0,b0,c0,c8],0x10000001c0001c0000000000000000000),
([c7,c6,d0,d5,a0,b0,c0,c8],0x10101be01be0001be00101be00001be0070001be007f907f90001be0019e0019e),
([d2,c6,c5,d5,a0,b0,c0,c8],0x10003cb00203cb001b18b03cb00003cb0000305c3cb03030001b05c002b1b004ac),
([e0,c6,c5,d5,a0,b0,c0,c8],0x10102eb02eb0002eb001b02eb00002eb005a0007eb2eb007d7eb05a0005c0019e0019e),
([c7,d1,c5,d5,a0,b0,c0,c8],0x10002fa0002fa001b02fa0000000002fa00198300000000),
([d4,c6,c5,d5,a0,b0,c0,c8],0x1003cd03cd00203cd0018b03cd00000000305c3cd03033c00000000),
([c7,c6,c5,g0,a0,b0,c0,c8],0x10001c001801c001801c0000000001c0000000000),
([c7,c6,c5,y5,a0,b0,c0,c8],0x10000002be0002be0000000000000000000),
([d2,c6,c5,a0,q2,b0,c0,c8],0x1001a01a0001a0001a0018001a01f900001a0001801a01a01a00001a),
([c7,c5,d3,a0,j4,b0,c0,c8],0x100299000029900029900002990002002929900002dc002dc0002dc0292dc),
([c7,d1,c5,a0,j9,b0,c0,c8],0x1003ad00198003ad0003ad001ae003ad000000000580058000580),
([c7,c6,c5,a0,q0,b0,c0,c8],0x10001c0001c0001c00000000000000001a000),
([c7,c6,d0,a0,j8,b0,c0,c8],0x1004fd04fd0004fd0004fd0000000000000000000),
([c7,c6,d0,a0,i3,b0,c0,c8],0x10001c0001c0001c0000000000000000000),
([e0,c6,c5,a0,i3,b0,c0,c8],0x1002a02a05a002a0002a00000000000004d0001a004d0),
([c7,c6,d0,a0,b0,c9,c0,c8],0x100003f03f03f01002803f0003803f00007c03f007c0000000),
([d2,c6,c5,a0,b0,c9,c0,c8],0x100002ea02ea02ea0002802ea00002ea00003b04a2ea03b00002b1a3804a0003b),
([e6,c6,c5,a0,b0,c9,c0,c8],0x100002ff02ff02ff01010102ff0005a02ff05a010101b9101b92ff0101b900004a01001b9),
([e0,c6,c5,a0,b0,c9,c0,c8],0x100002ec02ec02ec01002802ec0005a02ec00007c04a2ec007c01ce001ce0000),
([c7,d1,c5,a0,b0,c9,c0,c8],0x100004c04c04c0002804c00000000198104c000000000),
([d4,c6,c5,a0,b0,c9,c0,c8],0x100003ce03ce03ce0010103ce00000001013c04a3ce010001ce01ce0000),
([c7,c6,c5,a0,b0,f2,c0,c8],0x1000001c01c001840401c0000000001c000001a0000),
([c7,c6,c5,a0,b0,m8,c0,c8],0x10000029d029d000029d000000000000001a0000),
([d2,c6,c5,a0,b0,c0,s5,c8],0x100001a01a001b0001a02b01f9001a000001a004d01a0000001a),
([c7,d1,c5,a0,b0,c0,k0,c8],0x101980004fb04fb000004fb04e0004fb00000000000000),
([c7,c6,c5,a0,b0,c0,f3,c8],0x100001bc01bc000001bc0184803001bc002f02f002f1bc002f001a00000),
([d2,c6,c5,a0,b0,c0,h9,c8],0x100002d802d8000002d80180002d8003e0003e2d8003e064801a0060003e),
([c7,d1,c5,a0,b0,c0,h9,c8],0x100003ae03ae000003ae048000483ae00000000000000),
([d4,c6,c5,a0,b0,c0,h9,c8],0x100002da02da000002da0480002da007a00062da0048001a006007a607a),
([c7,c6,d0,a0,b0,c0,c8,n8],0x100004fe004fe000704fe00000000704fe0700000000),
([c7,c6,d0,a0,b0,c0,c8,l4],0x100001c001c000401c0000000001c000000000),
([e0,c6,c5,a0,b0,c0,c8,l4],0x100002a002a000402a000000002d02a02d001a000000),
([c7,c6,d0,a0,b0,c0,c8,s4],0x100004db004db00004db000000000000000000),
([e0,c6,c5,a0,b0,c0,c8,s4],0x100004bc004bc00004bc0000000000001a000000),
([c7,e3,c6,e4,c5,a0,b0,c0,c8],0x100003007ed0300003001fa7ed000000000000000030000000),
([c7,d6,c6,e4,c5,a0,b0,c0,c8],0x100003007ef0300003001fb7ef0000000000000018003000018bb01900),
([c7,d1,c6,e4,c5,a0,b0,c0,c8],0x10000004fa00000004b0000000000000018000000000),
([c7,e3,c6,d0,c5,a0,b0,c0,c8],0x100029e00029e01e0029e001ba1e001fa29e000000000000002f4001e00004ef0400),
([c7,d6,c6,d0,c5,a0,b0,c0,c8],0x100029f00029f01e0029f0018a1e001fb29f00000000000000001e00000400),
([c7,d1,c6,d0,c5,a0,b0,c0,c8],0x10006f0006f00000004b00000000000000000000000),
([c7,e3,c6,g5,c5,a0,b0,c0,c8],0x1002f80001e02f8001e02f803001e02f803005d0302f800005d01d1b02f80002f005d01e0000195d00),
([c7,d6,c6,g5,c5,a0,b0,c0,c8],0x1002f900002f9001e02f903001e02f903005e002f9030005e002f90181b007c005e01e0000195e00),
([c7,c6,g8,c5,d3,a0,b0,c0,c8],0x1020002006b904006b90020000054001cf6b900000000002fc40200000402c0),
([c7,c6,e4,c5,d3,a0,b0,c0,c8],0x1020002006b801b006b8002000004001cf6b8000000000002000001800),
([c7,c6,d0,c5,d3,a0,b0,c0,c8],0x10001d807001d804001d8004001d80005001cf1d800000000000000004040),
([c7,c6,g5,c5,d3,a0,b0,c0,c8],0x101f02fd001f01d02fd01f002fd005002fd02020002fd0404001f002fd01e02002fc01f000001f02c1f0),
([c7,j1,c6,c5,d5,a0,b0,c0,c8],0x10000007ec0007ec0000000000000007f004ac0000000000),
([c7,f8,c6,c5,d5,a0,b0,c0,c8],0x10000007fd0007fd000003030000019f00007f000003000018bd0300),
([c7,e3,c6,c5,d5,a0,b0,c0,c8],0x10000007ee0001fa7ee000003030000019f00007f00000300000300),
([c7,d6,c6,c5,d5,a0,b0,c0,c8],0x10000007f80001fb7f8000003030000000007f007c300030000190300),
([c7,d1,c6,c5,d5,a0,b0,c0,c8],0x10000002fa0004b2fa00000000019f0019f00007f000000000000),
([c7,c6,y0,c5,d5,a0,b0,c0,c8],0x1010000206ba0018b06ba0000000007f0000006ba0030019f00000000),
([c7,c6,e4,c5,d5,a0,b0,c0,c8],0x1070000202fb001b02fb0000000007f0000002fb0300019f00000000),
([c7,c6,d0,c5,d5,a0,b0,c0,c8],0x107001be00701be00401be0000000007f001b00001be000019f00000000),
([c7,c6,c5,f4,d3,a0,b0,c0,c8],0x1020002001fc0001fc00001cf1fc00000004040000002fc400200002a802c040),
([c7,c6,c5,f4,d5,a0,b0,c0,c8],0x1010000204ff0004ff00004ff00001001b01b001b004ff0018bf019f1b001b01b00019e18be001b0),
([c7,c6,c5,d3,d5,a0,b0,c0,c8],0x102000001fd0001fd001b001fd001b0000204000000019f00200000020),
([c7,c6,d0,c5,a0,j8,b0,c0,c8],0x1000000000000000000000000000000000000),
([c7,j1,c6,c5,a0,b0,c9,c0,c8],0x100004ee04ee04ee00004ee000000000000003b018800000000000),
([c7,e3,c6,c5,a0,b0,c9,c0,c8],0x100004f804f804f800004f80001e00000005b00002f101880000100100000),
([c7,g6,c6,c5,a0,b0,c9,c0,c8],0x100005880588058800005880003b6e000005b00000001880000100100000),
([c7,d6,c6,c5,a0,b0,c9,c0,c8],0x100004f904f904f900004f90001e000005b00000001880000100100000),
([c7,d1,c6,c5,a0,b0,c9,c0,c8],0x100004c04c04c00004c000000005b05b000000188000000100000),
([c7,c6,e4,c5,a0,b0,c9,c0,c8],0x100003cf03cf03cf070201b03cf00000000183801880000003cf0005b00000000),
([c7,c6,i4,c5,a0,b0,c9,c0,c8],0x100003da03da03da0001b6e03da000000000188000003b6e03da0005b00000000),
([c7,c6,d0,c5,a0,b0,c9,c0,c8],0x100003f03f03f0700403f0000000001880000003f0005b00000000),
([c7,c6,c5,f4,a0,b0,c9,c0,c8],0x100003880388038801020038800003880002801b0000280018c80388005b2800280280280000280),
([c7,c6,c5,d3,a0,b0,c9,c0,c8],0x100001bf01bf01bf010001bf028002801bf0000290000000005b00100100000),
([c7,c6,c5,d5,a0,b0,c9,c0,c8],0x100001a801a801a800101b01a8002801b2801a80001000000019f01a8005b00010100000),
([c7,c6,g5,c5,a0,b0,c0,h9,c8],0x101d480002bc02bc1d00001d02bc07a01d01d02bc018001d01d02bc018004803002bc0002f04801d01d0001801d480),
([c7,c6,c5,d5,a0,b0,c0,I5,c8],0x1000004dd000004dd00004dd00000018b018b0000000018b0000019e018b0),
([c7,c6,c5,a0,b0,c9,c0,i5,c8],0x100000002bd02bd02bd02bd000002bd0000186e0000000000100010000),
([c7,c6,c5,d3,a0,b0,c0,c8,l4],0x10040502e000180501802e0405002e0005040000505002e029029005050400005290)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D8 : List StD := ([
([c7,d1,d0,a0,b0,c9],0x103900390039000390000000),
([d2,c6,a0,b0,f2,c8],0x10001c001801c0001c0002b02b02b0),
([d2,c6,a0,l5,c0,c8],0x10001c001801c0001c0002b02b02b0),
([d2,c6,g0,b0,c0,c8],0x10001c001801c0001c0002b02b02b0),
([c7,d1,c6,d0,a0,b0,c9],0x103900390039003d03d003d00000000000),
([c7,d1,d0,c5,a0,b0,c9],0x103902803900000000039000000000),
([c7,c6,c5,d3,d5,b0,c9],0x107801078020780201f078020207db07807db001f02af02af02af02af04ab2af04ab),
([c7,d1,c5,d3,a0,b0,c9],0x102bb002bb002bb001f2ad02bb0000000068906890006890),
([c7,c6,d0,d5,a0,b0,c9],0x106901069010690070690070699069006990699019e0690019e0019e),
([d4,d1,c5,d5,a0,b0,c0],0x102d9002d901b02d900000002d9003c30000000),
([c7,d1,d0,a0,b0,c9,c0],0x10039039000390038039000000000000),
([d2,d1,c5,a0,b0,c9,c0],0x1001dd01dd002801dd0001dd00001dd00003801dd0001ab),
([e6,d1,c5,a0,b0,c9,c0],0x1007e07e002807e005a07e000107e005a0007e0001),
([e0,d1,c5,a0,b0,c9,c0],0x1002980298000298005a0298000000001bb0000),
([d4,d1,c5,a0,b0,c9,c0],0x1002ba02ba002802ba0000003c102ba0001bb01bb0000),
([c7,d1,c5,a0,b0,c9,k0],0x10028d028d00028d004e1aa028d000000000000),
([d2,c6,c5,a0,b0,c0,f3],0x1001ad00001ad018001ad003e001ad003e03001ad0003e),
([c7,j5,c5,a0,b0,c0,f3],0x1002dd00002dd03002dd000000000000),
([o6,c6,c5,a0,b0,c0,f3],0x1001ef00001ef03001ef006b001ef006b0001ef00618906b),
([c7,d1,c5,a0,b0,c0,f3],0x1002db00002db03002db000000000000),
([d4,c6,c5,a0,b0,c0,f3],0x1001af00001af03001af006b001af006b0001af007a607a),
([c7,c5,d3,a0,f5,c0,c8],0x10020000000299002002920001ff001ff001ff0291ff),
([c7,d1,c5,a0,g9,c0,c8],0x1001fe00003ad04f1fe0019a4f000000058005800580),
([c7,d1,c5,a0,i7,c0,c8],0x1005900000790019a79000000000000),
([c7,c6,c5,q4,n9,c0,c8],0x101f802be02be018e01f80018e01f8018e018e018e007e807e8018e018e01f801f801f8018e01f8),
([c7,t0,c5,a0,e9,c0,c8],0x10059000029a01e6de001e00000003bc003bc0063bc0),
([d2,c6,c5,a0,e9,c0,c8],0x1003a00002d80180018003e003e003e063a0060003e),
([c7,d1,c5,a0,e9,c0,c8],0x1005900003ae03a001ab000000000000),
([d4,c6,c5,a0,e9,c0,c8],0x1003a5900002da03a001e006b006b006b0006003a606b),
([d9,c6,d0,a0,b0,c9,c8],0x1001ed01ed002801ed0000002b801ed02b80000000),
([d2,c6,d0,a0,b0,c9,c8],0x1001de01de002801de0000003b01de03b0000000),
([e6,c6,d0,a0,b0,c9,c8],0x1001ee01ee00101ee000000101ee010000000),
([e0,c6,d0,a0,b0,c9,c8],0x1004ba04ba002804ba0000007c07c4ba00000000),
([c7,d1,d0,a0,b0,c9,c8],0x100390390028039000000103900000000),
([d4,c6,d0,a0,b0,c9,c8],0x1001eb01eb00101eb000000101eb010000000),
([d9,c6,g8,a0,b0,c0,c8],0x1000000000000000000000),
([d2,c6,g8,a0,b0,c0,c8],0x1000000000000000000000),
([d2,c6,e4,d5,b0,c0,c8],0x10002cf0018b02cf000000302cf030000000),
([d9,c6,e4,a0,b0,c0,c8],0x1000000000000000000000),
([d2,d1,e4,a0,b0,c0,c8],0x10004ad0004ad00000004ad00000000),
([i0,c6,e4,a0,b0,c0,c8],0x10000062000000030030000000),
([c7,c6,d0,a0,b0,f2,c8],0x10001c00401c00000001c00000000),
([z4,c6,c5,a0,b0,f2,c8],0x10002a00402a0000002d02a02d0000000),
([e0,c6,c5,a0,b0,f2,c8],0x10002a00402a0000002d02a02d0000000),
([c7,c6,z3,a0,b0,m8,c8],0x10007df0007df000000000000000),
([c7,c6,d0,a0,b0,m8,c8],0x100049b00049b000000000000000),
([K7,c6,c5,a0,b0,m8,c8],0x10007de0007de000000000000000),
([e0,c6,c5,a0,b0,m8,c8],0x100048c00048c000000000000000),
([c7,d1,c5,k2,b0,c0,c8],0x1005fe00005fe019b005fe000000000000),
([c7,c6,d0,a0,f9,c0,c8],0x100038007038398000000706c070000000),
([c7,c6,d0,a0,l5,c0,c8],0x10001c00401c00000001c00000000),
([e0,c6,c5,a0,l5,c0,c8],0x10002a00402a0000002d02a02d0000000),
([c7,c6,d0,a0,l6,c0,c8],0x10000004db000000000000000),
([c7,K6,c5,a0,l6,c0,c8],0x1002de00002de029c0029c000000029c003bc003bc29c0),
([d9,d1,d0,a0,b0,c0,c8],0x10003ac0003ac00000003ac00000000),
([k1,c6,d0,a0,b0,c0,c8],0x1000001d00000001e001e5b80000000),
([d2,d1,d0,a0,b0,c0,c8],0x100039e00039e000000039e00000000),
([i0,c6,d0,a0,b0,c0,c8],0x1000001d00000001e002ca1e0000000),
([c7,c6,d0,k3,b0,c0,c8],0x100028f007028f0000007028f070000000),
([c7,c6,d0,g0,b0,c0,c8],0x10001c00401c00000001c00000000),
([J6,c6,d0,a0,b0,c0,c8],0x1000000000000000000000),
([y1,c6,d0,a0,b0,c0,c8],0x1000000000000000000000),
([c7,c6,z3,a0,b0,c0,c8],0x1000000000000000000000),
([e0,d1,d0,a0,b0,c0,c8],0x10007ae0007ae000000000000000),
([e6,c6,d0,a0,b0,c0,c8],0x1000000000000000000000),
([d4,d1,d0,a0,b0,c0,c8],0x1002b902b90002b900000002b900000000),
([c7,z2,d0,a0,b0,c0,c8],0x10007d80007d8000000000000000),
([c7,s8,d0,a0,b0,c0,c8],0x10001c0001c000000000000000),
([c7,q3,d0,a0,b0,c0,c8],0x10007d90007d9000000000000000),
([J7,c6,d0,a0,b0,c0,c8],0x1000004000000040040000000),
([s7,c6,d0,a0,b0,c0,c8],0x10000040000000000000000),
([y2,c6,d0,a0,b0,c0,c8],0x1000000000000000000000),
([e0,c6,c5,a0,l6,c0,c8],0x10000004bc000000000000000),
([c7,d1,y9,a0,b0,c0,c8],0x100000018ab000000000000000),
([c7,t9,c5,a0,n9,c0,c8],0x1004e90000029c0029c000000029c0018b90029c0),
([J9,c6,j3,a0,b0,c0,c8],0x1000000000000000000000),
([d2,c6,j3,a0,b0,c0,c8],0x1000000000000000000000),
([c7,d1,j3,a0,b0,c0,c8],0x100000018ac000000000000000),
([d4,c6,j3,a0,b0,c0,c8],0x1000000000000000000000),
([d2,j2,c5,a0,b0,c0,c8],0x100288000028801800288003e00288003e0619d002880003e),
([d9,d1,c5,a0,b0,c0,c8],0x10004900049000000049005a000000),
([e0,c6,c5,g0,b0,c0,c8],0x10002a00402a0000002d02a02d0000000),
([c7,j5,c5,a0,b0,c0,c8],0x10068a000068a019d004f68a000000000000),
([d4,j2,c5,a0,b0,c0,c8],0x10028a000028a019d0028a006b0028a006b00028a0019d606b),
([e0,c6,y3,a0,b0,c0,c8],0x1000000000000000000000),
([e6,d1,c5,a0,b0,c0,c8],0x1018a80490490004900000004900000000),
([e0,s8,c5,a0,b0,c0,c8],0x10002a0002a000000000000000),
([e0,q3,c5,a0,b0,c0,c8],0x10007af0007af000000000000000),
([J3,d1,c5,a0,b0,c0,c8],0x100000049000000000000000),
([s1,d1,c5,a0,b0,c0,c8],0x100000049000000000000000),
([d9,J4,d0,a0,b0,c0,c8],0x100000400000006800680000000),
([d2,c6,g0,a0,b0,c0,c8],0x10001c001801c001801c00001c00002b02b02b02b0),
([c7,d1,c5,i6,b0,c0,c8],0x1005fd00005fd04f489004f5fd000000000000),
([c7,f8,c5,j9,b0,c0,c8],0x1005fc00005fc03ff005fc000000000000),
([c7,c5,a0,o0,b0,c0,c8],0x1004ca00004ca0004ca006a004ca00068800688000688),
([c7,c6,d0,a0,b0,c9,n8],0x1001db01db002828e01db0000002ac01db070000000),
([d2,c6,a0,b0,f2,c0,c8],0x1000001c01c001840401c00001c0002b02b02b02b0),
([d9,c6,a0,b0,c0,c8,n8],0x100004cd004cd000704cd000704cd07000000),
([d9,c6,a0,b0,c0,c8,l4],0x100002a002a000402a0002d02a02d000000),
([c7,d1,c6,d0,c5,a0,b0,c9],0x100039000000003d03d0000000000000000),
([c7,c6,d0,c5,d5,a0,b0,c9],0x10006900690000000000006900000000000),
([c7,c6,c5,d3,d5,a0,b0,c9],0x10020780078000780000020000000001004ab00020),
([d4,d1,c6,c5,d5,a0,b0,c0],0x10002d9002d900000007bf003c7bf00000000000000),
([d2,d1,c6,c5,a0,b0,c9,c0],0x1001dd00001dd0001dd0003b03b000000000000003b0),
([e6,d1,c6,c5,a0,b0,c9,c0],0x1007e07e0007e005a00001b901b9001b90000000000001b90),
([d4,d1,c6,c5,a0,b0,c9,c0],0x1002ba02ba0002ba0000007c807c8000000000000000),
([c7,c6,e4,c5,d5,b0,c9,c0],0x10068d000068d00000000000068d0000000000),
([c7,d1,e4,c5,a0,b0,c9,c0],0x1007cd00007cd0000003804c000000000000000),
([c7,d1,i4,c5,a0,b0,c9,c0],0x1004cc04cc02ad01b04cc00000004c0001aa038f04cc0005b0000000),
([c7,d1,d0,c5,a0,b0,c9,c0],0x1003900003900000004c000000000000000),
([c7,c6,c5,d3,d5,b0,c9,c0],0x100780020078000780070000000000019e01000070),
([c7,d1,c5,f4,a0,b0,c9,c0],0x10068c000068c0004c68c002801b000000005b28000280000280),
([c7,c6,d0,d5,a0,b0,c9,c0],0x100690000690100690000007000000001000070),
([d2,c6,c5,d5,a0,b0,c9,c0],0x1003a9007003a90003a9007003a90700003a900007000000),
([e6,c6,c5,d5,a0,b0,c9,c0],0x1003be03be01003be00103be00100000003be00000001000),
([e0,c6,c5,d5,a0,b0,c9,c0],0x1005ea00005ea0005ea000000000000001e9000070),
([c7,d1,c5,d5,a0,b0,c9,c0],0x10068b000068b0004c68b00000000000000100000),
([d4,c6,c5,d5,a0,b0,c9,c0],0x1003ab03ab01003ab0003ab00100000003ab00001e901e900000),
([c7,d1,c5,a0,b0,c9,c0,l7],0x100004cb04cb04cb00004cb00038f00000000010010000),
([c7,c6,K1,c5,a0,b0,c0,f3],0x1003bd0001d03bd01801d03bd018001d03bd018003003bd0002f0301d00018030),
([c7,c6,g5,c5,a0,b0,c0,f3],0x1003ba0001d03ba01801d03ba01801d01d03ba018003003ba0002f0301d0001801d480),
([c7,c6,z5,c5,a0,e9,c0,c8],0x1002c80002ae04dc01e02ae018003a302ae0018001ab001e0002f01e02ae000186060),
([c7,c6,g5,c5,a0,e9,c0,c8],0x1001e0001d02bc01801d01e018001d03a3018003a001e0002f03a01d0001801d3a0),
([c7,c6,c5,d5,a0,K5,c0,c8],0x100000038d0004dd0000018b018b000000018b000019e018b0),
([c7,e3,c6,c5,d3,b0,c9,c8],0x1007cb00007cb0000000000010000010100019a00),
([c7,e3,c6,d0,a0,b0,c9,c8],0x1005f905f90005f90700000003d00038e103f0010010100000),
([c7,g6,c6,d0,a0,b0,c9,c8],0x10069a069a00069a02ac0400003d0003d0003f000010100000),
([c7,d6,c6,d0,a0,b0,c9,c8],0x1005fb05fb0005fb07000003d0003d0003f000010100000),
([c7,d1,c6,d0,a0,b0,c9,c8],0x10039039000390000003d03d000003f0000000000),
([d2,e3,c6,e4,a0,b0,c0,c8],0x1000030079f01ba0079f000000000000030000002b),
([d2,d6,c6,e4,a0,b0,c0,c8],0x100003007ab018a007ab00000000000180030000002b),
([d2,d1,c6,e4,a0,b0,c0,c8],0x10000004ad000000000000001800000000),
([d2,e3,c6,c5,d3,b0,c0,c8],0x1019a000007a8029007a800000000000001e00000290),
([d4,e3,c6,c5,d3,b0,c0,c8],0x10107bc00007bc000000003c0000000000001e00),
([d9,e3,c6,d0,a0,b0,c0,c8],0x10005ef0005ef07005ef00000680000004001e000006804),
([d2,e3,c6,d0,a0,b0,c0,c8],0x10005d80005d801ba005d8000000000004001e0000002b),
([d4,e3,c6,d0,a0,b0,c0,c8],0x10105eb05eb0005eb000000001ea0000001e0000001e004bd),
([d9,d6,c6,d0,a0,b0,c0,c8],0x10005fa0005fa07005fa000000680000068001e0000068068),
([d2,d6,c6,d0,a0,b0,c0,c8],0x10005d90005d9018a005d900000000000001e0000002b),
([d9,d1,c6,d0,a0,b0,c0,c8],0x10003ac0003ac000000068000000000000000),
([d2,d1,c6,d0,a0,b0,c0,c8],0x100039e00039e0000000000000000000000),
([d4,d6,c6,d0,a0,b0,c0,c8],0x10105ec05ec0005ec0000000001ea000000000001e004bd),
([d4,d1,c6,d0,a0,b0,c0,c8],0x1002b902b90002b900000001ea000000000000000),
([d2,e3,d6,c5,a0,b0,c0,c8],0x100000079d00079d000000000000030000079c0),
([d4,e3,d6,c5,a0,b0,c0,c8],0x1007ba00007ba00000000000000000000300),
([d2,s6,c6,c5,a0,b0,c0,c8],0x100000079a0290079a00000000000001b0000002b),
([d2,f8,d1,c5,a0,b0,c0,c8],0x10000007ac01ba007ac0000000007b00005d00000301ac),
([d2,e3,d1,c5,a0,b0,c0,c8],0x100000079e00079e0000000007b00005d0000079c01ac),
([d9,e3,c6,c5,a0,b0,c0,c8],0x1000190001902d0019000002d0000004d0019000002d019),
([d2,f8,c6,c5,a0,b0,c0,c8],0x100000079b01ba0079b00000000000005d000004ac02b),
([i0,e3,c6,c5,a0,b0,c0,c8],0x100190001e01901ba01e0190305d0301902ca005d01d1b01900000190019002ca019),
([d4,s6,c6,c5,a0,b0,c0,c8],0x1007b800007b8000000000000000000001b00),
([d4,f8,d1,c5,a0,b0,c0,c8],0x1007c900007c901ba0000000000018c000000005d00),
([d4,e3,d1,c5,a0,b0,c0,c8],0x1007bb00007bb01ba0000000000018c000000005d00),
([e6,e3,c6,c5,a0,b0,c0,c8],0x100190190001900000000190000004d000000190019),
([d4,f8,c6,c5,a0,b0,c0,c8],0x1007b900007b9000000000000000000005d00),
([d2,I8,c6,c5,a0,b0,c0,c8],0x10000001902b0019000000000000019000002b02b),
([d2,g6,d1,c5,a0,b0,c0,c8],0x10000007ad018a007ad0000000007b00005e0000001ac),
([d2,d6,d1,c5,a0,b0,c0,c8],0x10000007aa0007aa0000000007b00005e0000001ac),
([d9,d6,c6,c5,a0,b0,c0,c8],0x1000190001902d0019000000000004d0019000002d02d),
([d2,g6,c6,c5,a0,b0,c0,c8],0x10000007a9018a007a900000000000005e0000002b),
([i0,d6,c6,c5,a0,b0,c0,c8],0x10019000019018a01e0190305e01d01903005e0019061b0000190000019),
([d2,I9,c6,c5,a0,b0,c0,c8],0x10000001902b0019000000000000019000002b02b),
([d2,j2,c6,c5,a0,b0,c0,c8],0x100000028801800288003e003e003e00000003000003e02b),
([d9,d1,c6,c5,a0,b0,c0,c8],0x1000490004900000004900000004d00000000),
([d4,g6,d1,c5,a0,b0,c0,c8],0x1007ca00007ca018a0000000000018c000000005e00),
([d4,d6,d1,c5,a0,b0,c0,c8],0x1007be00007be018a0000000000018c000000005e00),
([e6,g6,c6,c5,a0,b0,c0,c8],0x10069c069c00069c000000000000004d0000006e01b90),
([e6,d6,c6,c5,a0,b0,c0,c8],0x1001901900019000000000000004d000000190190),
([d4,g6,c6,c5,a0,b0,c0,c8],0x1007bd00007bd000000000000000000005e00),
([d4,j2,c6,c5,a0,b0,c0,c8],0x10028a000028a000006b006b006b00000000000306b0),
([e6,d1,c6,c5,a0,b0,c0,c8],0x1004904900049000000049000000000000000),
([d2,d1,J1,c5,a0,b0,c0,c8],0x101ab00000490000001ab04901b01ac001e0490301ac00001ac0000),
([c7,j2,g5,c5,a0,b0,c0,c8],0x1003b90001d03b901801d03b9018001d03b90180019d003b90002f019d01d0001801d19d0),
([c7,c6,c5,d3,d5,b0,c9,c8],0x10078000078020078001f00000500780020050100001f0),
([c7,c6,d0,f4,a0,b0,c9,c8],0x1003b803b801003b80003b8002804000028003b8003d2800280280000280),
([c7,c6,d0,d3,a0,b0,c9,c8],0x1004da04da01004da02802804da00704000000003d0010100000),
([d2,c6,c5,d3,a0,b0,c9,c8],0x1003a8002003a80003a800501f03a8020201f003a8019a02001f000000),
([e6,c6,c5,d3,a0,b0,c9,c8],0x1003bb03bb010103bb0003bb00000001003bb0101000001000),
([e0,c6,c5,d3,a0,b0,c9,c8],0x1004bb04bb01004bb0004bb00000000000001e801e800000),
([c7,d1,c5,d3,a0,b0,c9,c8],0x1002bb005002bb0002bb001f0000000000050100001f0),
([d4,c6,c5,d3,a0,b0,c9,c8],0x1004c90020104c90004c900000005004c901020001e800001f0),
([c7,c6,d0,d5,a0,b0,c9,c8],0x1006906900069002806900000000069003d00000000),
([c7,d1,c5,z0,a0,b0,c0,c8],0x10000007cc0004b7cc0000000000000000000),
([c7,c6,d0,J2,a0,b0,c0,c8],0x101005f80005f801e005f800000000000001e000038e040),
([c7,d1,d0,f6,a0,b0,c0,c8],0x100018d00018d00018d000018d000000000000000),
([c7,c6,d0,f6,a0,b0,c0,c8],0x100018d00018d00018d000018d000000000000000),
([c7,d1,c5,f6,a0,b0,c0,c8],0x100000018d00018d000018d000000000000000),
([c7,c6,c5,f6,a0,b0,c0,c8],0x100000018d00018d00004e000000000000000),
([c7,c6,c5,k4,a0,b0,f2,c8],0x105000501802e05002e0050400005002e0290290050400005290),
([c7,c6,c5,d3,a0,b0,f2,c8],0x10000501802e050502e0050400005002e0290290050400005290),
([c7,c6,c5,q4,a0,n9,c0,c8],0x1002be0018e00018e000000018e0000000018e0001f801f8018e0),
([d2,c6,g8,d3,a0,b0,c0,c8],0x1020002005dd04005dd005005dd00000000402000000),
([d2,c6,e4,d3,a0,b0,c0,c8],0x1020002005dc01b005dc005005dc0000000002000000),
([d2,c6,e4,d5,a0,b0,c0,c8],0x1070000202cf001b02cf0000000002cf03000000000),
([c7,c6,c5,d3,a0,l5,c0,c8],0x105000501802e05002e0050400005002e0290290050400005290),
([c7,c6,d0,d3,d5,b0,c0,c8],0x101006980006980006980000070000000010000070),
([d2,c6,c5,d3,d5,b0,c0,c8],0x101f7000004b90004b90050704b901f0201f004b9002001f0700000),
([e0,c6,c5,d3,d5,b0,c0,c8],0x101005e90005e90005e9000000000000010000070),
([c7,d1,c5,d3,d5,b0,c0,c8],0x105000007cf0007cf001f000000000005000001f0),
([d4,c6,c5,d3,d5,b0,c0,c8],0x10104c800004c80004c8000100005004c8002000100001f0),
([c7,c6,c5,k4,g0,b0,c0,c8],0x105000501802e05002e0050400005002e0290290050400005290),
([c7,c6,c5,d3,g0,b0,c0,c8],0x105000002e05002e05050400005002e00290050400005290),
([c7,c6,d0,f4,a0,b0,c0,c8],0x10280068f00068f00068f00000000000400280000040),
([d9,c6,d0,d3,a0,b0,c0,c8],0x10004ce07004ce04004ce007004ce000000068000000004),
([d2,c6,d0,d3,a0,b0,c0,c8],0x10004ae07004ae04004ae005004ae000000000000000),
([d4,c6,d0,d3,a0,b0,c0,c8],0x10104be04be01004be028004be000000000001ea00000000),
([d2,c6,c5,f4,a0,b0,c0,c8],0x10000004b80004b80050404b801b01f01f004b8001b001f01b0002b00),
([e6,c6,c5,f4,a0,b0,c0,c8],0x1003c803c80003c80003c8000280004d01b003c8001b91b000001b001b0),
([e0,c6,c5,f4,a0,b0,c0,c8],0x10005e80005e80005e80000004d000007d1b001b000001b0),
([c7,d1,c5,f4,a0,b0,c0,c8],0x10000007ce0004b7ce001f0000000001b005000001f0),
([d4,c6,c5,f4,a0,b0,c0,c8],0x1004bf00004bf0004bf0002800005004bf003c1b0001b00001f0),
([c7,c6,c5,f4,a0,b0,c0,c8],0x10000007da0007da000000000001b005000001f0),
([d9,c6,c5,d3,a0,b0,c0,c8],0x10002c07002c01b002c004002c00000002d002c0000002c),
([d2,d1,c5,d3,a0,b0,c0,c8],0x101f0001f005db01f005db005005db0000000001f000000),
([i0,c6,c5,d3,a0,b0,c0,c8],0x101f02c001f01d02c01f002c005002c020201f002c01e02ca20002c0002c00),
([c7,c6,c5,k4,a0,b0,c0,c8],0x105000501802e0002e0050400005002e0290290050400005290),
([e6,c6,c5,d3,a0,b0,c0,c8],0x1018a902c02c01002c01b002c000000000001900000002c0),
([d4,d1,c5,d3,a0,b0,c0,c8],0x10505ee005005ee05005ee00500000000000000001f0),
([s7,c6,c5,d3,a0,b0,c0,c8],0x105000501802c05002c000400005002c0290290002c00000),
([d2,c6,c5,J0,a0,b0,c0,c8],0x100001b002c01b002c002b002c0000000002c000000),
([d9,c6,d0,d5,a0,b0,c0,c8],0x107004cf00704cf00404cf0000001b0004cf006800000000),
([d2,c6,d0,d5,a0,b0,c0,c8],0x107004af00704af00404af0000001b0004af0000000000),
([e0,c6,d0,d5,a0,b0,c0,c8],0x10005df0005df0005df0000000000000000000),
([c7,d1,d0,d5,a0,b0,c0,c8],0x10005ff0005ff0006f5ff0000000000000000000),
([d4,c6,d0,d5,a0,b0,c0,c8],0x10103aa03aa00103aa002803aa0000000003aa001ea00000000),
([c7,c6,d0,k3,a0,b0,c0,c8],0x1070028f007028f004028f00000000028f07000000000),
([c7,c6,d0,g0,a0,b0,c0,c8],0x10001c00401c00401c0000000001c0000000000),
([c7,c6,K4,d5,a0,b0,c0,c8],0x10000007dd0007dd0000000000000000000),
([d9,c6,c5,d5,a0,b0,c0,c8],0x107005c00705c001b05c0000005a0005c002d00000000),
([c7,K3,c5,d5,a0,b0,c0,c8],0x10000007dc0007dc0000030300000003000019e030),
([e0,d1,c5,d5,a0,b0,c0,c8],0x10005de0005de0001df5de0000000000000000000),
([e6,c6,c5,d5,a0,b0,c0,c8],0x1018aa05c05c00105c001b05c0000000005c001900000000),
([K2,c6,c5,d5,a0,b0,c0,c8],0x10000005c0005c0000000000000000000),
([e0,c6,c5,g0,a0,b0,c0,c8],0x10002a00402a00402a0000000002a02d07d00000000),
([d2,c6,c5,a0,y6,b0,c0,c8],0x10002c01b002c0002c002b002c0000000002c002b0000),
([d9,c6,d0,a0,J5,b0,c0,c8],0x10000000000000000000000000000),
([d2,c6,c5,a0,y7,b0,c0,c8],0x102805c0001b05c0005c000002b00005c0000002b0000),
([d2,c6,d0,a0,q2,b0,c0,c8],0x10000000000000000000000000000),
([d2,d1,c5,a0,q2,b0,c0,c8],0x100000049000490000000000000001ac0000),
([c7,c5,d3,a0,j4,b0,c9,c8],0x10039c0020039c020039c000039c0000000020201000002),
([c7,g8,c5,a0,j4,b0,c0,c8],0x10200020049c020049c002000006a30029949c00002000002918ad02dc19),
([c7,c5,d3,a0,s9,b0,c0,c8],0x1020000049f020049f0101b0049f01b00200000202000001902),
([c7,c5,f4,a0,J8,b0,c0,c8],0x100001b0069b00069b00001969b0000400001b01b01b00001918ae01b),
([c7,c5,d3,d5,j4,b0,c0,c8],0x10200020049e00049e000049e000000002020000002),
([d2,c5,d3,a0,j4,b0,c0,c8],0x1020002003990200399003003990002900399000290200000190),
([c7,c5,f4,a0,j4,b0,c0,c8],0x100001b0049d00049d000029949d00000000303000002dc1903),
([d4,c5,d3,a0,j4,b0,c0,c8],0x102039a0020039a020039a0030039a0000000020000001902),
([c7,d1,c5,d5,j9,b0,c0,c8],0x10000005ba0005ba001ae00000000000581ae000001ae0),
([d2,d1,c5,a0,j9,b0,c0,c8],0x100000048801ae00488001ae004880000000001ae000000),
([d4,d1,c5,a0,j9,b0,c0,c8],0x10048d003c0048d01ae0048d001ae00000000000000001ae0),
([c7,c6,d0,a0,j8,b0,c9,c8],0x1004d904d90004d90004d90000000000000000000),
([c7,c6,d0,a0,z1,b0,c0,c8],0x1004d804d80004d80004d80000000000000000000),
([c7,c6,d0,a0,o5,b0,c0,c8],0x107001ec0001ec00701ec00001ec000001ec0000000000),
([c7,c6,c5,a0,o5,b0,c0,c8],0x107000001ec00201ec00001ec000001ec0000000000),
([d9,c6,d0,a0,j8,b0,c0,c8],0x10000000000000000000000000000),
([d2,c6,d0,a0,j8,b0,c0,c8],0x10000000000000000000000000000),
([d4,c6,d0,a0,j8,b0,c0,c8],0x10000000000000000000000000000),
([d9,c6,c5,a0,j8,b0,c0,c8],0x10000000000000000000000000000),
([d9,c6,d0,a0,i3,b0,c0,c8],0x10000000000000000000000000000),
([c7,c6,c5,a0,t7,e9,c0,c8],0x1028b001bc0028b00028b01bc018af01e028b02c8030059005905900059028b006000),
([c7,c6,c5,a0,t8,l6,c0,c8],0x103bf029d003bf0000029d0003bf00000000003bf0600003bf0),
([c7,c6,d0,a0,b0,c9,f2,c8],0x100003af03af03af0700403af00000003d0403af000000000),
([c7,c6,c5,a0,i9,c9,c0,c8],0x100003ea03ea02bd00002bd000186e00000000010010000),
([d2,c6,e4,a0,b0,c9,c0,c8],0x1000039f039f039f070201b039f000183800000039f000000000),
([d9,c6,d0,a0,b0,c9,c0,c8],0x100001ed01ed01ed0700401ed00038000006801ed000000000),
([d2,c6,d0,a0,b0,c9,c0,c8],0x100001de01de01de0700401de0000000001de000000000),
([e6,c6,d0,a0,b0,c9,c0,c8],0x100001ee01ee01ee010102801ee0000000105b801ee000000000),
([c7,d1,d0,a0,b0,c9,c0,c8],0x1000039039039000039000000000000000000),
([d4,c6,d0,a0,b0,c9,c0,c8],0x100001eb01eb01eb010102801eb0000000101ea01eb000000000),
([c7,c6,K9,a0,b0,c9,c0,c8],0x100004e804e804e800004e8000000000000000000),
([k1,c6,c5,a0,b0,c9,c0,c8],0x100004a04a04a00061b04a0005a00000196e04a000000000),
([d9,c6,c5,a0,b0,c9,c0,c8],0x100004a04a04a07001b04a0005a000002d04a000000000),
([c7,i8,c5,a0,b0,c9,c0,c8],0x100004df04df04df00004df000186e00000000010010000),
([e6,d1,c5,a0,b0,c9,c0,c8],0x100007e07e07e010101b07e000000010107e000000000),
([e0,d1,c5,a0,b0,c9,c0,c8],0x100002980298029800002980000000000001bb000000),
([K8,c6,c5,a0,b0,c9,c0,c8],0x100004a04a04a00004a000000000000000000),
([c7,c6,d0,a0,b0,f2,c0,c8],0x1000001c01c0040401c0000000001c000000000),
([z4,c6,c5,a0,b0,f2,c0,c8],0x1000002a02a0040402a00000002d02d02a000000000),
([e0,c6,c5,a0,b0,f2,c0,c8],0x1000002a02a0040402a00000002d07d02a000000000),
([c7,c6,c5,i6,b0,c9,c0,c8],0x100004de04de04de00004de000186e000002f18b8000010010000),
([c7,c6,d0,a0,b0,c9,c0,n8],0x100001db01db00707001db00000007001db000000000),
([d2,c6,c5,a0,b0,c0,y8,c8],0x100004a04a001b01b004a002b00000004a000000000),
([d2,c6,e4,a0,b0,c0,s5,c8],0x10000000000000000000000000000),
([d2,d1,c5,a0,b0,c0,s5,c8],0x100000490000049000000000000000000),
([c7,d1,c5,a0,b0,c9,k0,c8],0x1000028d028d0000028d04e000000000004e0010004e0),
([d2,d1,c5,a0,b0,c0,k0,c8],0x1004e0005da000005da04e0005da000000004e0000001e),
([d4,d1,c5,a0,b0,c0,k0,c8],0x103c04e005ed05ed000005ed04e00000000000000004e0),
([d2,c6,c5,a0,b0,c0,f3,c8],0x100001ad01ad000001ad018018001ad004803001ad0004860300000),
([c7,j5,c5,a0,b0,c0,f3,c8],0x100002dd02dd000002dd03030000000000303000030),
([o6,c6,c5,a0,b0,c0,f3,c8],0x100001ef01ef000001ef0304d0000303001ef0000000030),
([c7,d1,c5,a0,b0,c0,f3,c8],0x100002db02db000002db048000000000007a030000480),
([d4,c6,c5,a0,b0,c0,f3,c8],0x100001af01af000001af048000007a03001af00000000480),
([c7,c6,c5,d3,b0,c9,i5,c8],0x100004a904a9000004a90006e00000000010010000),
([c7,c6,d0,a0,b0,c9,i5,c8],0x100002ce02ce02ce00002ce028e001800000000010010000),
([e6,c6,c5,a0,b0,c0,i5,c8],0x1000060606000060000000000000000060),
([d2,d1,c5,a0,b0,c0,h9,c8],0x1048000048a0000048a07a00048a0000000048000000),
([i0,c6,c5,a0,b0,c0,h9,c8],0x101d4800060600001d0607a01d01d06060480300600001d01d00600),
([d4,d1,c5,a0,b0,c0,h9,c8],0x107a00048e048e0000048e07a0000000000000000480),
([d2,c6,d3,a0,b0,c0,c8,l4],0x10040502e000180501802e0405002e00505002e029029005040002b0),
([c7,c6,c5,a0,e9,c0,c8,K0],0x10029b3a0000029b3a0039d0603a0039d0003a03a006000603a060003a0),
([c7,d1,c6,i4,c5,a0,b0,c9,c0],0x1000000000000000003b00005b001d00005b000000000),
([c7,c6,i4,c5,d5,a0,b0,c9,c0],0x1000000001d0000000000000000000000000000),
([c7,e3,c6,d0,c5,a0,b0,c9,c8],0x100000000000000000003d000038e0000000000000),
([c7,g6,c6,d0,c5,a0,b0,c9,c8],0x100000000000018a000003d0000000000000000000),
([c7,d6,c6,d0,c5,a0,b0,c9,c8],0x10000000000000000000005b000000000000000),
([c7,c6,i4,c5,d3,a0,b0,c9,c8],0x1000006e000000000000000002ad00000000000000),
([c7,c6,d0,c5,d3,a0,b0,c9,c8],0x1000070000000000005050000000003d0000000000),
([c7,c6,i4,d0,d3,a0,b0,c0,c8],0x1000001d00000000000000000000068e0000000000),
([c7,c6,d0,g5,d3,a0,b0,c0,c8],0x1000001d0000000000000000000000000000000),
([c7,c6,i4,c5,d3,a0,b0,c0,c8],0x1000001d00000000000000000000068e0000000002c0),
([d4,c6,d0,c5,d3,a0,b0,c0,c8],0x1000000000000000000000000001ea0000000002c0),
([e0,c6,g5,c5,d3,a0,b0,c0,c8],0x1000001d0000000000000000000002d0000000002c0),
([d2,e3,c6,c5,a0,b0,c9,c0,c8],0x10000000019a0000000000003b00003e00000001900000),
([d2,g6,c6,c5,a0,b0,c9,c0,c8],0x100000000000003b000003b00000000000006e00000),
([d2,d6,c6,c5,a0,b0,c9,c0,c8],0x100000000000000000000000000000001900000),
([d2,c6,c5,d3,a0,b0,c9,c0,c8],0x1000000070000001f00000290000000003b00002c00000),
([d2,c6,c5,a0,q2,b0,c9,c0,c8],0x1000000028001b0000000004d000000000000000000),
([c7,c6,d0,c5,a0,b0,c9,i5,c8],0x10000000000000000007a000000000000000000),
([d2,c6,c5,a0,b0,c9,c0,i5,c8],0x1000000000000000000018000000000000060000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D7 : List StD := ([
([c7,d1,c5,a0,i7,c9],0x1028d0001aa07919a0000000000),
([c7,d1,c5,k2,b0,c9],0x102c9002c901aa02c90000000000),
([c7,c6,d0,a0,f9,c9],0x101db02828e039800002ac06c07000000),
([d9,d1,d0,a0,b0,c9],0x102cd02802cd000002cd0000000),
([d2,d1,d0,a0,b0,c9],0x102cb02802cb000002cb0000000),
([c7,c6,d0,k3,b0,c9],0x101cc02828e01cc00002ac01cc07000000),
([e6,d1,d0,a0,b0,c9],0x1028c028028c00001028c0000000),
([e0,d1,d0,a0,b0,c9],0x106e8006e8000000000000),
([d4,d1,d0,a0,b0,c9],0x1028902802890000102890000000),
([c7,z2,d0,a0,b0,c9],0x1078c0078c000000000000),
([c7,d1,y9,a0,b0,c9],0x106fe006fe000000000000),
([c7,t9,c5,q4,c0,c8],0x1001dc001dc001dc000001dc005cf01dc0),
([c7,d1,c5,g4,c0,c8],0x1003ed004f3ed004f2c8000005800580580),
([c7,f8,c5,g9,c0,c8],0x1003ec004f3ec004f19a000005800580580),
([c7,c5,a0,h7,c0,c8],0x1006d000006d0026d0038b0038b0038b),
([d9,c6,a0,b0,f2,c8],0x10002a00402a002d02a02d00000),
([d9,c6,a0,f9,c0,c8],0x10003800701b00706c0700000),
([d9,c6,a0,l5,c0,c8],0x10002a00402a002d02a02d00000),
([d9,c6,k3,b0,c0,c8],0x10001da00701da00701da0700000),
([d9,c6,g0,b0,c0,c8],0x10002a00402a002d02a02d00000),
([d9,d1,c6,d0,a0,b0,c9],0x10002cd00002b802b80000000000000),
([d2,d1,c6,d0,a0,b0,c9],0x10002cb00003b03b0000000000000),
([e6,d1,c6,d0,a0,b0,c9],0x1028c0028c0000189a06eb0000000000000),
([d4,d1,c6,d0,a0,b0,c9],0x10289002890000189806eb0000000000000),
([c7,d1,d0,f6,a0,b0,c9],0x10001b801cb01b80001b80000000000000),
([c7,c6,d0,f6,a0,b0,c9],0x10001b80189901b80001b80000000000000),
([c7,d1,c5,f6,a0,b0,c9],0x10001b804e01b80001b80000000000000),
([c7,c6,c5,f6,a0,b0,c9],0x10001b804e01b80004e0000000000000),
([c7,c6,d0,d3,d5,b0,c9],0x100078d0078d000000000001000070),
([d2,c6,c5,d3,d5,b0,c9],0x100048b0048b001f048b01f020048b0020000000),
([e6,c6,c5,d3,d5,b0,c9],0x104a80104a8004a800000004a80010000000),
([e0,c6,c5,d3,d5,b0,c9],0x10006ea006ea000000000002af000070),
([c7,d1,c5,d3,d5,b0,c9],0x100078a0078a00000000000100001f0),
([d4,c6,c5,d3,d5,b0,c9],0x10005b9005b900000005b9002002af00001f0),
([c7,d1,d0,f4,a0,b0,c9],0x100078800397880000000003d2800280000280),
([d2,d1,c5,d3,a0,b0,c9],0x10005aa005aa001f05aa000000002ad00000),
([e6,d1,c5,d3,a0,b0,c9],0x105be005be005be0000000000000002ad0),
([d4,d1,c5,d3,a0,b0,c9],0x10006fa006fa0000000000000001f0),
([d9,c6,d0,d5,a0,b0,c9],0x10005c9005c9007000005c9000000000),
([d2,c6,d0,d5,a0,b0,c9],0x10005ad005ad00000005ad000000000),
([e6,c6,d0,d5,a0,b0,c9],0x1049a0049a0049a000000049a000000000),
([e0,c6,d0,d5,a0,b0,c9],0x10006e9006e90000000000000000),
([c7,d1,d0,d5,a0,b0,c9],0x10006ff00396ff0000000000000000),
([d4,c6,d0,d5,a0,b0,c9],0x1048f0048f0048f000000048f000000000),
([c7,c6,d0,k3,a0,b0,c9],0x1002828e01cc028e01cc00000001cc0700000000),
([d4,d1,c5,d3,d5,b0,c0],0x10006f9006f90000000000000001f0),
([e6,d1,c5,f4,a0,b0,c0],0x105c8005c8005c8000005bf00001b91b0000001b0),
([d4,d1,c5,f4,a0,b0,c0],0x10006f8006f80000000003c1b0000001f0),
([d4,d1,d0,d5,a0,b0,c0],0x105ae005ae005ae0000000000000000),
([e6,d1,c5,d5,a0,b0,c0],0x103fd003fd003fd0000000000000000),
([d2,d1,c5,a0,y7,b0,c0],0x1000003fd00001ac000000001ac0000),
([c7,c5,d3,a0,s9,b0,c9],0x10003fc003fc01003fc0000000201000002),
([c7,c5,d3,d5,j4,b0,c9],0x10003fb003fb0003fb0000000201000002),
([d4,c5,d3,a0,s9,b0,c0],0x10003ef003ef01003ef01b0000002000001902),
([d4,d1,c5,d5,j9,b0,c0],0x1000599005990000000000000001ae0),
([c7,c6,d0,a0,z1,b0,c9],0x105ca005ca005ca0000000000000000),
([c7,c6,d0,a0,o5,b0,c9],0x100705cb005cb00000005cb000000000),
([d4,c6,c5,a0,t7,e9,c0],0x101af00028b01af0028b01e0000605900028b0600060),
([c7,d1,d0,a0,b0,c9,f2],0x1005bc001cb005bc000001cb005bc00000000),
([d2,c6,e4,d5,b0,c9,c0],0x1005ab00005ab00000005ab00000000),
([d2,d1,e4,a0,b0,c9,c0],0x1006db00006db00380000000000000),
([c7,c6,d0,a0,f9,c9,c0],0x100380070038000007003800000000),
([d9,d1,d0,a0,b0,c9,c0],0x1002cd00002cd00380000000000000),
([d2,d1,d0,a0,b0,c9,c0],0x1002cb00002cb000000000000000),
([c7,c6,d0,k3,b0,c9,c0],0x1001cc007001cc000007001cc00000000),
([e6,d1,d0,a0,b0,c9,c0],0x10028c028c00028c000000000000000),
([d4,d1,d0,a0,b0,c9,c0],0x1002890289000289000000000000000),
([k1,d1,c5,a0,b0,c9,c0],0x1001cd01cd02ad01b01cd005a0001aa01901cd005a000000),
([d9,d1,c5,a0,b0,c9,c0],0x1001cd00001cd005a0000000000000),
([L1,d1,c5,a0,b0,c9,c0],0x1001cd01cd0001cd000000000000000),
([d2,d1,c5,a0,b0,c0,y8],0x10000001cd01ac00000000000000),
([c7,d1,d0,a0,b0,c9,l7],0x1005bb05bb0005bb01cb0000000001010000),
([e6,d1,c5,a0,b0,c0,l7],0x100190190001905bf0000000000000190),
([d2,d1,c5,a0,b0,c9,k0],0x1005a800005a8004e05a8000000001aa00001e),
([e6,d1,c5,a0,b0,c9,k0],0x1003fa03fa0003fa000000000000001aa0),
([d4,d1,c5,a0,b0,c9,k0],0x1006ef00006ef000000000000004e0),
([c7,c6,d0,a0,m9,f9,c8],0x105f05f000398005f05f0005f06c00005f00005f0),
([c7,c6,d0,a0,t8,l6,c8],0x1049b05f00049b0005f000000005f00005f0),
([e0,c6,c5,a0,t8,l6,c8],0x1048c000048c0000000000060600060),
([d2,j5,c5,a0,b0,c0,f3],0x10000006df04f006df0000000300000),
([L0,c6,c5,a0,b0,c0,f3],0x10060001d06018901d0601890300600001d0018900),
([d2,d1,c5,a0,b0,c0,f3],0x10000006dd04f006dd0000000300000),
([i0,c6,c5,a0,b0,c0,f3],0x10060001d06018901d060189030060001d01d0018900),
([o6,j5,c5,a0,b0,c0,f3],0x1004aa00004aa038a000000000000030),
([d4,j5,c5,a0,b0,c0,f3],0x1006fd00006fd019d000000000000030),
([o6,d1,c5,a0,b0,c0,f3],0x10078b000078b05bf000000000000030),
([d4,d1,c5,a0,b0,c0,f3],0x1006fc00006fc00000000000000480),
([c7,g8,c5,a0,f5,c0,c8],0x102000200020029006d30049c00020078f002978f01ff19),
([c7,c5,d3,a0,f5,c9,c8],0x1000020000039c000000202010189e0002),
([c7,c5,l9,d3,f5,c0,c8],0x1000038f0059e0700059e000000005ce05ce05ce0),
([c7,c5,d3,d5,f5,c0,c8],0x10200000700049e00000020200189d0002),
([d2,c5,d3,a0,f5,c0,c8],0x1020002000300399002900200290200400190),
([c7,c5,f4,a0,f5,c0,c8],0x100000038f00049d00000030300189c001ff1903),
([d4,c5,d3,a0,f5,c0,c8],0x102000200030039a00000020002001902),
([c7,d1,c5,d5,g9,c0,c8],0x1002ab00005ba01fe0000000002ab0058001fe0),
([d2,d1,c5,a0,g9,c0,c8],0x100001fe0048804f0019a00000001fe003000),
([d4,d1,c5,a0,g9,c0,c8],0x100002ab0048d02ab000000000002ab001fe0),
([c7,d1,c5,l8,i7,c0,c8],0x105905900000000000038d00590006c901ab0),
([c7,d1,c5,a0,i7,c9,c8],0x100590000590790000000007901000790),
([d2,d1,c5,a0,i7,c0,c8],0x1079000001ab0790019a000000079000001e),
([d4,d1,c5,a0,i7,c0,c8],0x10790590000590790000000000000790),
([c7,c6,d0,j0,f9,c0,c8],0x1038028f038019c00019c0001b019c006c00019c019c006cc019c0),
([c7,t9,c5,q4,n9,c0,c8],0x1001dc00000001dc00000001dc005cf05cf01dc0),
([c7,c6,c5,d3,i9,c9,c8],0x1003ea00004a9006e000000001010000),
([c7,c6,d0,a0,i9,c9,c8],0x10028e02ce0002ce028e018000000001010000),
([d2,c6,z5,a0,e9,c0,c8],0x1002c80002ae0603a02ae001801ab006000602ae06000),
([e6,c6,c5,a0,i9,c0,c8],0x10060600060000000000000060),
([d2,t0,c5,a0,e9,c0,c8],0x100000028806de0060000000600000),
([d4,t0,c5,a0,e9,c0,c8],0x1006000028a0000000000000060),
([d2,d1,c5,a0,e9,c0,c8],0x100000048a04f001ab00000003a00000),
([i0,c6,c5,a0,e9,c0,c8],0x10060001d06018901d06018903a00600001d0018900),
([c7,c6,L3,a0,e9,c0,c8],0x10000079906007990003a0060003a060003a0),
([d4,d1,c5,a0,e9,c0,c8],0x10059000048e03a00000000000003a0),
([L2,c6,c5,a0,e9,c0,c8],0x10000039d060039d0003a006000039d0003a0),
([c7,i8,c5,d3,b0,c9,c8],0x1007980000798006e000000001010000),
([c7,d1,c5,k2,b0,c9,c8],0x1002c900002c9019b00000000019b0100019b0),
([c7,i8,d0,a0,b0,c9,c8],0x1005cd05cd0005cd02ac018000000001010000),
([d2,d1,c5,k2,b0,c0,c8],0x1019b000006d9019b006d9000000019b000001e),
([d4,d1,c5,k2,b0,c0,c8],0x1019b06ee00006ee019b000000000000019b0),
([c7,k5,d0,a0,f9,c0,c8],0x1038003800039801c900001c900006c01c901c900059d1c9059d),
([d2,j5,c5,a0,b0,c0,c8],0x10000006dc04f006dc000000019d00000),
([i0,j2,c5,a0,b0,c0,c8],0x10060001d06018901d060189019d00600001d0018900),
([e6,i8,c5,a0,b0,c0,c8],0x10060600060000000000000060),
([o6,j5,c5,a0,b0,c0,c8],0x1004aa00004aa038a000000000000030),
([d4,j5,c5,a0,b0,c0,c8],0x1006fb00006fb019d000000000000019d0),
([d2,d1,z0,a0,b0,c0,c8],0x10000006da0006da000000000000),
([d9,d1,f6,a0,b0,c0,c8],0x10002cc0002cc0002cc000000000000),
([d9,c6,f6,a0,b0,c0,c8],0x10002cc0002cc0002cc000000000000),
([d2,d1,f6,a0,b0,c0,c8],0x10000003fe0003fe000000000000),
([d2,c6,f6,a0,b0,c0,c8],0x10000003fe0003fe000000000000),
([d2,c6,k4,a0,b0,f2,c8],0x105000501802e05002e005002e02902905040002b0),
([d2,c6,d3,a0,b0,f2,c8],0x10000501802e050502e005002e02902905040002b0),
([d2,c6,d3,a0,l5,c0,c8],0x105000501802e05002e005002e02902905040002b0),
([d2,c6,k4,g0,b0,c0,c8],0x105000501802e05002e005002e02902905040002b0),
([d2,c6,d3,g0,b0,c0,c8],0x105000002e05002e0505002e002905040002b0),
([d2,c6,k4,a0,b0,c0,c8],0x105000501802e0002e005002e02902905040002b0),
([d9,c6,k3,a0,b0,c0,c8],0x107001da00701da00401da00001da070000000),
([d9,c6,g0,a0,b0,c0,c8],0x10002a00402a00402a00002a02d0000000),
([c7,c6,d0,i6,b0,c9,c8],0x1005cc05cc0005cc02ac018000078e00078e01010000),
([d2,d1,c5,i6,b0,c0,c8],0x10000006d804f006d8000000048900000),
([e6,c6,c5,i6,b0,c0,c8],0x100606000600000000000000606),
([d4,d1,c5,i6,b0,c0,c8],0x1006ed00006ed048900000000000004890),
([d2,f8,c5,j9,b0,c0,c8],0x10000006cf04f006cf00000003ff00000),
([d4,f8,c5,j9,b0,c0,c8],0x1006ec00006ec03ff00000000000003ff0),
([c7,c5,a0,o0,b0,c9,c8],0x1005bd00005bd0005bd006a000006a0100006a),
([d2,g8,a0,j4,b0,c0,c8],0x1020002003ee02003ee006a003ee000200000),
([d2,c5,a0,o0,b0,c0,c8],0x106a000005a906a005a9006a005a90006a00000),
([c7,c5,d5,o0,b0,c0,c8],0x100000078900078900000006a000006a),
([d4,c5,a0,o0,b0,c0,c8],0x106a05af003c005af06a005af006a00000000006a),
([d9,c6,a0,o5,b0,c0,c8],0x10700499004d04990070499000049900000000),
([d2,c6,a0,o5,b0,c0,c8],0x107000005ac00205ac00005ac00000000),
([c7,c6,c5,g4,c9,c0,c8],0x100000063000186e00002f189f000100104ab00),
([d9,c6,a0,b0,c9,f2,c8],0x1000039b039b039b07001b2aa039b0004039b0000000),
([d9,c6,a0,b0,f2,c0,c8],0x1000002a02a0040402a002d002a0000000),
([d9,c6,a0,b0,c9,c0,n8],0x1000049804980070700498003f9004980000000),
([e6,c6,c5,d3,b0,i5,c8],0x10060600060000000000000060),
([c7,c6,i4,c5,d3,d5,b0,c9],0x1001d00000000000000000000000000),
([c7,d1,c6,d0,a0,b0,c9,f2],0x1000000000003d000003f9000000000000),
([k1,d1,c6,c5,a0,b0,c9,c0],0x1000000005a000019000001d00000000000),
([k1,c6,c5,d5,a0,b0,c9,c0],0x1000000001d00000000000000000000),
([c7,d1,d0,c5,a0,b0,c9,l7],0x1000000000004e00000000000000000),
([d2,d1,c5,a0,b0,c9,c0,l7],0x1000000000000000000000000190000),
([c7,c5,d3,a0,k6,f5,c0,c8],0x10000000000700049f0300000290000001ff000),
([c7,d1,c5,a0,q5,g9,c0,c8],0x1000000000189b06bf00004f0000000000058000),
([c7,c6,d0,c5,a0,i9,c9,c8],0x1000000000000180000000000000000),
([d9,e3,c6,d0,a0,b0,c9,c8],0x1000000002d0000002b800059800000000000),
([d2,e3,c6,d0,a0,b0,c9,c8],0x1000000000000003b00058c00000000000),
([d9,g6,c6,d0,a0,b0,c9,c8],0x100000000400002b8000000005a00000000),
([d9,d6,c6,d0,a0,b0,c9,c8],0x1000000002d0000680000000000000000),
([d2,g6,c6,d0,a0,b0,c9,c8],0x10000000018a00003b0000000000000000),
([d2,d6,c6,d0,a0,b0,c9,c8],0x10000000000000000000000000000),
([c7,i8,d0,c5,a0,b0,c9,c8],0x1000000000000180000000000000000),
([d9,c6,d0,d3,a0,b0,c9,c8],0x1000070000000704000000002b800000000),
([d2,c6,d0,d3,a0,b0,c9,c8],0x1000070000000505000000003b00000000),
([c7,c6,d0,k4,a0,b0,c9,c8],0x100007018000000000001cb00003d00000000),
([k1,c6,c5,d3,a0,b0,c9,c8],0x1000006000000000002ad000000000000),
([d9,c6,c5,d3,a0,b0,c9,c8],0x100007000000000000000000000000),
([k1,c6,d0,d3,a0,b0,c0,c8],0x1000001d0000000000000005b800000000),
([i0,c6,d0,d3,a0,b0,c0,c8],0x1000001d0000000000000002ca00000000),
([d2,c6,c5,a0,y6,b0,c9,c8],0x10000000000000000000000000000),
([c7,c6,d0,c5,i6,b0,c9,c8],0x1000000000000180000038e00000000000),
([d2,c6,c5,a0,t7,e9,c0,c8],0x10000000001ad00002c8018000000006000000),
([d2,c6,c5,a0,i9,c9,c0,c8],0x10000000000000180000000000060000),
([d2,i8,c5,a0,b0,c9,c0,c8],0x10000000000000180000000000060000),
([d2,c6,c5,i6,b0,c9,c0,c8],0x1000000000000018000003e00000060000),
([d2,c6,c5,d3,b0,c9,i5,c8],0x100000000000000000000000060000),
([d9,c6,d0,a0,b0,c9,i5,c8],0x100000000000002aa000000000000000),
([d2,c6,d0,a0,b0,c9,i5,c8],0x100000000000007a000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D6 : List StD := ([
([c7,c5,d3,d5,f5,c9],0x10007003fb000002010188e0002),
([d4,d1,c5,d5,g9,c0],0x10005990000000002ab001fe0),
([c7,d1,c5,l8,i7,c9],0x102c9000000000059006c901ab0),
([d2,d1,c5,a0,i7,c9],0x10001ab079019a0000001aa00001e),
([e6,d1,c5,a0,i7,c9],0x103fa0059000000000001aa0),
([d4,d1,c5,a0,i7,c9],0x10005900000000000790),
([c7,c6,d0,j0,f9,c9],0x101cc00000006c00019c006cc019c0),
([d2,d1,c5,k2,b0,c9],0x10006be019b06be0000001aa00001e),
([e6,d1,c5,k2,b0,c9],0x106c8006c8000000000001aa0),
([d4,d1,c5,k2,b0,c9],0x100018880000000000019b0),
([c7,k5,d0,a0,f9,c9],0x100039800000006c01c90001c9059d),
([d9,d1,f6,a0,b0,c9],0x10003f801cb03f80000000000),
([d9,c6,f6,a0,b0,c9],0x10003f80188903f80000000000),
([d2,d1,f6,a0,b0,c9],0x10003eb04e03eb0000000000),
([d2,c6,f6,a0,b0,c9],0x10003eb04e03eb0000000000),
([d9,d1,a0,b0,c9,f2],0x10059b001cb0059b01cb02d059b000000),
([d9,c6,a0,f9,c9,c0],0x1003800700380188b0038000000),
([d9,c6,k3,b0,c9,c0],0x10059c0070059c0188a0059c000000),
([c7,c6,d0,j0,m9,c8],0x101a901a9001a90001a900001a900188c01a90),
([c7,k5,d0,a0,m9,c8],0x100002a90002a900002a90006cb2a906cb),
([e6,c6,c5,d3,i9,c8],0x1060060000000000060),
([e6,i8,c5,d3,b0,c8],0x1060060000000000060),
([d9,c6,a0,m9,f9,c8],0x105f00001b005f038f1b0005f05f05f005f),
([c7,k5,d0,j0,c0,c8],0x1038019900199001b01990006c01990199038c038c199038c),
([c7,c6,d0,g4,c9,c8],0x1006ce0302ac0180006cd006cd01010188d00),
([d2,d1,c5,g4,c0,c8],0x100004f002c8000003ed00300),
([e6,c6,c5,g4,c0,c8],0x100606000000000060606),
([d4,d1,c5,g4,c0,c8],0x100002bf0000000002bf03ed0),
([d2,f8,c5,g9,c0,c8],0x100004f0019a000003ec00300),
([d4,f8,c5,g9,c0,c8],0x1000058d00000000058d03ec0),
([c7,c5,l8,h7,c0,c8],0x1000038d0000000006ca06ca0),
([c7,c5,a0,h7,c9,c8],0x100000001ca00001ca0101ca006d),
([d2,g8,a0,f5,c0,c8],0x10200020006d003ee00200400),
([d2,c5,a0,h7,c0,c8],0x106d0006d0006d002006d006bd00),
([c7,c5,d5,h7,c0,c8],0x100000038d000001ca001ca006d),
([d4,c5,a0,h7,c0,c8],0x101ca0001ca0001ca0000001ca006d),
([d9,c6,j0,f9,c0,c8],0x103801da038019c00019c006c0019c001da01b019c),
([d9,k5,a0,f9,c0,c8],0x103800380001b01c900001c900006c),
([c7,c5,d3,a0,k6,f5,c9],0x10000059f07003fc0000000000000),
([d4,c5,d3,a0,k6,f5,c0],0x10000059a0003ef00000000001ff000),
([d4,d1,c5,a0,q5,g9,c0],0x1000001906bf00038a000000002ab058000),
([k1,c6,c5,d3,d5,b0,c9],0x1001d0000000000000000000),
([c7,c6,c5,q6,g4,c9,c0],0x100000006ce000000000060000),
([d9,d1,c6,a0,b0,c9,f2],0x1000000000003f903f9000000000),
([d9,d1,d0,a0,b0,c9,l7],0x100000001cb02d0000000000000),
([d2,d1,d0,a0,b0,c9,l7],0x100000004e00000000000000),
([c7,c6,d0,c5,g4,c9,c8],0x1000000002bf000038e000000000),
([c7,g8,c5,l9,f5,c0,c8],0x10000000000000059e0000000),
([c7,c5,l9,d3,f5,c9,c8],0x10059f0000070188f0000000000000),
([c7,c5,l9,d3,k6,c0,c8],0x1059f00000000000000059a00000),
([d2,c5,l9,d3,f5,c0,c8],0x10000000000000000004000),
([d4,c5,l9,d3,f5,c0,c8],0x10059a0000000000000000000),
([c7,c5,a0,k6,h7,c0,c8],0x1000000000038d00006d0000038b00),
([c7,c6,c5,z6,g4,c9,c8],0x1000002bf00000000000060000),
([c7,d1,c5,q6,g4,c0,c8],0x100000000004f0000000005800),
([c7,f8,c5,q5,g9,c0,c8],0x100000000004f0000000005800),
([d2,c6,c5,d3,i9,c9,c8],0x10000000000000000060000),
([d9,c6,d0,a0,i9,c9,c8],0x1000000002aa0000000000000),
([d2,c6,d0,a0,i9,c9,c8],0x100000000180000000000000),
([d2,i8,c5,d3,b0,c9,c8],0x10000000000000000060000),
([d9,i8,d0,a0,b0,c9,c8],0x1000000002aa0000000000000),
([d2,i8,d0,a0,b0,c9,c8],0x100000000180000000000000),
([d9,c6,k4,a0,b0,c9,c8],0x10000702aa0000001cb0000000000),
([d9,c6,d0,i6,b0,c9,c8],0x1000000002aa0000598000000000),
([d2,c6,d0,i6,b0,c9,c8],0x10000000018000058c000000000),
([d2,c6,c5,g4,c9,c0,c8],0x10000000001800003e000006000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D5 : List StD := ([
([c7,k5,d0,j0,c9],0x10000006c0199038c0199038c),
([d9,c6,j0,m9,c8],0x1001a9001a90001a901a9001a9),
([d9,k5,a0,m9,c8],0x100002a90002a90002a9),
([d9,k5,j0,c0,c8],0x1038019900199000199001b06c),
([z8,a0,f9,c0,c8],0x103800380001b06c000),
([c7,c5,a0,k6,h7,c9],0x10000058f00006d000000),
([d4,c5,a0,k6,h7,c0],0x10000058e00006d0001ca038b00),
([c7,c6,c5,z6,q6,c9],0x10000000000060000),
([d4,d1,c5,q6,g4,c0],0x100000038a0000002bf05800),
([d4,f8,c5,q5,g9,c0],0x100000038a00000058d05800),
([d9,c6,d0,g4,c9,c8],0x1000002aa0005980000000),
([d2,c6,d0,g4,c9,c8],0x1000002bf00058c0000000),
([c7,c5,l8,h7,c9,c8],0x10058f0003ea0000000000),
([d2,g8,l9,f5,c0,c8],0x10000000000000400),
([c7,c5,l8,k6,c0,c8],0x1058f000000000058e0000),
([d2,c5,l8,h7,c0,c8],0x100000000000006bd00),
([d4,c5,l8,h7,c0,c8],0x10058e0000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D4 : List StD := ([
([z9,a0,f9,c0],0x1038001b001c90),
([z8,j0,c0,c8],0x10380199006c00)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D3 : List StD := ([
([z9,j0,c0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D2 : List StD := []
theorem b18_I2 : LevelN false b18_T 2 b18_D2 := by intro s h; cases h
theorem b18_C3x0:lv false b18_T b18_t 2 b18_D2 b18_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I3 : LevelN false b18_T 3 b18_D3 := levelStep b18_B b18_W b18_I2 (chunks 24 b18_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C3x0
  ))
theorem b18_C4x0:lv false b18_T b18_t 3 b18_D3 b18_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I4 : LevelN false b18_T 4 b18_D4 := levelStep b18_B b18_W b18_I3 (chunks 24 b18_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C4x0
  ))
theorem b18_C5x0:lv false b18_T b18_t 4 b18_D4 b18_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I5 : LevelN false b18_T 5 b18_D5 := levelStep b18_B b18_W b18_I4 (chunks 24 b18_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C5x0
  ))
theorem b18_C6x0:lv false b18_T b18_t 5 b18_D5 b18_D6 0:=lF (by decide +kernel)
theorem b18_C6x1:lv false b18_T b18_t 5 b18_D5 b18_D6 1:=lF (by decide +kernel)
theorem b18_C6x2:lv false b18_T b18_t 5 b18_D5 b18_D6 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I6 : LevelN false b18_T 6 b18_D6 := levelStep b18_B b18_W b18_I5 (chunks 24 b18_D6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C6x0
  · exact b18_C6x1
  · exact b18_C6x2
  ))
theorem b18_C7x0:lv false b18_T b18_t 6 b18_D6 b18_D7 0:=lF (by decide +kernel)
theorem b18_C7x1:lv false b18_T b18_t 6 b18_D6 b18_D7 1:=lF (by decide +kernel)
theorem b18_C7x2:lv false b18_T b18_t 6 b18_D6 b18_D7 2:=lF (by decide +kernel)
theorem b18_C7x3:lv false b18_T b18_t 6 b18_D6 b18_D7 3:=lF (by decide +kernel)
theorem b18_C7x4:lv false b18_T b18_t 6 b18_D6 b18_D7 4:=lF (by decide +kernel)
theorem b18_C7x5:lv false b18_T b18_t 6 b18_D6 b18_D7 5:=lF (by decide +kernel)
theorem b18_C7x6:lv false b18_T b18_t 6 b18_D6 b18_D7 6:=lF (by decide +kernel)
theorem b18_C7x7:lv false b18_T b18_t 6 b18_D6 b18_D7 7:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I7 : LevelN false b18_T 7 b18_D7 := levelStep b18_B b18_W b18_I6 (chunks 24 b18_D7 8 (by omega) (by decide +kernel) (by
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
  ))
theorem b18_C8x0:lv false b18_T b18_t 7 b18_D7 b18_D8 0:=lF (by decide +kernel)
theorem b18_C8x1:lv false b18_T b18_t 7 b18_D7 b18_D8 1:=lF (by decide +kernel)
theorem b18_C8x2:lv false b18_T b18_t 7 b18_D7 b18_D8 2:=lF (by decide +kernel)
theorem b18_C8x3:lv false b18_T b18_t 7 b18_D7 b18_D8 3:=lF (by decide +kernel)
theorem b18_C8x4:lv false b18_T b18_t 7 b18_D7 b18_D8 4:=lF (by decide +kernel)
theorem b18_C8x5:lv false b18_T b18_t 7 b18_D7 b18_D8 5:=lF (by decide +kernel)
theorem b18_C8x6:lv false b18_T b18_t 7 b18_D7 b18_D8 6:=lF (by decide +kernel)
theorem b18_C8x7:lv false b18_T b18_t 7 b18_D7 b18_D8 7:=lF (by decide +kernel)
theorem b18_C8x8:lv false b18_T b18_t 7 b18_D7 b18_D8 8:=lF (by decide +kernel)
theorem b18_C8x9:lv false b18_T b18_t 7 b18_D7 b18_D8 9:=lF (by decide +kernel)
theorem b18_C8x10:lv false b18_T b18_t 7 b18_D7 b18_D8 10:=lF (by decide +kernel)
theorem b18_C8x11:lv false b18_T b18_t 7 b18_D7 b18_D8 11:=lF (by decide +kernel)
theorem b18_C8x12:lv false b18_T b18_t 7 b18_D7 b18_D8 12:=lF (by decide +kernel)
theorem b18_C8x13:lv false b18_T b18_t 7 b18_D7 b18_D8 13:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I8 : LevelN false b18_T 8 b18_D8 := levelStep b18_B b18_W b18_I7 (chunks 24 b18_D8 14 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C8x0
  · exact b18_C8x1
  · exact b18_C8x2
  · exact b18_C8x3
  · exact b18_C8x4
  · exact b18_C8x5
  · exact b18_C8x6
  · exact b18_C8x7
  · exact b18_C8x8
  · exact b18_C8x9
  · exact b18_C8x10
  · exact b18_C8x11
  · exact b18_C8x12
  · exact b18_C8x13
  ))
theorem b18_C9x0:lv false b18_T b18_t 8 b18_D8 b18_D9 0:=lF (by decide +kernel)
theorem b18_C9x1:lv false b18_T b18_t 8 b18_D8 b18_D9 1:=lF (by decide +kernel)
theorem b18_C9x2:lv false b18_T b18_t 8 b18_D8 b18_D9 2:=lF (by decide +kernel)
theorem b18_C9x3:lv false b18_T b18_t 8 b18_D8 b18_D9 3:=lF (by decide +kernel)
theorem b18_C9x4:lv false b18_T b18_t 8 b18_D8 b18_D9 4:=lF (by decide +kernel)
theorem b18_C9x5:lv false b18_T b18_t 8 b18_D8 b18_D9 5:=lF (by decide +kernel)
theorem b18_C9x6:lv false b18_T b18_t 8 b18_D8 b18_D9 6:=lF (by decide +kernel)
theorem b18_C9x7:lv false b18_T b18_t 8 b18_D8 b18_D9 7:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I9 : LevelN false b18_T 9 b18_D9 := levelStep b18_B b18_W b18_I8 (chunks 24 b18_D9 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C9x0
  · exact b18_C9x1
  · exact b18_C9x2
  · exact b18_C9x3
  · exact b18_C9x4
  · exact b18_C9x5
  · exact b18_C9x6
  · exact b18_C9x7
  ))
theorem b18_C10x0:lv false b18_T b18_t 9 b18_D9 b18_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I10 : LevelN false b18_T 10 b18_D10 := levelStep b18_B b18_W b18_I9 (chunks 24 b18_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C10x0
  ))
theorem b18_C11x0:lv false b18_T b18_t 10 b18_D10 b18_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I11 : LevelN false b18_T 11 b18_D11 := levelStep b18_B b18_W b18_I10 (chunks 24 b18_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C11x0
  ))
theorem b18_L : LowN false b18_R b18_T 12 := lowSearch b18_B b18_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b18_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b18_T
theorem graph_proper : proper graph := (baseOK_ok b18_B).prop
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
  have b := baseOK_ok b18_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b18_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b18_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340181778908945295481214060621379665920 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 2]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.and, [8, 6]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.and, [17, 14]⟩]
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
  exact excludes b18_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b9_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_109390__k12

theorem PEqualNP.Outside.V_meta_109390__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340181778908945295481214060621379665920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340181778908945295481214060621379665920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_109390__k12.wg, 18⟩, PEqualNP.Outside.V_meta_109390__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_109390__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_109390__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
