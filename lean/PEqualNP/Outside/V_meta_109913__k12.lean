import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109913__k12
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
  bif Nat.blt i 178 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 179 then (match t.seps[i-178]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 193 then (match t.kws[i-179]? with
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
  | i::l,c => bif Nat.blt i 178 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 179 then (match t.seps[i-178]? with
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
    cases h1 : Nat.blt i 178
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 179
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-178]? with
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
      cases h1 : Nat.blt i 178
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 179
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 193
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-179]? with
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
          cases hg : t.seps[i-178]? with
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
    (fun i _ ih c => bi (Nat.blt i 178)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 179)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 178))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 178)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 179)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 178))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 178 = i - 178 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-178]? <;> rfl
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
  bi (Nat.blt i 193) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 193
  · have g : ¬ i < 193 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 178 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 179 = false := by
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

def c0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c5:=0xcccccccccccccccccccccccccccccccc
def c6:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def a0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def b0:=0xffff0000ffff0000ffff0000ffff0000
def c7:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def x2:=oA c5 c0
def x3:=oO c5 c0
def x5:=oD c5 c0
def x4:=oD c0 c5
def l8:=oA c6 c0
def x6:=oO c6 c0
def x8:=oD c6 c0
def x7:=oD c0 c6
def r5:=oA c6 c5
def k1:=oO c6 c5
def o9:=oD c6 c5
def u4:=oD c5 c6
def n0:=oA a0 c0
def F0:=oO a0 c0
def x9:=oD a0 c0
def k8:=oD c0 a0
def n8:=oA a0 c5
def f6:=oO a0 c5
def k9:=oD a0 c5
def l9:=oD c5 a0
def k2:=oA a0 c6
def q1:=oO a0 c6
def k3:=oD a0 c6
def f3:=oD c6 a0
def d1:=oA b0 c0
def i0:=oD b0 c0
def q3:=oD c0 b0
def d0:=oA b0 c5
def q4:=oO b0 c5
def e8:=oD b0 c5
def p0:=oD c5 b0
def d2:=oA b0 c6
def g8:=oO b0 c6
def m0:=oD b0 c6
def z8:=oD c6 b0
def e3:=oA b0 a0
def e5:=oO b0 a0
def d7:=oD b0 a0
def e7:=oD a0 b0
def p9:=oA c7 c0
def v1:=oO c7 c5
def i8:=oD c7 c5
def d4:=oA c7 c6
def f9:=oO c7 c6
def j5:=oD c6 c7
def g4:=oA c7 a0
def e4:=oO c7 a0
def d3:=oD c7 a0
def f8:=oD a0 c7
def d9:=oA c7 b0
def i3:=oO c7 b0
def m5:=oD b0 c7
def m6:=oA c8 c0
def d5:=oA c8 c6
def j7:=oO c8 c6
def e6:=oA c8 b0
def l4:=oO c8 b0
def d6:=oA c8 c7
def d8:=oO c8 c7
def I2:=oD x3 x2
def F3:=oO x5 c6
def F4:=oD c6 x5
def F1:=oO x4 c6
def F2:=oD c6 x4
def X1:=oA l8 b0
def D3:=oA l8 c8
def p8:=oO l8 x2
def G8:=oO l8 x4
def G9:=oD x6 x5
def I3:=oD x6 l8
def F7:=oO x8 c5
def F8:=oD c5 x8
def G7:=oD x3 x8
def F5:=oO x7 c5
def F6:=oD c5 x7
def H0:=oO x7 x2
def M3:=oO r5 a0
def z9:=oO r5 b0
def M4:=oD b0 r5
def C0:=oA k1 a0
def S4:=oO k1 a0
def C1:=oD k1 a0
def S5:=oD a0 k1
def C2:=oA k1 b0
def S6:=oO k1 b0
def C3:=oD k1 b0
def S7:=oD b0 k1
def N1:=oD k1 r5
def F9:=oO n0 c5
def G0:=oD c5 n0
def G1:=oO n0 c6
def G2:=oD c6 n0
def I4:=oA n0 b0
def u5:=oO n0 b0
def I5:=oD n0 b0
def y4:=oD b0 n0
def H5:=oO n0 x2
def r7:=oO n0 x4
def q2:=oO n0 l8
def G3:=oA F0 c5
def G4:=oD F0 c5
def G5:=oA F0 c6
def G6:=oD F0 c6
def H1:=oA F0 x3
def H7:=oA F0 x6
def H6:=oO x9 x5
def I0:=oO x9 x8
def r6:=oD c5 k8
def I6:=oA k8 b0
def u6:=oO k8 b0
def I7:=oD k8 b0
def u7:=oD b0 k8
def s7:=oO k8 x2
def H2:=oO k8 x4
def H8:=oO k8 x7
def H3:=oO n8 c6
def H4:=oD c6 n8
def I8:=oA n8 b0
def y8:=oO n8 b0
def I9:=oD n8 b0
def J0:=oD b0 n8
def I1:=oO n8 r5
def y0:=oA f6 c6
def y1:=oD f6 c6
def S8:=oA f6 b0
def S9:=oO f6 b0
def T0:=oD f6 b0
def T1:=oD b0 f6
def v2:=oA f6 c7
def N2:=oD f6 c7
def B4:=oD c7 f6
def y2:=oA f6 k1
def U1:=oD f6 o9
def T2:=oO k9 c6
def T3:=oA k9 b0
def C4:=oO k9 b0
def T4:=oD k9 b0
def C5:=oD b0 k9
def N3:=oO k9 c7
def N4:=oD c7 k9
def y3:=oO k9 o9
def J1:=oA l9 b0
def y9:=oO l9 b0
def J2:=oD l9 b0
def z0:=oD b0 l9
def H9:=oO l9 u4
def A3:=oD b0 k2
def A4:=oO k2 c7
def A5:=oD c7 k2
def C8:=oA q1 b0
def T8:=oO q1 b0
def T9:=oD q1 b0
def U0:=oD b0 q1
def U2:=oA k3 b0
def C9:=oO k3 b0
def U3:=oD k3 b0
def U4:=oD b0 k3
def v4:=oA f3 b0
def A6:=oA f3 c7
def N7:=oD f3 c7
def y5:=oD c5 d1
def u8:=oO d1 a0
def y6:=oD a0 d1
def W8:=oO d1 c7
def X5:=oA d1 c8
def W9:=oO d1 c8
def s8:=oO d1 x2
def w2:=oO d1 l8
def g0:=oO d1 n0
def J5:=oO d1 k8
def O5:=oO d1 k2
def p4:=oO i0 x9
def y7:=oO q3 a0
def u9:=oD a0 q3
def z1:=oO q3 x4
def t0:=oO q3 l8
def J7:=oO q3 n0
def h8:=oO q3 k8
def M5:=oO d0 c6
def M6:=oD c6 d0
def v0:=oO d0 a0
def J3:=oD a0 d0
def N0:=oO d0 r5
def h9:=oO d0 n8
def J6:=oO d0 l9
def M7:=oA q4 c6
def A0:=oD q4 c6
def C6:=oA q4 a0
def T5:=oD q4 a0
def M8:=oA q4 k1
def U6:=oD q4 o9
def g6:=oA q4 f6
def U9:=oD q4 k9
def T6:=oO e8 c6
def C7:=oO e8 a0
def T7:=oD a0 e8
def A1:=oO e8 o9
def U7:=oD f6 e8
def i7:=oO e8 k9
def J4:=oO p0 a0
def z2:=oD a0 p0
def M9:=oO p0 u4
def J8:=oO p0 n8
def j3:=oO p0 l9
def p5:=oO d2 a0
def k4:=oA d2 c7
def g9:=oO d2 c7
def N8:=oD d2 c7
def n9:=oD c7 d2
def j8:=oA d2 c8
def m7:=oO d2 c8
def f4:=oO d2 k2
def s9:=oA g8 a0
def U5:=oD g8 a0
def X2:=oA g8 c7
def X3:=oA g8 c8
def j4:=oA g8 q1
def V0:=oD g8 k3
def D0:=oO m0 a0
def D1:=oD a0 m0
def U8:=oD q1 m0
def l0:=oO m0 k3
def A9:=oO z8 k2
def g7:=oO z8 f3
def p3:=oO e3 c0
def s0:=oA e3 c7
def O1:=oO e3 c7
def A8:=oD c7 e3
def z3:=oD l8 e3
def L7:=oD x8 e3
def z4:=oD r5 e3
def L8:=oD o9 e3
def z5:=oA e5 l8
def L9:=oA e5 x8
def z6:=oA e5 r5
def M0:=oA e5 o9
def n4:=oD e5 e3
def j0:=oA d7 c7
def B0:=oO d7 c7
def B1:=oD d7 c7
def B2:=oD c7 d7
def X0:=oO p9 c8
def Y5:=oO p9 d2
def N5:=oA v1 c6
def A2:=oD v1 a0
def k6:=oA v1 k1
def O2:=oA v1 f6
def e9:=oA v1 q4
def N6:=oD c6 i8
def v3:=oO i8 a0
def N9:=oD k1 i8
def v5:=oO i8 k9
def P1:=oO i8 k2
def k5:=oO d4 c0
def A7:=oD c0 d4
def i9:=oO d4 a0
def q7:=oO d4 b0
def q5:=oD b0 d4
def w3:=oA d4 c8
def j9:=oO d4 c8
def O7:=oD f6 d4
def e0:=oO d4 k2
def v7:=oO d4 d1
def D8:=oO d4 d0
def w6:=oO d4 d2
def B5:=oO d4 z8
def Q0:=oD d7 d4
def X4:=oA f9 b0
def m8:=oA f9 c8
def D6:=oO f9 c8
def r8:=oO j5 a0
def O0:=oD b0 j5
def O8:=oD f6 j5
def O3:=oO j5 k2
def p6:=oO j5 f3
def r9:=oO j5 z8
def Q2:=oD d7 j5
def j1:=oD b0 g4
def s2:=oO g4 d1
def Q7:=oD d1 g4
def Q8:=oD e8 g4
def p7:=oD e4 c6
def g5:=oA e4 b0
def B7:=oD e4 d2
def k7:=oA e4 e5
def P2:=oD e4 i8
def s4:=oD e4 g4
def O4:=oD b0 d3
def P8:=oD d3 d2
def v6:=oD e5 d3
def B3:=oD b0 f8
def s1:=oO f8 e7
def P3:=oO f8 i8
def j6:=oD c5 d9
def w5:=oA d9 c8
def o0:=oO d9 c8
def P5:=oO d9 k2
def P4:=oD d9 k2
def Q3:=oO d9 j5
def R0:=oO d9 f8
def k0:=oA i3 c8
def D7:=oO i3 c8
def Q1:=oO m5 d4
def D2:=oO m6 c7
def q0:=oO m6 d1
def Z0:=oO m6 d2
def D5:=oO m6 p9
def Z1:=oO m6 d4
def Z2:=oO m6 d9
def i4:=oO d5 c5
def w4:=oO d5 b0
def i5:=oO d5 c7
def Y1:=oO d5 d1
def q8:=oO d5 d0
def h7:=oO d5 d2
def Y6:=oO d5 p9
def c9:=oO d5 d4
def a04:=oO d5 d9
def a05:=oA d5 i3
def D4:=oA j7 b0
def f5:=oA j7 c7
def X6:=oA j7 g8
def f7:=oA j7 f9
def a06:=oA j7 i3
def t7:=oO e6 c0
def n5:=oO e6 c7
def Y7:=oO e6 p9
def Z8:=oO e6 d4
def Z9:=oA e6 f9
def j2:=oO e6 d9
def l5:=oA l4 a0
def o5:=oA l4 c7
def a0e:=oA l4 d4
def a01:=oA l4 f9
def f2:=oA l4 i3
def o6:=oO d6 c0
def m9:=oO d6 c5
def Y2:=oO d6 d1
def l6:=oO d6 d0
def E0:=oO d6 d2
def a0f:=oA d8 l8
def X9:=oO d8 d1
def t8:=oA d8 d2
def Z4:=oO d8 d2
def Z7:=oA d8 g8
def X7:=oO X1 d4
def Y0:=oO X1 d5
def E2:=oO D3 d1
def Y8:=oO D3 d4
def O9:=oO M3 d4
def P0:=oO M3 j5
def V7:=oO C0 e3
def V5:=oA S4 b0
def V6:=oD S4 b0
def V9:=oA S4 g8
def V8:=oO C1 d7
def W6:=oO S5 e8
def t9:=oA C2 v1
def W7:=oA S6 f6
def W3:=oO S7 k3
def J9:=oO G0 p0
def K0:=oO G2 z8
def K1:=oA u5 c5
def V1:=oD u5 c5
def K2:=oA u5 c6
def M2:=oO I5 x4
def L3:=oO r7 d1
def L2:=oO r7 q3
def V3:=oA G6 e5
def v9:=oO H7 d4
def M1:=oD r6 d1
def K4:=oO r6 d0
def K3:=oO r6 p0
def K5:=oD c6 I7
def V2:=oO u7 c6
def L5:=oD s7 e3
def K8:=oO H2 q3
def s5:=oD H8 d4
def K9:=oO H4 z8
def L0:=oA y8 c0
def L1:=oA y8 c6
def O6:=oD c7 y0
def W0:=oO y1 m0
def R7:=oD e4 v2
def Q9:=oO y2 d4
def W5:=oA U1 q4
def W2:=oA T2 g8
def W4:=oO y3 e8
def L4:=oD c6 J2
def B6:=oA A4 b0
def Q5:=oD A5 z8
def B8:=oA C8 e4
def P6:=oD c7 v4
def P9:=oD e4 v4
def v8:=oO v4 d3
def R4:=oO A6 k3
def X8:=oA W8 c8
def Y9:=oO X5 d9
def V4:=oO u9 c5
def K6:=oD c5 u9
def K7:=oD c6 u9
def s3:=oA U9 v1
def L6:=oD c6 z2
def P7:=oA p5 c7
def q6:=oA p5 e4
def w0:=oD a0 k4
def D9:=oO k4 c8
def l7:=oO k4 d5
def E1:=oO k4 e6
def o8:=oO k4 d6
def S3:=oO k4 u8
def Z3:=oA g9 c8
def E5:=oO g9 d5
def a07:=oO g9 e6
def i6:=oA g9 d8
def w7:=oO j8 c0
def w8:=oO j8 c5
def q9:=oO j8 d0
def a0d:=oO j8 d4
def E3:=oO j8 d9
def a09:=oO m7 d4
def a0m:=oA m7 f9
def a00:=oO m7 d9
def w9:=oA s9 l4
def Z5:=oO X2 c8
def Z6:=oO X3 c7
def B9:=oO A9 d4
def w1:=oO g7 j5
def Q4:=oA O1 c6
def Q6:=oD c5 j0
def R1:=oD q1 j0
def R8:=oO j0 f8
def R2:=oD q1 B1
def Y3:=oA X0 c6
def Y4:=oA X0 b0
def r0:=oO k6 d5
def E4:=oO k6 d6
def R5:=oD e9 k2
def R6:=oD e9 g4
def R9:=oD e9 s0
def S0:=oD e9 j0
def n6:=oA k5 a0
def a0g:=oO q7 d5
def a03:=oA q7 l4
def a08:=oO q7 d6
def a0k:=oO w3 d0
def u3:=oA j9 f9
def R3:=oD v7 c5
def a0n:=oO v7 m6
def E9:=oO D8 d5
def a0h:=oO w6 d5
def a02:=oO m8 c5
def S2:=oD k7 s0
def S1:=oO j6 k4
def a0c:=oO w5 c6
def u2:=oO w5 d0
def a0a:=oO k0 c0
def a0b:=oO k0 c6
def E7:=oA D7 c0
def E8:=oA D7 a0
def a0q:=oA D7 w2
def a0r:=oA D7 s9
def a0p:=oO i4 k4
def a0l:=oA q8 c0
def a0i:=oO c9 X1
def E6:=oA f2 c5
def a0j:=oA X9 a0
def n7:=oO t8 d0
def a0u:=oO t8 l6
def a0o:=oO t9 w5
def s6:=oA v9 b0
def a0t:=oO i6 d0
def a0s:=oA a0n a0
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
def b0_d : List Nat := [193]
def b0_P : List Nat := []
noncomputable def b0_D5 : List StD := ([
([c0,c5,c6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D4 : List StD := ([
([k8,c0,c5,c6,a0],0x10000000000),
([l9,c0,c5,c6,a0],0x10000000000),
([f3,c0,c5,c6,a0],0x10000000000),
([x7,c0,c5,c6,a0],0x10000000000),
([u4,c0,c5,c6,a0],0x10000000000),
([k3,c0,c5,c6,a0],0x10000000000),
([x4,c0,c5,c6,a0],0x10000000000),
([o9,c0,c5,c6,a0],0x10000000000),
([k9,c0,c5,c6,a0],0x10000000000),
([x5,c0,c5,c6,a0],0x10000000000),
([x8,c0,c5,c6,a0],0x10000000000),
([x9,c0,c5,c6,a0],0x10000000000),
([x2,c0,c5,c6,a0],0x10000000000),
([l8,c0,c5,c6,a0],0x10000000000),
([n0,c0,c5,c6,a0],0x10000000000),
([c0,r5,c5,c6,a0],0x10000000000),
([c0,n8,c5,c6,a0],0x10000000000),
([c0,c5,x3,c6,a0],0x10000000000),
([c0,c5,k2,c6,a0],0x10000000000),
([c0,c5,c6,x6,a0],0x10000000000),
([c0,c5,c6,k1,a0],0x10000000000),
([c0,c5,c6,a0,F0],0x10000000000),
([c0,c5,c6,a0,f6],0x10000000000),
([c0,c5,c6,a0,q1],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D3 : List StD := ([
([f3,k3,c0,c5],0x1000000),
([l9,k9,c0,c6],0x1000000),
([k8,x9,c5,c6],0x1000000),
([x7,x8,c5,a0],0x1000000),
([G6,c0,c5,a0],0x1000000),
([y1,c0,c5,a0],0x1000000),
([H4,c0,c5,a0],0x1000000),
([G2,c0,c5,a0],0x1000000),
([c0,F4,c5,a0],0x1000000),
([c0,c5,F2,a0],0x1000000),
([c0,c5,G5,a0],0x1000000),
([c0,c5,y0,a0],0x1000000),
([x4,x5,c6,a0],0x1000000),
([H9,c0,c6,a0],0x1000000),
([G4,c0,c6,a0],0x1000000),
([y3,c0,c6,a0],0x1000000),
([G0,c0,c6,a0],0x1000000),
([F8,c0,c6,a0],0x1000000),
([c0,F6,c6,a0],0x1000000),
([c0,G3,c6,a0],0x1000000),
([c0,I1,c6,a0],0x1000000),
([H8,c5,c6,a0],0x1000000),
([H2,c5,c6,a0],0x1000000),
([H6,c5,c6,a0],0x1000000),
([I0,c5,c6,a0],0x1000000),
([H0,c5,c6,a0],0x1000000),
([G8,c5,c6,a0],0x1000000),
([H5,c5,c6,a0],0x1000000),
([q2,c5,c6,a0],0x1000000),
([G7,c5,c6,a0],0x1000000),
([G9,c5,c6,a0],0x1000000),
([c0,F5,c6,a0],0x1000000),
([c0,F7,c6,a0],0x1000000),
([c5,H1,c6,a0],0x1000000),
([c0,F9,c6,a0],0x1000000),
([x2,x3,c6,a0],0x1000000),
([c0,c5,F1,a0],0x1000000),
([c0,c5,F3,a0],0x1000000),
([c5,c6,H7,a0],0x1000000),
([c0,c5,G1,a0],0x1000000),
([l8,c5,x6,a0],0x1000000),
([c0,c6,y2,a0],0x1000000),
([c0,c5,H3,a0],0x1000000),
([c0,r5,k1,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
noncomputable def b0_D2 : List StD := ([
([I3,c5,a0],0x1000),
([I2,c6,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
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
def b1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b1_R : List Nat := [0, 1, 2]
def b1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := []
noncomputable def b1_D3 : List StD := ([
([c0,c5,c6],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D2 : List StD := []
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := by intro s h; cases h
theorem b1_C3x0:lv true b1_T b1_t 2 b1_D2 b1_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 24 b1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  ))
theorem b1_L : LowN true b1_R b1_T 4 := lowSearch b1_B b1_I3 (by decide +kernel)
def b2_T : Nat := 0xffe08000ffe08000ffe08000ffe08000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,5,21)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xf0f0f0f0,6,[0, 1, 3, 4]) := mkSlice (w:=4) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xf0f0f0f0,6,[0, 1, 3, 4]),(0x88888888,4,[2, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,0,2),(2,1,4)]),(0,[(0,0,3),(2,1,4)]),(0,[(2,1,2),(2,0,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(2,2,3),(3,2,3)])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7fe000007fe000007fe000007fe00000000000000000000000000000000000001f6080001f6080001f6080001f6080000000000000000000000000000000000001e0800001e0800001e0800001e0800000000000000000000000000000000000006080000060800000608000006080000000000000000000000000000000000000208000002080000020800000208000))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,193]
def b2_P : List Nat := [19,21,22,24,12,13,14,15,16,17,26,18,20,23,25]
noncomputable def b2_D7 : List StD := ([
([c0,c5,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D6 : List StD := ([
([q3,c0,c5,c6,a0,b0],0x1000000000000000),
([p0,c0,c5,c6,a0,b0],0x1000000500050000500),
([e7,c0,c5,c6,a0,b0],0x1000000000000000),
([k8,c0,c5,c6,a0,b0],0x1000000000000000),
([l9,c0,c5,c6,a0,b0],0x1000000000000000),
([d7,c0,c5,c6,a0,b0],0x1000000000000000),
([n0,c0,c5,c6,a0,b0],0x1000000000000000),
([d1,c0,c5,c6,a0,b0],0x1000000000000000),
([c0,n8,c5,c6,a0,b0],0x1000000000000000),
([c0,d0,c5,c6,a0,b0],0x1000000000000000),
([c0,c5,c6,e3,a0,b0],0x1000000000000000),
([c0,c5,c6,a0,b0,e5],0x1000060000006000060)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D5 : List StD := ([
([e7,d7,c0,c5,c6],0x101b01b00000000),
([g7,c0,c5,a0,b0],0x10000000000),
([j3,c0,c6,a0,b0],0x1000000200020),
([y5,c0,c6,a0,b0],0x100000018000180),
([c0,c5,f4,a0,b0],0x10000000000),
([c0,r6,c6,a0,b0],0x1000000700070),
([h8,c5,c6,a0,b0],0x1000000100010),
([z1,c5,c6,a0,b0],0x10000001a0001a0),
([c0,h9,c6,a0,b0],0x1000000400040),
([r7,c5,c6,a0,b0],0x100000019000190),
([g0,c5,c6,a0,b0],0x1000000300030),
([e7,d7,c0,c5,c6,a0],0x1000000000000000),
([d7,c0,c5,c6,e3,a0],0x1000000000000000),
([e7,d7,c0,c5,c6,b0],0x1000000000000000),
([k8,d7,c0,c5,c6,b0],0x1000000000000000),
([l9,d7,c0,c5,c6,b0],0x1000000000000000),
([d7,n0,c0,c5,c6,b0],0x1000000000000000),
([d7,c0,n8,c5,c6,b0],0x1000000000000000),
([e7,c0,c5,c6,e3,b0],0x1000000000000000),
([k8,c0,c5,c6,e3,b0],0x1000000000000000),
([l9,c0,c5,c6,e3,b0],0x1000000000000000),
([n0,c0,c5,c6,e3,b0],0x1000000000000000),
([c0,n8,c5,c6,e3,b0],0x1000000000000000),
([p0,l9,c0,c6,a0,b0],0x1000000000000000),
([y5,d1,c0,c6,a0,b0],0x1000000000000000),
([l9,c0,n8,c6,a0,b0],0x1000000000000000),
([k8,c0,r6,c6,a0,b0],0x1000000000000000),
([p0,c0,d0,c6,a0,b0],0x1000000000000000),
([c0,n8,d0,c6,a0,b0],0x1000000000000000),
([q3,k8,c5,c6,a0,b0],0x1000000000000000),
([k8,n0,c5,c6,a0,b0],0x1000000000000000),
([l9,r7,c5,c6,a0,b0],0x1000000000000000),
([q3,d1,c5,c6,a0,b0],0x1000000000000000),
([n0,d1,c5,c6,a0,b0],0x1000000000000000),
([I7,c0,c5,c6,a0,b0],0x1000000000000000),
([J2,c0,c5,c6,a0,b0],0x1000000000000000),
([I5,c0,c5,c6,a0,b0],0x1000000000000000),
([I9,c0,c5,c6,a0,b0],0x1000000000000000),
([I6,c0,c5,c6,a0,b0],0x1000000000000000),
([h8,c0,c5,c6,a0,b0],0x1000000000000000),
([J1,c0,c5,c6,a0,b0],0x1000000000000000),
([j3,c0,c5,c6,a0,b0],0x1000000000000000),
([J3,c0,c5,c6,a0,b0],0x1000000000000000),
([J0,c0,c5,c6,a0,b0],0x1000000000000000),
([y6,c0,c5,c6,a0,b0],0x1000000000000000),
([y4,c0,c5,c6,a0,b0],0x1000000000000000),
([I4,c0,c5,c6,a0,b0],0x1000000000000000),
([J7,c0,c5,c6,a0,b0],0x1000000000000000),
([J5,c0,c5,c6,a0,b0],0x1000000000000000),
([g0,c0,c5,c6,a0,b0],0x1000000000000000),
([c0,I8,c5,c6,a0,b0],0x1000000000000000),
([c0,J8,c5,c6,a0,b0],0x1000000000000000),
([z1,d0,c5,c6,a0,b0],0x1000000000000000),
([c0,J6,c5,c6,a0,b0],0x1000000000000000),
([c0,h9,c5,c6,a0,b0],0x1000000000000000),
([g7,c0,c5,e3,a0,b0],0x1000000000000000),
([j3,c0,c6,e3,a0,b0],0x10000002000000000),
([h8,c5,c6,e3,a0,b0],0x10000001000000000),
([c0,c5,c6,z2,a0,b0],0x1000000000000000),
([c0,c5,c6,u9,a0,b0],0x1000000000000000),
([c0,c5,c6,a0,y7,b0],0x1000000000000000),
([c0,c5,c6,a0,J4,b0],0x1000000000000000),
([c0,c5,c6,a0,z0,b0],0x1000000000000000),
([c0,c5,c6,a0,u7,b0],0x1000000000000000),
([c5,c6,e3,a0,p3,b0],0x100000000001c00000),
([c0,c5,c6,a0,u8,b0],0x1000000000000000),
([c0,c6,e3,a0,g6,b0],0x100000000001d00000),
([c0,c5,c6,a0,v0,b0],0x1000000000000000),
([c0,c5,c6,a0,b0,u6],0x1000000000000000),
([c0,c5,c6,a0,b0,y9],0x1000000000000000),
([c0,c5,c6,a0,b0,u5],0x1000000000000000),
([c0,c5,c6,a0,b0,y8],0x1000000000000000),
([e7,c0,c5,c6,a0,e5],0x1000000000000000),
([c0,c5,c6,e3,a0,e5],0x1000000000000000),
([d7,c0,c5,c6,b0,e5],0x1000000000000000),
([c0,c5,c6,e3,b0,e5],0x1000000000000000),
([i7,c0,c6,a0,b0,e5],0x100001f00000000000),
([c0,c5,f4,a0,b0,e5],0x1000000000000000),
([p4,c5,c6,a0,b0,e5],0x100001e00000000000),
([c0,h9,c6,a0,b0,e5],0x10000400000000000),
([g0,c5,c6,a0,b0,e5],0x10000300000000000),
([c0,c5,c6,a0,b0,e5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D4 : List StD := ([
([e7,d7,c0,c5,c6],0x10000000000),
([e7,n4,c0,c5,c6],0x10000000000),
([d7,n4,c0,c5,c6],0x10000000000),
([e7,c0,c5,f4,a0],0x10000000000),
([n4,c0,c5,c6,a0],0x10000000000),
([c0,c5,f4,e3,a0],0x10000000000),
([p0,c0,c6,a0,z0],0x10000000000),
([q3,c5,c6,a0,u7],0x10000000000),
([d7,c0,c5,f4,b0],0x10000000000),
([d7,c0,r6,c6,b0],0x10000000000),
([d7,c0,h9,c6,b0],0x10000000000),
([d7,r7,c5,c6,b0],0x10000000000),
([d7,g0,c5,c6,b0],0x10000000000),
([n4,c0,c5,c6,b0],0x10000000000),
([d7,c0,c5,c6,u6],0x10000000000),
([d7,c0,c5,c6,y9],0x10000000000),
([c0,c5,f4,e3,b0],0x10000000000),
([c0,r6,c6,e3,b0],0x10000000000),
([c0,h9,c6,e3,b0],0x10000000000),
([r7,c5,c6,e3,b0],0x10000000000),
([g0,c5,c6,e3,b0],0x10000000000),
([l9,c0,c6,z2,b0],0x10000000000),
([k8,c5,c6,u9,b0],0x10000000000),
([L8,g7,c0,a0,b0],0x10000000000),
([z4,g7,c0,a0,b0],0x10000000000),
([j3,g7,c0,a0,b0],0x10000000000),
([L7,g7,c5,a0,b0],0x10000000000),
([z3,g7,c5,a0,b0],0x10000000000),
([h8,g7,c5,a0,b0],0x10000000000),
([K7,c0,c5,a0,b0],0x10000000000),
([L6,c0,c5,a0,b0],0x10000000000),
([K9,c0,c5,a0,b0],0x10000000000),
([K0,c0,c5,a0,b0],0x10000000000),
([c0,c5,K2,a0,b0],0x10000000000),
([c0,c5,L1,a0,b0],0x10000000000),
([h8,j3,c6,a0,b0],0x10000000000),
([M0,c0,f4,a0,b0],0x10000000000),
([i7,c0,f4,a0,b0],0x10000000000),
([K6,c0,c6,a0,b0],0x10000000000),
([j3,c0,c6,a0,b0],0x10000000000),
([i7,g0,c6,a0,b0],0x10000000000),
([M1,c0,c6,a0,b0],0x10000000000),
([J9,c0,c6,a0,b0],0x10000000000),
([c0,z6,f4,a0,b0],0x10000000000),
([L9,c5,f4,a0,b0],0x10000000000),
([p4,c5,f4,a0,b0],0x10000000000),
([c0,h9,f4,a0,b0],0x10000000000),
([z5,c5,f4,a0,b0],0x10000000000),
([g0,c5,f4,a0,b0],0x10000000000),
([c0,c5,f4,a0,b0],0x10000000000),
([c0,c5,L4,a0,b0],0x10000000000),
([c0,c5,K5,a0,b0],0x10000000000),
([c0,K3,c6,a0,b0],0x10000000000),
([c0,K1,c6,a0,b0],0x10000000000),
([L5,c5,c6,a0,b0],0x10000000000),
([h8,c5,c6,a0,b0],0x10000000000),
([M2,c5,c6,a0,b0],0x10000000000),
([K8,c5,c6,a0,b0],0x10000000000),
([p4,h9,c6,a0,b0],0x10000000000),
([g0,h9,c6,a0,b0],0x10000000000),
([c0,h9,c6,a0,b0],0x10000000000),
([c0,K4,c6,a0,b0],0x10000000000),
([L2,c5,c6,a0,b0],0x10000000000),
([L0,c5,c6,a0,b0],0x10000000000),
([g0,c5,c6,a0,b0],0x10000000000),
([L3,c5,c6,a0,b0],0x10000000000),
([g7,c5,a0,p3,b0],0x10000000000),
([j3,c6,a0,p3,b0],0x10000000000),
([n0,c5,c6,u8,b0],0x10000000000),
([g7,c0,a0,g6,b0],0x10000000000),
([h8,c6,a0,g6,b0],0x10000000000),
([c0,n8,c6,v0,b0],0x10000000000),
([d1,c5,c6,a0,u5],0x10000000000),
([c0,d0,c6,a0,y8],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D3 : List StD := ([
([z3,z4,a0,b0],0x1000000),
([z5,z6,a0,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D2 : List StD := []
theorem b2_I2 : LevelN true b2_T 2 b2_D2 := by intro s h; cases h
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
theorem b2_C5x2:lv true b2_T b2_t 4 b2_D4 b2_D5 2:=lF (by decide +kernel)
theorem b2_C5x3:lv true b2_T b2_t 4 b2_D4 b2_D5 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 24 b2_D5 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  · exact b2_C5x1
  · exact b2_C5x2
  · exact b2_C5x3
  ))
theorem b2_C6x0:lv true b2_T b2_t 5 b2_D5 b2_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 24 b2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  ))
theorem b2_C7x0:lv true b2_T b2_t 6 b2_D6 b2_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I7 : LevelN true b2_T 7 b2_D7 := levelStep b2_B b2_W b2_I6 (chunks 24 b2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C7x0
  ))
theorem b2_L : LowN true b2_R b2_T 8 := lowSearch b2_B b2_I7 (by decide +kernel)
def b3_T : Nat := 0xffeeffa0e0c00000ffeeffa0e0c00000
def b3_R : List Nat := [0, 1, 2, 3, 4, 5]
def b3_E : List (Nat × Nat × Nat) := [(0,28,29),(1,20,22),(2,18,22),(3,21,29),(4,6,22),(5,5,37)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x3333333333333333,8,[2, 4, 0, 3, 5]) := mkSlice (w:=0) b3_B b2_B b2_L (by decide +kernel)
def b3_Z : List SliceD := [(0x3333333333333333,8,[2, 4, 0, 3, 5])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x1f2effa0000000001f2effa00000000000000000000000000000000000000000004e1f20e0c00000004e1f20e0c000000000000000000000000000000000000011005f0020c0000011005f0020c0000000000000000000000000000000000000010005a0e0c00000010005a0e0c00000000000000000000000000000000000000044012060c000000044012060c0000000000000000000000000000000000000002200a020400000002200a020400000))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := []
def b3_P : List Nat := [0]
noncomputable def b3_D8 : List StD := ([
([c0,c5,c6,a0,b0,c7],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D7 : List StD := []
theorem b3_I7 : LevelN true b3_T 7 b3_D7 := by intro s h; cases h
theorem b3_C8x0:lv true b3_T b3_t 7 b3_D7 b3_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I8 : LevelN true b3_T 8 b3_D8 := levelStep b3_B b3_W b3_I7 (chunks 24 b3_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C8x0
  ))
theorem b3_L : LowN true b3_R b3_T 9 := lowSearch b3_B b3_I8 (by decide +kernel)
def b4_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b4_B b1_B b1_L (by decide +kernel)
theorem b4_S1 : SliceN true b4_R b4_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b4_B b1_B b1_L (by decide +kernel)
theorem b4_S2 : SliceN true b4_R b4_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b4_B b1_B b1_L (by decide +kernel)
def b4_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x88888888,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,b4_S1,b4_S2,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fe000003fe000003fe000003fe00000000000000000000000000000000000001f20c0001f20c0001f20c0001f20c0000000000000000000000000000000000001e0c00001e0c00001e0c00001e0c000000000000000000000000000000000000060c0000060c0000060c0000060c0000000000000000000000000000000000000204000002040000020400000204000))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := [0,1,2,193]
def b4_P : List Nat := []
noncomputable def b4_D6 : List StD := ([
([c0,c5,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D5 : List StD := ([
([e7,c0,c5,c6,a0,b0],0x1000000000000000),
([d7,c0,c5,c6,a0,b0],0x1000000000000000),
([c0,c5,c6,e3,a0,b0],0x1000000000000000),
([c0,c5,c6,a0,b0,e5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
noncomputable def b4_D4 : List StD := ([
([e7,d7,c0,c5,c6],0x10000000000),
([g7,c0,c5,a0,b0],0x10000000000),
([j3,c0,c6,a0,b0],0x10000000000),
([c0,c5,f4,a0,b0],0x10000000000),
([c0,h9,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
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
def b5_T : Nat := 0xffecf800ffecf800ffecf800ffecf800
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0x22222222,4,[2, 3, 4]) := mkSlice (w:=1) b5_B b1_B b1_L (by decide +kernel)
theorem b5_S1 : SliceN true b5_R b5_T (0xa0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) b5_B b1_B b1_L (by decide +kernel)
def b5_Z : List SliceD := [(0x22222222,4,[2, 3, 4]),(0xa0a0a0a,4,[1, 3, 4])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,b5_S1,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(8,0)],0x1000ff001000ff001000ff001000000000000000000000000000000000000007ec000007ec000007ec000007ec0000000000000000000000000000000000001304f8001304f8001304f8001304f800000000000000000000000000000000000120780001207800012078000120780000000000000000000000000000000000004c1800004c1800004c1800004c18000000000000000000000000000000000000240800002408000024080000240800))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [0,1,193]
def b5_P : List Nat := []
noncomputable def b5_D6 : List StD := ([
([c0,c5,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D5 : List StD := ([
([e7,c0,c5,c6,a0,b0],0x1000000000000000),
([d7,c0,c5,c6,a0,b0],0x1000000000000000),
([c0,c5,c6,e3,a0,b0],0x1000000000000000),
([c0,c5,c6,a0,b0,e5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([e7,d7,c0,c5,c6],0x10000000000),
([l0,c0,c5,a0,b0],0x10000000000),
([i7,c0,c6,a0,b0],0x10000000000),
([h8,c5,c6,a0,b0],0x10000000000),
([g0,c5,c6,a0,b0],0x10000000000),
([c0,c6,a0,g6,b0],0x10000000000),
([c0,c5,a0,j4,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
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
def b6_T : Nat := 0xfffcf800fffcf800fffcf800fffcf800
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0x11111111,4,[2, 3, 4]) := mkSlice (w:=0) b6_B b1_B b1_L (by decide +kernel)
theorem b6_S1 : SliceN true b6_R b6_T (0x22222222,4,[2, 3, 4]) := mkSlice (w:=1) b6_B b1_B b1_L (by decide +kernel)
theorem b6_S2 : SliceN true b6_R b6_T (0xa0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) b6_B b1_B b1_L (by decide +kernel)
def b6_Z : List SliceD := [(0x11111111,4,[2, 3, 4]),(0x22222222,4,[2, 3, 4]),(0xa0a0a0a,4,[1, 3, 4])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,b6_S1,b6_S2,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7fc000007fc000007fc000007fc0000000000000000000000000000000000000304f8000304f8000304f8000304f800000000000000000000000000000000000030780000307800003078000030780000000000000000000000000000000000000c1800000c1800000c1800000c18000000000000000000000000000000000000040800000408000004080000040800))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := [0,1,2,193]
def b6_P : List Nat := []
noncomputable def b6_D6 : List StD := ([
([c0,c5,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D5 : List StD := ([
([e7,c0,c5,c6,a0,b0],0x1000000000000000),
([d7,c0,c5,c6,a0,b0],0x1000000000000000),
([c0,c5,c6,e3,a0,b0],0x1000000000000000),
([c0,c5,c6,a0,b0,e5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
noncomputable def b6_D4 : List StD := ([
([e7,d7,c0,c5,c6],0x10000000000),
([l0,c0,c5,a0,b0],0x10000000000),
([i7,c0,c6,a0,b0],0x10000000000),
([c0,c6,a0,g6,b0],0x10000000000),
([c0,c5,a0,j4,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
theorem b6_C4x0:lv true b6_T b6_t 3 b6_D3 b6_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 24 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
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
def b7_T : Nat := 0xfffceac0fffceac0fffceac0fffceac0
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0x550055,4,[1, 2, 4]) := mkSlice (w:=0) b7_B b1_B b1_L (by decide +kernel)
theorem b7_S1 : SliceN true b7_R b7_T (0xaa00aa,4,[1, 2, 4]) := mkSlice (w:=1) b7_B b1_B b1_L (by decide +kernel)
def b7_Z : List SliceD := [(0x550055,4,[1, 2, 4]),(0xaa00aa,4,[1, 2, 4])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,b7_S1,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,14),(0,12)],0x3150e0003150e0003150e0003150e00000000000000000000000000000000000c54cc000c54cc000c54cc000c54cc00000000000000000000000000000000000153c0000153c0000153c0000153c00000000000000000000000000000000000003142a0003142a0003142a0003142a0000000000000000000000000000000000003042c0003042c0003042c0003042c000000000000000000000000000000000000c40c0000c40c0000c40c0000c40c00000000000000000000000000000000000042a4000042a4000042a4000042a40))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := [0,1,193]
def b7_P : List Nat := []
noncomputable def b7_D6 : List StD := ([
([c0,c5,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D5 : List StD := ([
([p0,c0,c5,c6,a0,b0],0x1000000000000000),
([z8,c0,c5,c6,a0,b0],0x1000000000000000),
([u4,c0,c5,c6,a0,b0],0x1000000000000000),
([m0,c0,c5,c6,a0,b0],0x1000000000000000),
([o9,c0,c5,c6,a0,b0],0x1000000000000000),
([e8,c0,c5,c6,a0,b0],0x1000000000000000),
([c0,r5,c5,c6,a0,b0],0x1000000000000000),
([c0,d0,c5,c6,a0,b0],0x1000000000000000),
([c0,c5,d2,c6,a0,b0],0x1000000000000000),
([c0,c5,c6,k1,a0,b0],0x1000000000000000),
([c0,c5,c6,a0,b0,q4],0x1000000000000000),
([c0,c5,c6,a0,b0,g8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D4 : List StD := ([
([z8,m0,c0,c5,a0],0x10000000000),
([p0,e8,c0,c6,a0],0x10000000000),
([M4,c0,c5,c6,a0],0x10000000000),
([u4,o9,c0,a0,b0],0x10000000000),
([A0,c0,c5,a0,b0],0x10000000000),
([M6,c0,c5,a0,b0],0x10000000000),
([c0,c5,M7,a0,b0],0x10000000000),
([M9,c0,c6,a0,b0],0x10000000000),
([A1,c0,c6,a0,b0],0x10000000000),
([c0,N0,c6,a0,b0],0x10000000000),
([c0,c6,M8,a0,b0],0x10000000000),
([c0,c5,M5,a0,b0],0x10000000000),
([c0,r5,k1,a0,b0],0x10000000000),
([c0,c5,c6,M3,b0],0x10000000000),
([c0,c5,c6,v0,b0],0x10000000000),
([c0,c5,c6,p5,b0],0x10000000000),
([c0,c5,c6,a0,z9],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D3 : List StD := ([
([N1,c0,a0,b0],0x1000000),
([c0,k1,a0,z9],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D2 : List StD := []
theorem b7_I2 : LevelN true b7_T 2 b7_D2 := by intro s h; cases h
theorem b7_C3x0:lv true b7_T b7_t 2 b7_D2 b7_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := levelStep b7_B b7_W b7_I2 (chunks 24 b7_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C3x0
  ))
theorem b7_C4x0:lv true b7_T b7_t 3 b7_D3 b7_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 24 b7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  ))
theorem b7_C5x0:lv true b7_T b7_t 4 b7_D4 b7_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 24 b7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  ))
theorem b7_C6x0:lv true b7_T b7_t 5 b7_D5 b7_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 24 b7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  ))
theorem b7_L : LowN true b7_R b7_T 7 := lowSearch b7_B b7_I6 (by decide +kernel)
def b8_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b8_R : List Nat := [0, 1, 2, 3]
def b8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b8_B b1_B b1_L (by decide +kernel)
def b8_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D4 : List StD := ([
([c0,c5,c6,a0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D3 : List StD := []
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := by intro s h; cases h
theorem b8_C4x0:lv true b8_T b8_t 3 b8_D3 b8_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 24 b8_D4 1 (by omega) (by decide +kernel) (by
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
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := []
noncomputable def b9_D3 : List StD := ([
([c0,c5,c6,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D2 : List StD := []
theorem b9_I2 : LevelN true b9_T 2 b9_D2 := by intro s h; cases h
theorem b9_C3x0:lv true b9_T b9_t 2 b9_D2 b9_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I3 : LevelN true b9_T 3 b9_D3 := levelStep b9_B b9_W b9_I2 (chunks 24 b9_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C3x0
  ))
theorem b9_L : LowN true b9_R b9_T 4 := lowSearch b9_B b9_I3 (by decide +kernel)
def b10_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b10_R : List Nat := [0, 1, 2, 3]
def b10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b10_B b1_B b1_L (by decide +kernel)
def b10_Z : List SliceD := [(0xff,4,[0, 1, 2])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x17001700170017001700170017001700000000000000000000000000000000000160016001600160016001600160016000000000000000000000000000000000004800480048004800480048004800480000000000000000000000000000000000280028002800280028002800280028))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D4 : List StD := ([
([c0,c5,c6,a0],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D3 : List StD := []
theorem b10_I3 : LevelN true b10_T 3 b10_D3 := by intro s h; cases h
theorem b10_C4x0:lv true b10_T b10_t 3 b10_D3 b10_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I4 : LevelN true b10_T 4 b10_D4 := levelStep b10_B b10_W b10_I3 (chunks 24 b10_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C4x0
  ))
theorem b10_L : LowN true b10_R b10_T 5 := lowSearch b10_B b10_I4 (by decide +kernel)
def b11_T : Nat := 0xfffaffc0f8880000fffaffc0f8880000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5]
def b11_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,24,28),(3,20,28),(4,3,19),(5,6,38)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN true b11_R b11_T (0x5555555555555555,7,[1, 4, 2, 3, 5]) := mkSlice (w:=0) b11_B b4_B b4_L (by decide +kernel)
theorem b11_S1 : SliceN true b11_R b11_T (0xaaaaaaaaaaaaaaaa,7,[2, 1, 3, 5, 4]) := mkSlice (w:=1) b11_B b5_B b5_L (by decide +kernel)
theorem b11_S2 : SliceN true b11_R b11_T (0x3333333333333333,7,[0, 2, 4, 3, 5]) := mkSlice (w:=0) b11_B b4_B b4_L (by decide +kernel)
theorem b11_S3 : SliceN true b11_R b11_T (0xf0f0f0f0f0f0f0f0,7,[0, 1, 3, 4, 5]) := mkSlice (w:=4) b11_B b6_B b6_L (by decide +kernel)
theorem b11_S4 : SliceN true b11_R b11_T (0xffff0000ffff0000,7,[1, 2, 3, 0, 5]) := mkSlice (w:=16) b11_B b7_B b7_L (by decide +kernel)
theorem b11_S5 : SliceN true b11_R b11_T (0x4444444444444444,5,[4, 2, 3, 5]) := mkSlice (w:=2) b11_B b8_B b8_L (by decide +kernel)
theorem b11_S6 : SliceN true b11_R b11_T (0x2222222222222222,5,[2, 3, 4, 5]) := mkSlice (w:=1) b11_B b8_B b8_L (by decide +kernel)
theorem b11_S7 : SliceN true b11_R b11_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 5, 4]) := mkSlice (w:=1) b11_B b9_B b9_L (by decide +kernel)
theorem b11_S8 : SliceN true b11_R b11_T (0xaa00aa00aa00aa,5,[2, 1, 5, 4]) := mkSlice (w:=1) b11_B b8_B b8_L (by decide +kernel)
theorem b11_S9 : SliceN true b11_R b11_T (0x1111000011110000,4,[2, 3, 5]) := mkSlice (w:=16) b11_B b1_B b1_L (by decide +kernel)
theorem b11_S10 : SliceN true b11_R b11_T (0x1010101010101010,4,[3, 4, 5]) := mkSlice (w:=4) b11_B b1_B b1_L (by decide +kernel)
theorem b11_S11 : SliceN true b11_R b11_T (0xcccc0000cccc0000,5,[2, 3, 5, 0]) := mkSlice (w:=18) b11_B b10_B b10_L (by decide +kernel)
theorem b11_S12 : SliceN true b11_R b11_T (0xf000f000f000f0,5,[0, 1, 4, 5]) := mkSlice (w:=4) b11_B b8_B b8_L (by decide +kernel)
theorem b11_S13 : SliceN true b11_R b11_T (0xf0f00000f0f0000,4,[1, 3, 5, 0]) := mkSlice (w:=16) b11_B b9_B b9_L (by decide +kernel)
theorem b11_S14 : SliceN true b11_R b11_T (0xff000000ff0000,4,[1, 2, 5, 0]) := mkSlice (w:=16) b11_B b9_B b9_L (by decide +kernel)
theorem b11_S15 : SliceN true b11_R b11_T (0xff00ff00000000,4,[0, 1, 2, 4]) := mkSlice (w:=32) b11_B b9_B b9_L (by decide +kernel)
def b11_Z : List SliceD := [(0x5555555555555555,7,[1, 4, 2, 3, 5]),(0xaaaaaaaaaaaaaaaa,7,[2, 1, 3, 5, 4]),(0x3333333333333333,7,[0, 2, 4, 3, 5]),(0xf0f0f0f0f0f0f0f0,7,[0, 1, 3, 4, 5]),(0xffff0000ffff0000,7,[1, 2, 3, 0, 5]),(0x4444444444444444,5,[4, 2, 3, 5]),(0x2222222222222222,5,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,4,[1, 3, 5, 4]),(0xaa00aa00aa00aa,5,[2, 1, 5, 4]),(0x1111000011110000,4,[2, 3, 5]),(0x1010101010101010,4,[3, 4, 5]),(0xcccc0000cccc0000,5,[2, 3, 5, 0]),(0xf000f000f000f0,5,[0, 1, 4, 5]),(0xf0f00000f0f0000,4,[1, 3, 5, 0]),(0xff000000ff0000,4,[1, 2, 5, 0]),(0xff00ff00000000,4,[0, 1, 2, 4])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,b11_S2,b11_S3,b11_S4,b11_S5,b11_S6,b11_S7,b11_S8,b11_S9,b11_S10,b11_S11,b11_S12,b11_S13,b11_S14,b11_S15,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(7,[]),(5,[]),(15,[]),(12,[]),(10,[]),(13,[]),(4,[]),(2,[]),(3,[]),(11,[]),(9,[]),(0,[]),(1,[]),(3,[(3,0,3)]),(14,[]),(2,[(0,3,4)]),(0,[(1,3,4)]),(2,[(1,3,4)]),(4,[(1,2,4)]),(2,[(2,3,4)]),(0,[(3,3,4)]),(2,[(3,3,4)]),(4,[(3,2,4)]),(1,[(0,3,4)]),(3,[(0,3,4)]),(1,[(3,3,4)]),(3,[(2,3,4)]),(12,[(0,0,2)]),(0,[(0,3,4)]),(0,[(2,3,4)]),(12,[(3,0,2)]),(6,[]),(4,[(1,1,2)]),(4,[(1,1,4)]),(4,[(3,1,4)]),(3,[(1,0,4)]),(12,[(2,0,3)]),(2,[(0,3,4),(2,1,5)]),(2,[(0,3,4),(2,2,5)]),(0,[(1,3,4),(0,2,5)]),(2,[(1,3,4),(0,1,5)]),(8,[(3,0,2)]),(4,[(1,2,4),(3,1,5)]),(0,[(1,3,4),(0,1,5)]),(2,[(1,3,4),(0,2,5)]),(2,[(2,3,4),(3,3,4)]),(1,[(0,3,4),(1,1,5)]),(3,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(1,2,5)]),(3,[(0,3,4),(1,2,5)]),(8,[(0,0,2)]),(4,[(1,1,4),(3,2,5)]),(12,[(1,0,3)]),(12,[(1,0,3),(0,2,4)])]
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,24),(12,0),(0,28),(0,12),(0,23)],0x1f82bbc0f88000001f82bbc0f8800000000000000000000000000000000000005002f040788800005002f0407888000000000000000000000000000000000000f0727fc0f0000000f0727fc0f0000000000000000000000000000000000000000004000800000fff0004000800000000000000000000000000000000000000003f0277c0f80000003f0277c0f8000000000000000000000000000000000000000772ffc0000000000772ffc00000000000000000000000000000000000000000003a0740f8880000003a0740f88800000000000000000000000000000000000005003f007088000005003f007088000000000000000000000000000000000000005003c070080000005003c07008000000000000000000000000000000000000001000c018880000001000c01888000000000000000000000000000000000000000a004008880000000a004008880000))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,193]
def b11_P : List Nat := [15,23,19,12,28,25,13,17,32,21,24,48,14,22,18,51,40,46,47,39,41,26,50,16,20,38,49,27,43,44,31,30,33,34,35,36,54,52,53,29,37,42,45]
noncomputable def b11_D9 : List StD := ([
([c0,c5,c6,a0,b0,c7],0x10000000000047047047047047)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D8 : List StD := ([
([i0,c5,c6,a0,b0,c7],0x100001d001d00000040007),
([d1,c5,c6,a0,b0,c7],0x1000000000004040400),
([j5,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([f8,c0,c5,c6,a0,b0,c7],0x1010000003901390000000000000),
([m5,c0,c5,c6,a0,b0,c7],0x100003c003c000002e002e02e000003c002e),
([f3,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([d7,c0,c5,c6,a0,b0,c7],0x100000000000000001000100),
([d3,c0,c5,c6,a0,b0,c7],0x102002002001e01e201e01e01a01a001a01a0020001e01a),
([o9,c0,c5,c6,a0,b0,c7],0x100000000000000000000047),
([k9,c0,c5,c6,a0,b0,c7],0x100000000000000000000047),
([e8,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([i8,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,k2,c6,a0,b0,c7],0x100000000000000000000470),
([c0,c5,d2,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,d4,c6,a0,b0,c7],0x100000000000000000000470),
([c0,c5,c6,e3,a0,b0,c7],0x1000000000000000000000),
([c0,c5,c6,g4,a0,b0,c7],0x101000000000038013800000004700),
([c0,c5,c6,a0,f6,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,d9,b0,c7],0x100000006006060000001b001b01b01b0),
([c0,c5,c6,a0,b0,c7,v1],0x100000000000000004700000),
([c0,c5,c6,a0,b0,c7,e4],0x10030300030003001f01f01f301f01f0180180180018018)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D7 : List StD := ([
([f8,d3,c0,c5,c6,b0],0x1002a1000001002a000000),
([j1,c0,c5,c6,a0,c7],0x100002c000000010002c10),
([d1,c5,d2,c6,a0,c7],0x105000050000000000),
([p6,c0,c5,a0,b0,c7],0x100003a03a0000000000),
([c0,c5,e0,a0,b0,c7],0x100000002d02d02d02d0290290290029),
([c0,c6,y2,a0,b0,c7],0x1000000000000000),
([c0,c6,a0,O2,b0,c7],0x1000000000000000),
([c0,c6,a0,b0,e9,c7],0x100000001c0001c00000),
([m5,d7,c0,c5,c6,a0,c7],0x10000000000010000000000),
([f8,d3,c0,c5,c6,b0,c7],0x1010002a00000000000000000),
([f3,d3,c0,c5,c6,b0,c7],0x1000000000000000000000),
([d7,d3,c0,c5,c6,b0,c7],0x100000000200000000100000),
([d3,c0,c5,k2,c6,b0,c7],0x1000000000000000000000),
([m5,c0,c5,c6,a0,d9,c7],0x1000000000000000000000),
([d3,c0,c5,c6,e3,b0,c7],0x100020000000002000000000),
([j5,f3,c0,c5,a0,b0,c7],0x1000000000000000000000),
([d7,c0,c5,c6,g4,b0,c7],0x100000000000010000001000),
([f3,c0,c5,d2,a0,b0,c7],0x1000000000000000000000),
([j5,c0,c5,d4,a0,b0,c7],0x1000000000000000000000),
([j5,i0,c5,c6,a0,b0,c7],0x100001d001d000000000000000),
([f3,i0,c5,c6,a0,b0,c7],0x100001d0000000000003f00000),
([d3,i0,c5,c6,a0,b0,c7],0x100020000000000000020000),
([j5,d1,c5,c6,a0,b0,c7],0x1000000000000000000000),
([f8,d1,c5,c6,a0,b0,c7],0x1000005000000004800001000048),
([f3,d1,c5,c6,a0,b0,c7],0x100500000000000000500000),
([d3,d1,c5,c6,a0,b0,c7],0x10002002000000000000200001a),
([N7,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([B1,c0,c5,c6,a0,b0,c7],0x100000000000030000030000),
([N8,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([N2,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([r9,c0,c5,c6,a0,b0,c7],0x100006006000000000000000),
([v4,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([A6,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([j0,c0,c5,c6,a0,b0,c7],0x100000000000020000100000),
([j1,c0,c5,c6,a0,b0,c7],0x101000000012c0000100001000001),
([d3,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([A2,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([A8,c0,c5,c6,a0,b0,c7],0x1020000000000020000020000),
([q5,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([n9,c0,c5,c6,a0,b0,c7],0x104b000000000004b000000000),
([A3,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([A5,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([c0,N6,c5,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,N4,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,k2,d4,a0,b0,c7],0x1000000000000000000000),
([d1,c5,k2,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,O3,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,A9,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,y0,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,d2,d4,a0,b0,c7],0x1000000000000000000000),
([c0,c5,k4,c6,a0,b0,c7],0x1000000000000000000000),
([A7,c5,d4,c6,a0,b0,c7],0x100000000059000000000000),
([i0,c5,d4,c6,a0,b0,c7],0x100001d001d000000000000000),
([d1,c5,d4,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,B5,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,N5,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,e0,c6,a0,b0,c7],0x1000000000000000000000),
([c5,d4,c6,k5,a0,b0,c7],0x100000004c004c000000000000),
([c0,c5,c6,O4,a0,b0,c7],0x10000000000000000020000),
([d1,c5,c6,g4,a0,b0,c7],0x1000100100050500000000005800),
([c0,c5,c6,a0,r8,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,v6,b0,c7],0x10000000000000000020000),
([c0,c5,c6,a0,B2,b0,c7],0x1010101010000000000000101000),
([c0,c5,c6,a0,v3,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,v2,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,p5,b0,c7],0x10000049000000000000490000),
([c0,c5,c6,a0,i9,b0,c7],0x1000000000000000000000),
([j6,c0,c6,a0,d9,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,B3,b0,c7],0x10000000000000000010000),
([c0,c5,c6,a0,O0,b0,c7],0x100000006000600000000000),
([c0,c5,c6,a0,g5,b0,c7],0x1000003000000035b0000033e0000),
([c0,c6,a0,d9,b0,e9,c7],0x1000000000000001c000002b00),
([c0,c5,c6,a0,b0,k7,c7],0x1000000300002f00000000303b00),
([c0,c5,c6,a0,b0,c7,B0],0x100010000000000000001000),
([c0,c5,c6,a0,b0,c7,N3],0x1000000000000000000000),
([c0,c5,c6,a0,b0,c7,A4],0x1000000000000000000000),
([c0,c5,c6,a0,b0,c7,g9],0x10004a0000000000000004a000),
([c0,c5,c6,a0,b0,c7,O1],0x1003030000000000000003000),
([d3,c0,c5,c6,b0,c7,e4],0x1000000000000000000000),
([p7,c0,c5,a0,b0,c7,e4],0x1003d0000000005a0000000000),
([c0,c5,c6,g4,b0,c7,e4],0x1000000000000000000000),
([c0,c5,e0,a0,b0,c7,e4],0x1000000000002d000002900000),
([i0,c5,c6,a0,b0,c7,e4],0x1003000001d00000000000000),
([d1,c5,c6,a0,b0,c7,e4],0x1003000000030000000180001800),
([c0,c5,c6,a0,b0,c7,e4],0x1000000000000000000000),
([m5,f3,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000000),
([B1,d7,c0,c5,c6,a0,b0,c7],0x100000000000000001000000000000),
([j5,d7,c0,c5,c6,a0,b0,c7],0x100000000000000000000000000001),
([v4,d7,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000000),
([j0,d7,c0,c5,c6,a0,b0,c7],0x100000000000000001000000000000),
([B4,d3,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000000),
([A6,d3,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000001a0),
([j0,d3,c0,c5,c6,a0,b0,c7],0x10000000000000000000000100001e00),
([d7,d3,c0,c5,c6,a0,b0,c7],0x100000000000000000000001000000),
([d3,o9,c0,c5,c6,a0,b0,c7],0x10000000000000000000001a0000000),
([j5,e8,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000000),
([f8,e8,c0,c5,c6,a0,b0,c7],0x1000000003900000000000000000000),
([f3,e8,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000000),
([d3,e8,c0,c5,c6,a0,b0,c7],0x1000000001e00000000000000000000),
([j5,i8,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000000),
([f8,i8,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000000),
([f3,i8,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000000),
([d3,i8,c0,c5,c6,a0,b0,c7],0x10000000000000000000000000000),
([j5,c0,c5,N9,c6,a0,b0,c7],0x10000000000000000000000000000),
([e8,c0,c5,k2,c6,a0,b0,c7],0x1000000000000000000001900000000),
([i8,c0,c5,k2,c6,a0,b0,c7],0x1000000000000000000001900000000),
([d3,c0,c5,d2,c6,a0,b0,c7],0x10000000000000000000000000000),
([n9,c0,c5,d2,c6,a0,b0,c7],0x10000000000000000000000000000),
([m5,c0,c5,d4,c6,a0,b0,c7],0x1000000000000000000002e00000000),
([d7,c0,c5,d4,c6,a0,b0,c7],0x100000000000000000000000000100),
([d3,c0,c5,d4,c6,a0,b0,c7],0x1000000000000000000001a00000000),
([e8,c0,c5,d4,c6,a0,b0,c7],0x1000000000000000000001900000000),
([i8,c0,c5,d4,c6,a0,b0,c7],0x1000000000000000000001900000000),
([m5,c0,c5,B5,c6,a0,b0,c7],0x1000000000000000000002e00000000),
([c0,c5,d4,c6,k6,a0,b0,c7],0x10000000000000000000000000000),
([e8,c0,c5,c6,g4,a0,b0,c7],0x100000000000038000000019000000000),
([i8,c0,c5,c6,g4,a0,b0,c7],0x1000000000000000000019000000000),
([j5,c0,c5,c6,a0,f6,b0,c7],0x10000000000000000000000000000),
([d3,c0,c5,c6,a0,f6,b0,c7],0x10000000000000000000000000000),
([c0,c5,d4,c6,a0,f6,b0,c7],0x10000000000000000000000000000),
([c0,c5,d2,c6,a0,p5,b0,c7],0x10000000000000000000000000000),
([c0,c5,d4,c6,a0,i9,b0,c7],0x10000000000000000000000000000),
([j5,c0,c5,c6,a0,d9,b0,c7],0x100000006000000000000000000000),
([f8,c0,c5,c6,a0,d9,b0,c7],0x1000000000000039000000000000000),
([r9,c0,c5,c6,a0,d9,b0,c7],0x100000000060000000000000000000),
([s1,c0,c5,c6,a0,d9,b0,c7],0x10000000000000000000000000000),
([f3,c0,c5,c6,a0,d9,b0,c7],0x10000000000000000000000000000),
([j0,c0,c5,c6,a0,d9,b0,c7],0x1020000000000000000000001000000),
([d3,c0,c5,c6,a0,d9,b0,c7],0x100000000000001e000000000000000),
([c0,c5,k2,c6,a0,d9,b0,c7],0x100000000006000000000000000001b0),
([c0,c5,k4,c6,a0,d9,b0,c7],0x100000000060000000000000000001b0),
([c0,c5,d4,c6,a0,d9,b0,c7],0x10000000000000000000000000001b0),
([c0,c5,c6,s0,a0,d9,b0,c7],0x10000000000000006000000000001b00),
([c0,c5,c6,g4,a0,d9,b0,c7],0x1000000000000000600038000000001b00),
([c0,c5,c6,a0,d9,b0,k7,c7],0x100300000000000000000000000000),
([f3,c0,c5,c6,a0,b0,c7,v1],0x10000000000000000000000000000),
([c0,c5,d4,c6,a0,b0,c7,v1],0x1000000000000000000000000000190),
([c0,c5,d2,c6,a0,b0,c7,g9],0x10000000000000000000000000000),
([d7,c0,c5,c6,a0,b0,c7,e4],0x100000000000000000000000100000),
([o9,c0,c5,c6,a0,b0,c7,e4],0x1000000000000000000000000000018),
([e8,c0,c5,c6,a0,b0,c7,e4],0x100000000000001f000000000000000),
([i8,c0,c5,c6,a0,b0,c7,e4],0x10000000000000000000000000000),
([v5,c0,c5,c6,a0,b0,c7,e4],0x10000000000000000000000000000),
([c0,c5,d2,c6,a0,b0,c7,e4],0x10000000000000000000000000000),
([c0,c5,d4,c6,a0,b0,c7,e4],0x1000000000000000000000000000180),
([c0,c5,e0,c6,a0,b0,c7,e4],0x1000000000000000000000000000180),
([c0,c5,c6,a0,f6,b0,c7,e4],0x10000000000000000000000000000),
([c0,c5,c6,a0,d9,b0,c7,e4],0x10000100000006000000001f000000000),
([c0,c5,c6,a0,g5,b0,c7,e4],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D6 : List StD := ([
([m5,c0,c5,c6,a0,B2],0x100000001000010000),
([f8,d3,d1,c5,c6,b0],0x1000000000000000),
([d3,s4,c0,c5,c6,b0],0x1000000000000000),
([f3,d1,c5,d2,a0,c7],0x105000000000050000),
([Q7,j1,c5,c6,a0,c7],0x10000000005000000),
([j1,d1,c5,c6,a0,c7],0x1000000000000000),
([d1,c5,d2,d4,a0,c7],0x1000000000000000),
([d3,c0,c5,e0,b0,c7],0x1000000000000000),
([v8,c0,c5,c6,b0,c7],0x1000000004e0000000),
([s4,c0,c5,c6,b0,c7],0x1000000000000000),
([d1,c5,c6,a0,g5,c7],0x100000000000003e00),
([p6,d1,c5,a0,b0,c7],0x1000000000000000),
([c0,c5,e0,g4,b0,c7],0x10000000000002800280),
([s5,c5,e0,a0,b0,c7],0x1000000000000000),
([i0,c5,e0,a0,b0,c7],0x100280000000000000),
([c0,c5,Q4,a0,b0,c7],0x1000000000000000),
([d1,c5,e0,a0,b0,c7],0x100000000000002900),
([c0,c5,e0,a0,b0,c7],0x1000000000000000),
([c0,c5,B9,a0,b0,c7],0x1000000000000000),
([c5,c6,O5,a0,b0,c7],0x1000000000000000),
([c5,c6,v7,a0,b0,c7],0x1000000000000000),
([c5,e0,v9,a0,b0,c7],0x100280000000000000),
([c5,c6,a0,s2,b0,c7],0x1000001000500500000),
([c0,c5,c6,q6,b0,c7],0x1000000000000000),
([c0,c5,k2,i9,b0,c7],0x1000000000000000),
([d3,c0,c5,c6,b0,B0],0x10000000010000000),
([f8,B4,d3,c0,c5,c6,b0],0x1000000000000000000000),
([f8,j0,d3,c0,c5,c6,b0],0x100000000000002a00000000),
([f8,d3,e8,c0,c5,c6,b0],0x1002a0000000000000000000),
([f8,d3,i8,c0,c5,c6,b0],0x1000000000000000000000),
([d3,n9,c0,c5,c6,a0,b0],0x1000000000000000000000),
([d3,c0,c5,c6,a0,v2,b0],0x1000000000000000000000),
([f8,d3,c0,c5,c6,d9,b0],0x1000002a0000000000000000),
([A8,c0,c5,c6,a0,d9,b0],0x1000000000000000000000),
([n9,c0,c5,c6,a0,d9,b0],0x1000000000000000000000),
([Q8,j1,c0,c5,c6,a0,c7],0x1000000000000002c0000000),
([j0,j1,c0,c5,c6,a0,c7],0x100000000000000000002c00),
([d7,q5,c0,c5,c6,a0,c7],0x1000000000000000000000),
([j1,e8,c0,c5,c6,a0,c7],0x1000000000000000000000),
([q5,e8,c0,c5,c6,a0,c7],0x1000000000000000000000),
([j1,i8,c0,c5,c6,a0,c7],0x1000000000000000000000),
([d3,d1,c5,d2,c6,a0,c7],0x1000000000000000000000),
([n9,d1,c5,d2,c6,a0,c7],0x1000000000000000000000),
([d1,c5,d2,c6,a0,p5,c7],0x1000000000000000000000),
([f3,d3,c0,c5,d2,b0,c7],0x1000000000000000000000),
([f3,d3,i0,c5,c6,b0,c7],0x100000000000000003f00000),
([f8,d3,d1,c5,c6,b0,c7],0x1000000000000000000000),
([f3,d3,d1,c5,c6,b0,c7],0x10000000000000000500000),
([s1,j0,c0,c5,c6,b0,c7],0x1000000000000000000000),
([v4,d3,c0,c5,c6,b0,c7],0x1000000000000000000000),
([f3,A2,c0,c5,c6,b0,c7],0x1000000000000000000000),
([d7,d3,c0,c5,c6,b0,c7],0x1000000000000000000000),
([d3,A3,c0,c5,c6,b0,c7],0x1000000000000000000000),
([d3,d1,c5,k2,c6,b0,c7],0x1000000000000000000000),
([d3,c0,c5,A9,c6,b0,c7],0x1000000000000000000000),
([v8,c0,c5,d2,c6,b0,c7],0x1000000000000000000000),
([d3,c0,c5,e0,c6,b0,c7],0x1000000000000000000000),
([m5,j6,c0,c6,a0,d9,c7],0x1000000000000000000000),
([j1,c0,c5,c6,a0,d9,c7],0x1000000002c0000000000000),
([q5,c0,c5,c6,a0,d9,c7],0x1000000000000000000000),
([d7,c0,c5,c6,a0,g5,c7],0x1000000000000000000000),
([p6,e8,c0,c5,a0,b0,c7],0x1000000000000000000000),
([p6,i8,c0,c5,a0,b0,c7],0x1000000000000000000000),
([p7,v5,c0,c5,a0,b0,c7],0x1000000000000000000000),
([j6,r9,c0,c6,a0,b0,c7],0x1000000000000000000000),
([j6,s1,c0,c6,a0,b0,c7],0x1000000000000000000000),
([j6,j0,c0,c6,a0,b0,c7],0x1000000000000000000000),
([j0,c0,Q6,c6,a0,b0,c7],0x1000000000000000000000),
([d7,c0,c5,e0,a0,b0,c7],0x1000000000000000000000),
([e8,c0,c5,e0,a0,b0,c7],0x1000000000000000000000),
([i8,c0,c5,e0,a0,b0,c7],0x1000000000000000000000),
([v5,c0,c5,e0,a0,b0,c7],0x1000000000000000000000),
([d7,c0,c5,B9,a0,b0,c7],0x1000000000000000000000),
([d3,d1,c5,c6,a0,b0,c7],0x1000000000000000000000),
([A5,d1,c5,c6,a0,b0,c7],0x1000000000000000000000),
([Q0,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([P8,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([j0,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([Q2,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([O7,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([n9,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([B7,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([O6,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([P4,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([Q5,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([P3,c0,c5,c6,a0,b0,c7],0x1000000000000000000000),
([c0,c5,P2,c6,a0,b0,c7],0x1000000000000000000000),
([j0,c0,s3,c6,a0,b0,c7],0x1000000000000000000000),
([d3,c0,s3,c6,a0,b0,c7],0x1000000000000000000000),
([j6,c0,k4,c6,a0,b0,c7],0x100000000000000019000000),
([c0,c5,c6,Q1,a0,b0,c7],0x1000000000000000000000),
([d7,c0,c5,c6,r8,b0,c7],0x1000000000000000000000),
([f3,c0,c5,c6,v6,b0,c7],0x1000000000000000000000),
([d7,c0,c5,c6,v6,b0,c7],0x1000000000000000000000),
([c0,c5,c6,P1,a0,b0,c7],0x1000000000000000000000),
([c0,c5,e0,Q9,a0,b0,c7],0x1000000000000000000000),
([c5,c6,k5,k6,a0,b0,c7],0x1000000000000000000000),
([j6,c0,c6,s0,a0,b0,c7],0x100000000000000190000000),
([i0,c5,c6,a0,r8,b0,c7],0x1000000000000000000000),
([d1,c5,c6,a0,r8,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,R1,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,P6,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,P9,b0,c7],0x1000000000000000000000),
([d3,c0,c5,c6,v3,b0,c7],0x1000000000000000000000),
([c0,c5,c6,g4,v3,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,P0,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,O8,b0,c7],0x1000000000000000000000),
([c0,c5,e0,a0,f6,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,B8,b0,c7],0x1000000000000000000000),
([d7,c0,c5,c6,p5,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,P7,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,q6,b0,c7],0x1000000000000000000000),
([d3,c0,c5,c6,i9,b0,c7],0x1000000000000000000000),
([c0,c5,d2,a0,i9,b0,c7],0x1000000000000000000000),
([c0,c5,e0,a0,i9,b0,c7],0x1000000000000000000000),
([A7,c5,c6,a0,i9,b0,c7],0x1000000000000000000000),
([i0,c5,c6,a0,i9,b0,c7],0x1000000000000000000000),
([d1,c5,c6,a0,i9,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,R2,b0,c7],0x1000000000000000000000),
([c5,c6,k5,a0,i9,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,O9,b0,c7],0x1000000000000000000000),
([c0,c5,c6,f6,i9,b0,c7],0x1000000000000000000000),
([w0,c0,c5,c6,d9,b0,c7],0x1000000000000000000000),
([d3,c0,c5,c6,B3,b0,c7],0x1000000000000000000000),
([d3,c0,c5,c6,g5,b0,c7],0x1000000000000000000000),
([p6,c0,c5,a0,d9,b0,c7],0x10000000003a000000000000),
([w1,c0,c5,a0,d9,b0,c7],0x1000000000000000000000),
([c0,c5,e0,a0,d9,b0,c7],0x100000000000002d00000000),
([c0,c5,c6,a0,B6,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,Q3,b0,c7],0x1000000000000000000000),
([p7,c0,c5,a0,g5,b0,c7],0x1000000000000000000000),
([c0,c5,c6,g4,g5,b0,c7],0x1000000000000000000000),
([c0,c5,e0,a0,g5,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,g5,b0,c7],0x1000000000000000000000),
([c0,c5,c6,a0,R0,b0,c7],0x1000000000000000000000),
([c0,c5,c6,q6,d9,b0,c7],0x10000000002f000000000000),
([m5,c0,c6,a0,d9,e9,c7],0x1000000000000000000000),
([j5,c0,c6,a0,b0,e9,c7],0x100000001c00000000000000),
([f8,c0,c6,a0,b0,e9,c7],0x1000000000000000000000),
([r9,c0,c6,a0,b0,e9,c7],0x1000000000000000000000),
([s1,c0,c6,a0,b0,e9,c7],0x1000000000000000000000),
([f3,c0,c6,a0,b0,e9,c7],0x1000000000000000000000),
([j0,c0,c6,a0,b0,e9,c7],0x1000000000000000000000),
([d3,c0,c6,a0,b0,e9,c7],0x1000000000000000000000),
([c0,k2,c6,a0,b0,e9,c7],0x100000000001c000000000002b),
([c0,k4,c6,a0,b0,e9,c7],0x10000000000000000000002b),
([c0,d4,c6,a0,b0,e9,c7],0x10000000000000000000002b),
([c0,c6,s0,a0,b0,e9,c7],0x10000000000000001c000002b0),
([c0,c6,g4,a0,b0,e9,c7],0x10000000000000001c000002b0),
([c0,c5,c6,a0,b0,P5,c7],0x100000000002f00000000000),
([j0,c0,c5,c6,b0,k7,c7],0x1000000000000000000000),
([d7,c0,c5,c6,b0,k7,c7],0x1000000000000000000000),
([d3,c0,c5,c6,b0,k7,c7],0x1000000000000000000000),
([c0,c5,c6,s0,b0,k7,c7],0x100000000002f0000000003b00),
([c0,c5,c6,g4,b0,k7,c7],0x100000000002f0000000003b00),
([j6,c0,c6,a0,b0,k7,c7],0x1000000000000000000000),
([c0,c5,c6,a0,b0,k7,c7],0x1000000000000000000000),
([c0,c6,a0,b0,e9,k7,c7],0x1000000000000000000000),
([n9,c0,c5,c6,a0,b0,e4],0x1000000000000000000000),
([c0,c5,c6,a0,v2,b0,e4],0x1000000000000000000000),
([d1,c5,c6,a0,b0,c7,A4],0x1000000000000000000000),
([d1,c5,d2,c6,a0,c7,g9],0x10050000000000000000000),
([d1,c5,d2,c6,a0,c7,e4],0x1000000000000000000000),
([d3,i0,c5,c6,b0,c7,e4],0x1000000000000000000000),
([d3,d1,c5,c6,b0,c7,e4],0x1000000000000000000000),
([d1,c5,c6,a0,g5,c7,e4],0x1000000000000000000000),
([p7,i0,c5,a0,b0,c7,e4],0x1000000000000000000000),
([p7,d1,c5,a0,b0,c7,e4],0x1003d0000000000000000000),
([d1,c5,c6,g4,b0,c7,e4],0x1000000000000000000000),
([s5,c5,e0,a0,b0,c7,e4],0x1000000000000000000000),
([i0,c5,e0,a0,b0,c7,e4],0x1000000000000000000000),
([d1,c5,e0,a0,b0,c7,e4],0x1000000000000000000000),
([d1,c5,c6,a0,b0,c7,e4],0x1000000000000000000000),
([c5,e0,v9,a0,b0,c7,e4],0x1000000000004f0000000000),
([c0,c5,c6,p5,b0,c7,e4],0x1000000000000000000000),
([c0,c6,a0,b0,e9,c7,e4],0x1000000000001c0000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D5 : List StD := ([
([c5,e0,s6,a0,c7],0x102800280000000),
([d3,s4,d1,c5,c6,b0],0x1000000000000000),
([R7,d3,c0,c5,c6,b0],0x1000000000000000),
([R8,d3,c0,c5,c6,b0],0x1000000000000000),
([f8,d3,c0,s3,c6,b0],0x1000000000000000),
([f8,d3,c0,c6,b0,e9],0x1000000000000000),
([f3,d3,d1,c5,d2,c7],0x1000000000000000),
([v8,d1,c5,d2,c6,c7],0x1000000000000000),
([j6,j1,c0,c6,a0,c7],0x1000000000000000),
([B7,d1,c5,c6,a0,c7],0x1000000000000000),
([j1,c0,s3,c6,a0,c7],0x1000000000000000),
([d1,c5,c6,a0,B8,c7],0x1000000000000000),
([d1,c5,d2,a0,i9,c7],0x1000000000000000),
([d3,d1,c5,c6,g5,c7],0x1000000000000000),
([j6,w0,c0,c6,b0,c7],0x1000000000000000),
([d3,s5,c5,e0,b0,c7],0x1000000000000000),
([d3,i0,c5,e0,b0,c7],0x1000000000000000),
([d3,d1,c5,e0,b0,c7],0x1000000000000000),
([s4,d1,c5,c6,b0,c7],0x1000000000000000),
([S2,c0,c5,c6,b0,c7],0x1000000000000000),
([d3,c5,e0,v9,b0,c7],0x1000000000000000),
([d1,c5,c6,a0,B6,c7],0x1000000000000000),
([p7,d1,c5,a0,g5,c7],0x1000000000000000),
([d1,c5,c6,g4,g5,c7],0x1000000000000000),
([d1,c5,e0,a0,g5,c7],0x1000000000000000),
([d1,c5,c6,a0,g5,c7],0x1000000000000000),
([j6,w1,c0,a0,b0,c7],0x1000000000000000),
([s5,c5,e0,g4,b0,c7],0x1000000000000000),
([d1,c5,e0,g4,b0,c7],0x1000000000000000),
([R6,c0,c6,a0,b0,c7],0x1000000000000000),
([R9,c0,c6,a0,b0,c7],0x1000000000000000),
([R5,c0,c6,a0,b0,c7],0x1000000000000000),
([c0,S1,c6,a0,b0,c7],0x1000000000000000),
([R3,c6,v7,a0,b0,c7],0x1000000000000000),
([c0,c6,S0,a0,b0,c7],0x1000000000000000),
([R4,c0,c5,i9,b0,c7],0x1000000000000000),
([j6,c0,c6,q6,b0,c7],0x1000000000000000),
([j1,c0,c6,a0,e9,c7],0x1000000000000000),
([q5,c0,c6,a0,e9,c7],0x1000000000000000),
([w0,c0,c6,b0,e9,c7],0x1000000000000000),
([p6,c0,a0,b0,e9,c7],0x1000000000000000),
([w1,c0,a0,b0,e9,c7],0x1000000000000000),
([c0,e0,a0,b0,e9,c7],0x1000000000000000),
([c0,c6,q6,b0,e9,c7],0x1000000000000000),
([j1,c0,c5,c6,k7,c7],0x1000000000000000),
([c5,e0,s6,a0,c7,e4],0x100000004d00000000),
([c5,c6,s2,b0,c7,e4],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D4 : List StD := ([
([d3,c5,e0,s6,c7],0x10000000000),
([c5,e0,s6,S3,c7],0x10000000000),
([c5,c6,s2,g5,c7],0x10000000000),
([c5,e0,s2,b0,c7],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D3 : List StD := []
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := by intro s h; cases h
theorem b11_C4x0:lv true b11_T b11_t 3 b11_D3 b11_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 24 b11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  ))
theorem b11_C5x0:lv true b11_T b11_t 4 b11_D4 b11_D5 0:=lF (by decide +kernel)
theorem b11_C5x1:lv true b11_T b11_t 4 b11_D4 b11_D5 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I5 : LevelN true b11_T 5 b11_D5 := levelStep b11_B b11_W b11_I4 (chunks 24 b11_D5 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C5x0
  · exact b11_C5x1
  ))
theorem b11_C6x0:lv true b11_T b11_t 5 b11_D5 b11_D6 0:=lF (by decide +kernel)
theorem b11_C6x1:lv true b11_T b11_t 5 b11_D5 b11_D6 1:=lF (by decide +kernel)
theorem b11_C6x2:lv true b11_T b11_t 5 b11_D5 b11_D6 2:=lF (by decide +kernel)
theorem b11_C6x3:lv true b11_T b11_t 5 b11_D5 b11_D6 3:=lF (by decide +kernel)
theorem b11_C6x4:lv true b11_T b11_t 5 b11_D5 b11_D6 4:=lF (by decide +kernel)
theorem b11_C6x5:lv true b11_T b11_t 5 b11_D5 b11_D6 5:=lF (by decide +kernel)
theorem b11_C6x6:lv true b11_T b11_t 5 b11_D5 b11_D6 6:=lF (by decide +kernel)
theorem b11_C6x7:lv true b11_T b11_t 5 b11_D5 b11_D6 7:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN true b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 24 b11_D6 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  · exact b11_C6x1
  · exact b11_C6x2
  · exact b11_C6x3
  · exact b11_C6x4
  · exact b11_C6x5
  · exact b11_C6x6
  · exact b11_C6x7
  ))
theorem b11_C7x0:lv true b11_T b11_t 6 b11_D6 b11_D7 0:=lF (by decide +kernel)
theorem b11_C7x1:lv true b11_T b11_t 6 b11_D6 b11_D7 1:=lF (by decide +kernel)
theorem b11_C7x2:lv true b11_T b11_t 6 b11_D6 b11_D7 2:=lF (by decide +kernel)
theorem b11_C7x3:lv true b11_T b11_t 6 b11_D6 b11_D7 3:=lF (by decide +kernel)
theorem b11_C7x4:lv true b11_T b11_t 6 b11_D6 b11_D7 4:=lF (by decide +kernel)
theorem b11_C7x5:lv true b11_T b11_t 6 b11_D6 b11_D7 5:=lF (by decide +kernel)
theorem b11_C7x6:lv true b11_T b11_t 6 b11_D6 b11_D7 6:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN true b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 24 b11_D7 7 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  · exact b11_C7x1
  · exact b11_C7x2
  · exact b11_C7x3
  · exact b11_C7x4
  · exact b11_C7x5
  · exact b11_C7x6
  ))
theorem b11_C8x0:lv true b11_T b11_t 7 b11_D7 b11_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN true b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 24 b11_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  ))
theorem b11_C9x0:lv true b11_T b11_t 8 b11_D8 b11_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I9 : LevelN true b11_T 9 b11_D9 := levelStep b11_B b11_W b11_I8 (chunks 24 b11_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C9x0
  ))
theorem b11_L : LowN true b11_R b11_T 10 := lowSearch b11_B b11_I9 (by decide +kernel)
def b12_T : Nat := 0xfffffffffcfca000f800000088000000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b12_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,56,60),(3,19,27),(4,11,27),(5,28,60),(6,13,77)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[2, 1, 3, 5, 4, 6]) := mkSlice (w:=1) b12_B b3_B b3_L (by decide +kernel)
theorem b12_S1 : SliceN true b12_R b12_T (0xff00ff00ff00ff00ff00ff00ff00ff00,10,[1, 0, 2, 5, 4, 6]) := mkSlice (w:=8) b12_B b11_B b11_L (by decide +kernel)
def b12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[2, 1, 3, 5, 4, 6]),(0xff00ff00ff00ff00ff00ff00ff00ff00,10,[1, 0, 2, 5, 4, 6])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0x7ffffff74fca00000000000000000000000000000000000000000000000000003035fff04fca000700000000000000000000000000000000000000000000000000003035cfc0000f8000000880000000000000000000000000000000000000000000003005ca000f80000008800000000000000000000000000000000000000000000003034a000780000000800000000000000000000000000000000000000000000000c0c2000180000008800000000000000000000000000000000000000000000000404a0000800000088000000))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [1,0]
noncomputable def b12_D10 : List StD := ([
([c0,c5,c6,a0,b0,c7,c8],0x10101010101010101010101010101010202020210202)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D9 : List StD := []
theorem b12_I9 : LevelN true b12_T 9 b12_D9 := by intro s h; cases h
theorem b12_C10x0:lv true b12_T b12_t 9 b12_D9 b12_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I10 : LevelN true b12_T 10 b12_D10 := levelStep b12_B b12_W b12_I9 (chunks 24 b12_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C10x0
  ))
theorem b12_L : LowN true b12_R b12_T 11 := lowSearch b12_B b12_I10 (by decide +kernel)
def b13_T : Nat := 0xffecf800ffecf800ffecf800ffecf800
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x55555555,4,[1, 2, 3, 4]) := mkSlice (w:=0) b13_B b9_B b9_L (by decide +kernel)
theorem b13_S1 : SliceN true b13_R b13_T (0x22222222,4,[2, 3, 4]) := mkSlice (w:=1) b13_B b1_B b1_L (by decide +kernel)
theorem b13_S2 : SliceN true b13_R b13_T (0xa0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) b13_B b1_B b1_L (by decide +kernel)
def b13_Z : List SliceD := [(0x55555555,4,[1, 2, 3, 4]),(0x22222222,4,[2, 3, 4]),(0xa0a0a0a,4,[1, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,b13_S1,b13_S2,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(8,0),(0,14)],0xc1ecc000c1ecc000c1ecc000c1ecc00000000000000000000000000000000000001000ff001000ff001000ff001000000000000000000000000000000000000007ec000007ec000007ec000007ec0000000000000000000000000000000000001304f8001304f8001304f8001304f800000000000000000000000000000000000120780001207800012078000120780000000000000000000000000000000000004c1800004c1800004c1800004c18000000000000000000000000000000000000240800002408000024080000240800))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := [0,1,2,193]
def b13_P : List Nat := []
noncomputable def b13_D7 : List StD := ([
([c0,c5,c6,a0,b0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D6 : List StD := ([
([q3,c0,c5,c6,a0,b0],0x1000000000000000),
([e7,c0,c5,c6,a0,b0],0x1000000000000000),
([k8,c0,c5,c6,a0,b0],0x1000000000000000),
([d7,c0,c5,c6,a0,b0],0x1000000000000000),
([k3,c0,c5,c6,a0,b0],0x1000000000000000),
([m0,c0,c5,c6,a0,b0],0x1000000000000000),
([k9,c0,c5,c6,a0,b0],0x1000000000000000),
([e8,c0,c5,c6,a0,b0],0x1000000000000000),
([n0,c0,c5,c6,a0,b0],0x1000000000000000),
([d1,c0,c5,c6,a0,b0],0x1000000000000000),
([c0,c5,c6,k1,a0,b0],0x1000000000000000),
([c0,c5,c6,e3,a0,b0],0x1000000000000000),
([c0,c5,c6,a0,f6,b0],0x1000000000000000),
([c0,c5,c6,a0,q1,b0],0x1000000000000000),
([c0,c5,c6,a0,b0,q4],0x1000000000000000),
([c0,c5,c6,a0,b0,g8],0x1000000000000000),
([c0,c5,c6,a0,b0,e5],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D5 : List StD := ([
([e7,d7,c0,c5,c6],0x10000000000),
([l0,c0,c5,a0,b0],0x10000000000),
([i7,c0,c6,a0,b0],0x10000000000),
([h8,c5,c6,a0,b0],0x10000000000),
([s7,c5,c6,a0,b0],0x10000000000),
([t0,c5,c6,a0,b0],0x10000000000),
([p8,c5,c6,a0,b0],0x10000000000),
([q2,c5,c6,a0,b0],0x10000000000),
([s8,c5,c6,a0,b0],0x10000000000),
([g0,c5,c6,a0,b0],0x10000000000),
([c0,c6,a0,g6,b0],0x10000000000),
([c0,c5,a0,j4,b0],0x10000000000),
([e7,d7,c0,c5,c6,a0],0x1000000000000000),
([d7,m0,c0,c5,c6,a0],0x1000000000000000),
([d7,c0,c5,c6,e3,a0],0x1000000000000000),
([e7,d7,c0,c5,c6,b0],0x1000000000000000),
([e7,k9,c0,c5,c6,b0],0x1000000000000000),
([e7,c0,c5,c6,e3,b0],0x1000000000000000),
([k3,m0,c0,c5,a0,b0],0x1000000000000000),
([k9,e8,c0,c6,a0,b0],0x1000000000000000),
([k9,s7,c5,c6,a0,b0],0x1000000000000000),
([m0,t0,c5,c6,a0,b0],0x1000000000000000),
([U3,c0,c5,c6,a0,b0],0x1000000000000000),
([T4,c0,c5,c6,a0,b0],0x1000000000000000),
([C3,c0,c5,c6,a0,b0],0x1000000000000000),
([e7,c0,c5,c6,a0,b0],0x1000000000000000),
([T0,c0,c5,c6,a0,b0],0x1000000000000000),
([T9,c0,c5,c6,a0,b0],0x1000000000000000),
([U0,c0,c5,c6,a0,b0],0x1000000000000000),
([T1,c0,c5,c6,a0,b0],0x1000000000000000),
([C1,c0,c5,c6,a0,b0],0x1000000000000000),
([d7,c0,c5,c6,a0,b0],0x1000000000000000),
([T5,c0,c5,c6,a0,b0],0x1000000000000000),
([U5,c0,c5,c6,a0,b0],0x1000000000000000),
([S5,c0,c5,c6,a0,b0],0x1000000000000000),
([S7,c0,c5,c6,a0,b0],0x1000000000000000),
([U2,c0,c5,c6,a0,b0],0x1000000000000000),
([y1,c0,c5,c6,a0,b0],0x1000000000000000),
([A0,c0,c5,c6,a0,b0],0x1000000000000000),
([l0,c0,c5,c6,a0,b0],0x1000000000000000),
([T3,c0,c5,c6,a0,b0],0x1000000000000000),
([y3,c0,c5,c6,a0,b0],0x1000000000000000),
([A1,c0,c5,c6,a0,b0],0x1000000000000000),
([i7,c0,c5,c6,a0,b0],0x1000000000000000),
([y6,c0,c5,c6,a0,b0],0x1000000000000000),
([y4,c0,c5,c6,a0,b0],0x1000000000000000),
([c0,T7,c5,c6,a0,b0],0x1000000000000000),
([c0,c5,U7,c6,a0,b0],0x1000000000000000),
([c0,c5,C5,c6,a0,b0],0x1000000000000000),
([c0,c5,U9,c6,a0,b0],0x1000000000000000),
([c0,c5,U1,c6,a0,b0],0x1000000000000000),
([c0,c5,U6,c6,a0,b0],0x1000000000000000),
([c0,c5,D1,c6,a0,b0],0x1000000000000000),
([c0,c5,c6,U8,a0,b0],0x1000000000000000),
([c0,c5,c6,U4,a0,b0],0x1000000000000000),
([c0,c5,c6,V0,a0,b0],0x1000000000000000),
([c0,c5,c6,T2,a0,b0],0x1000000000000000),
([c0,c5,c6,T6,a0,b0],0x1000000000000000),
([c0,c5,c6,C0,a0,b0],0x1000000000000000),
([c0,c5,c6,C2,a0,b0],0x1000000000000000),
([k3,c0,c5,k1,a0,b0],0x1000000000000000),
([e8,c0,c6,k1,a0,b0],0x1000000000000000),
([p8,c5,c6,k1,a0,b0],0x1000000000000000),
([g7,c0,c5,e3,a0,b0],0x1000000000000000),
([j3,c0,c6,e3,a0,b0],0x1000000000000000),
([h8,c5,c6,e3,a0,b0],0x1000000000000000),
([c0,c5,c6,e3,a0,b0],0x1000000000000000),
([c0,c5,c6,u9,a0,b0],0x1000000000000000),
([c0,c5,c6,C6,a0,b0],0x1000000000000000),
([c0,c5,c6,s9,a0,b0],0x1000000000000000),
([c0,c5,c6,a0,y7,b0],0x1000000000000000),
([c0,c5,c6,a0,D0,b0],0x1000000000000000),
([c0,c5,c6,a0,C7,b0],0x1000000000000000),
([c0,c5,c6,a0,u7,b0],0x1000000000000000),
([c5,c6,e3,a0,p3,b0],0x1000000000000000),
([c0,c5,c6,a0,u8,b0],0x1000000000000000),
([c0,c5,c6,a0,S8,b0],0x1000000000000000),
([c0,c5,c6,a0,g6,b0],0x1000000000000000),
([c0,c6,e3,a0,g6,b0],0x1000000000000000),
([e7,c0,c5,c6,f6,b0],0x1000000000000000),
([k9,c0,c6,a0,f6,b0],0x1000000000000000),
([c0,c6,k1,a0,f6,b0],0x1000000000000000),
([c0,c5,c6,a0,C8,b0],0x1000000000000000),
([c0,c5,c6,a0,j4,b0],0x1000000000000000),
([c0,c5,e3,a0,j4,b0],0x1000000000000000),
([k3,c0,c5,a0,q1,b0],0x1000000000000000),
([q2,c5,c6,a0,q1,b0],0x1000000000000000),
([c0,c5,c6,a0,S4,b0],0x1000000000000000),
([c0,c5,c6,a0,b0,u6],0x1000000000000000),
([c0,c5,c6,a0,b0,C9],0x1000000000000000),
([c0,c5,c6,a0,b0,C4],0x1000000000000000),
([c0,c5,c6,a0,b0,u5],0x1000000000000000),
([e8,c0,c6,a0,b0,q4],0x1000000000000000),
([s8,c5,c6,a0,b0,q4],0x1000000000000000),
([c0,c6,a0,f6,b0,q4],0x1000000000000000),
([d7,c0,c5,c6,a0,g8],0x1000000000000000),
([m0,c0,c5,a0,b0,g8],0x1000000000000000),
([c0,c5,k1,a0,b0,g8],0x1000000000000000),
([c0,c5,a0,q1,b0,g8],0x1000000000000000),
([c0,c5,c6,a0,b0,S6],0x1000000000000000),
([e7,c0,c5,c6,a0,e5],0x1000000000000000),
([m0,c0,c5,c6,a0,e5],0x1000000000000000),
([c0,c5,c6,e3,a0,e5],0x1000000000000000),
([d7,c0,c5,c6,b0,e5],0x1000000000000000),
([k9,c0,c5,c6,b0,e5],0x1000000000000000),
([c0,c5,c6,e3,b0,e5],0x1000000000000000),
([l0,c0,c5,a0,b0,e5],0x1000000000000000),
([i7,c0,c6,a0,b0,e5],0x1000000000000000),
([c0,c5,f4,a0,b0,e5],0x1000000000000000),
([p4,c5,c6,a0,b0,e5],0x1000000000000000),
([c0,h9,c6,a0,b0,e5],0x1000000000000000),
([g0,c5,c6,a0,b0,e5],0x1000000000000000),
([c0,c5,c6,a0,b0,e5],0x1000000000000000),
([c0,c5,c6,f6,b0,e5],0x1000000000000000),
([c0,c5,c6,a0,g8,e5],0x1000000000000000),
([c0,c5,c6,a0,b0,S9],0x1000000000000000),
([c0,c5,c6,a0,b0,T8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D4 : List StD := ([
([e7,d7,c0,c5,c6],0x10000000000),
([e7,n4,c0,c5,c6],0x10000000000),
([d7,n4,c0,c5,c6],0x10000000000),
([e7,c0,c5,C5,c6],0x10000000000),
([d7,c0,c5,D1,c6],0x10000000000),
([C3,e8,c0,c6,a0],0x10000000000),
([V6,c0,c5,c6,a0],0x10000000000),
([n4,c0,c5,c6,a0],0x10000000000),
([d7,c0,c5,a0,j4],0x10000000000),
([c0,c5,c6,a0,V5],0x10000000000),
([C1,k3,c0,c5,b0],0x10000000000),
([V8,c0,c5,c6,b0],0x10000000000),
([n4,c0,c5,c6,b0],0x10000000000),
([j3,g7,c0,a0,b0],0x10000000000),
([l0,i7,c0,a0,b0],0x10000000000),
([c0,c5,c6,V7,b0],0x10000000000),
([h8,g7,c5,a0,b0],0x10000000000),
([l0,p4,c5,a0,b0],0x10000000000),
([l0,c0,h9,a0,b0],0x10000000000),
([k3,t0,c5,a0,b0],0x10000000000),
([k3,p8,c5,a0,b0],0x10000000000),
([k3,q2,c5,a0,b0],0x10000000000),
([l0,g0,c5,a0,b0],0x10000000000),
([W3,c0,c5,a0,b0],0x10000000000),
([V3,c0,c5,a0,b0],0x10000000000),
([l0,c0,c5,a0,b0],0x10000000000),
([W0,c0,c5,a0,b0],0x10000000000),
([h8,j3,c6,a0,b0],0x10000000000),
([i7,p4,c6,a0,b0],0x10000000000),
([e8,s7,c6,a0,b0],0x10000000000),
([i7,c0,f4,a0,b0],0x10000000000),
([e8,p8,c6,a0,b0],0x10000000000),
([e8,s8,c6,a0,b0],0x10000000000),
([i7,g0,c6,a0,b0],0x10000000000),
([W6,c0,c6,a0,b0],0x10000000000),
([V1,c0,c6,a0,b0],0x10000000000),
([i7,c0,c6,a0,b0],0x10000000000),
([W4,c0,c6,a0,b0],0x10000000000),
([c0,h9,f4,a0,b0],0x10000000000),
([g0,c5,f4,a0,b0],0x10000000000),
([g0,h9,c6,a0,b0],0x10000000000),
([c0,W5,c6,a0,b0],0x10000000000),
([c0,c5,W2,a0,b0],0x10000000000),
([k3,c0,c5,D0,b0],0x10000000000),
([k9,c0,c6,C7,b0],0x10000000000),
([e7,c0,c6,g6,b0],0x10000000000),
([g7,c0,a0,g6,b0],0x10000000000),
([h8,c6,a0,g6,b0],0x10000000000),
([c0,c6,a0,g6,b0],0x10000000000),
([c6,a0,p3,g6,b0],0x10000000000),
([c0,c6,a0,V4,b0],0x10000000000),
([c0,c6,a0,W7,b0],0x10000000000),
([c0,c6,C0,f6,b0],0x10000000000),
([c0,c6,C6,f6,b0],0x10000000000),
([s7,c6,a0,f6,b0],0x10000000000),
([p8,c6,a0,f6,b0],0x10000000000),
([s8,c6,a0,f6,b0],0x10000000000),
([j3,c0,a0,j4,b0],0x10000000000),
([h8,c5,a0,j4,b0],0x10000000000),
([c0,c5,a0,j4,b0],0x10000000000),
([c5,a0,p3,j4,b0],0x10000000000),
([c0,a0,g6,j4,b0],0x10000000000),
([c0,c5,a0,V2,b0],0x10000000000),
([c0,c5,a0,V9,b0],0x10000000000),
([m0,c0,c5,a0,C9],0x10000000000),
([e8,c0,c6,a0,C4],0x10000000000),
([c0,c5,C2,a0,g8],0x10000000000),
([c0,c5,a0,C8,g8],0x10000000000),
([t0,c5,a0,b0,g8],0x10000000000),
([p8,c5,a0,b0,g8],0x10000000000),
([q2,c5,a0,b0,g8],0x10000000000),
([c0,c5,a0,j4,e5],0x10000000000),
([c0,c6,g6,b0,e5],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D3 : List StD := []
theorem b13_I3 : LevelN true b13_T 3 b13_D3 := by intro s h; cases h
theorem b13_C4x0:lv true b13_T b13_t 3 b13_D3 b13_D4 0:=lF (by decide +kernel)
theorem b13_C4x1:lv true b13_T b13_t 3 b13_D3 b13_D4 1:=lF (by decide +kernel)
theorem b13_C4x2:lv true b13_T b13_t 3 b13_D3 b13_D4 2:=lF (by decide +kernel)
theorem b13_C4x3:lv true b13_T b13_t 3 b13_D3 b13_D4 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 24 b13_D4 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  · exact b13_C4x1
  · exact b13_C4x2
  · exact b13_C4x3
  ))
theorem b13_C5x0:lv true b13_T b13_t 4 b13_D4 b13_D5 0:=lF (by decide +kernel)
theorem b13_C5x1:lv true b13_T b13_t 4 b13_D4 b13_D5 1:=lF (by decide +kernel)
theorem b13_C5x2:lv true b13_T b13_t 4 b13_D4 b13_D5 2:=lF (by decide +kernel)
theorem b13_C5x3:lv true b13_T b13_t 4 b13_D4 b13_D5 3:=lF (by decide +kernel)
theorem b13_C5x4:lv true b13_T b13_t 4 b13_D4 b13_D5 4:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I5 : LevelN true b13_T 5 b13_D5 := levelStep b13_B b13_W b13_I4 (chunks 24 b13_D5 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C5x0
  · exact b13_C5x1
  · exact b13_C5x2
  · exact b13_C5x3
  · exact b13_C5x4
  ))
theorem b13_C6x0:lv true b13_T b13_t 5 b13_D5 b13_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I6 : LevelN true b13_T 6 b13_D6 := levelStep b13_B b13_W b13_I5 (chunks 24 b13_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C6x0
  ))
theorem b13_C7x0:lv true b13_T b13_t 6 b13_D6 b13_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I7 : LevelN true b13_T 7 b13_D7 := levelStep b13_B b13_W b13_I6 (chunks 24 b13_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C7x0
  ))
theorem b13_L : LowN true b13_R b13_T 8 := lowSearch b13_B b13_I7 (by decide +kernel)
def b14_T : Nat := 0xffffff80e0c00000ffffff80e0c00000
def b14_R : List Nat := [0, 1, 2, 3, 4, 5]
def b14_E : List (Nat × Nat × Nat) := [(0,28,29),(1,20,22),(2,18,22),(3,21,29),(4,6,22),(5,7,39)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 5, 4]) := mkSlice (w:=4) b14_B b13_B b13_L (by decide +kernel)
def b14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,8,[0, 1, 3, 5, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x1f3fff80000000001f3fff800000000000000000000000000000000000000000007f1f00e0c00000007f1f00e0c000000000000000000000000000000000000000007f0020c0000000007f0020c000000000000000000000000000000000000000000780e0c0000000000780e0c00000000000000000000000000000000000000000018060c000000000018060c000000000000000000000000000000000000000000080204000000000008020400000))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D8 : List StD := ([
([c0,c5,c6,a0,b0,c7],0x1010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D7 : List StD := []
theorem b14_I7 : LevelN true b14_T 7 b14_D7 := by intro s h; cases h
theorem b14_C8x0:lv true b14_T b14_t 7 b14_D7 b14_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I8 : LevelN true b14_T 8 b14_D8 := levelStep b14_B b14_W b14_I7 (chunks 24 b14_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C8x0
  ))
theorem b14_L : LowN true b14_R b14_T 9 := lowSearch b14_B b14_I8 (by decide +kernel)
def b15_T : Nat := 0xffc08080ffc08080ffc08080ffc08080
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,6,22)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0xcccccccc,4,[0, 3, 4, 2]) := mkSlice (w:=2) b15_B b9_B b9_L (by decide +kernel)
def b15_Z : List SliceD := [(0xcccccccc,4,[0, 3, 4, 2])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7f4000007f4000007f4000007f400000000000000000000000000000000000003f4000003f4000003f4000003f4000000000000000000000000000000000000003c0808003c0808003c0808003c080800000000000000000000000000000000000c0808000c0808000c0808000c080800000000000000000000000000000000000408080004080800040808000408080))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D4 : List StD := ([
([c0,c5,c6,a0,b0],0x100000010000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D3 : List StD := []
theorem b15_I3 : LevelN true b15_T 3 b15_D3 := by intro s h; cases h
theorem b15_C4x0:lv true b15_T b15_t 3 b15_D3 b15_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := levelStep b15_B b15_W b15_I3 (chunks 24 b15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C4x0
  ))
theorem b15_L : LowN true b15_R b15_T 5 := lowSearch b15_B b15_I4 (by decide +kernel)
def b16_T : Nat := 0xfffce000fffce000fffce000fffce000
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,2,18)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0x55555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) b16_B b0_B b0_L (by decide +kernel)
def b16_Z : List SliceD := [(0x55555555,6,[1, 2, 3, 4])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x1ffc00001ffc00001ffc00001ffc000000000000000000000000000000000000031ce000031ce000031ce000031ce000000000000000000000000000000000000030e0000030e0000030e0000030e00000000000000000000000000000000000000c6000000c6000000c6000000c60000000000000000000000000000000000000042000000420000004200000042000))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := [0]
noncomputable def b16_D6 : List StD := ([
([c0,c5,c6,a0,b0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D5 : List StD := []
theorem b16_I5 : LevelN true b16_T 5 b16_D5 := by intro s h; cases h
theorem b16_C6x0:lv true b16_T b16_t 5 b16_D5 b16_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I6 : LevelN true b16_T 6 b16_D6 := levelStep b16_B b16_W b16_I5 (chunks 24 b16_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C6x0
  ))
theorem b16_L : LowN true b16_R b16_T 7 := lowSearch b16_B b16_I6 (by decide +kernel)
def b17_T : Nat := 0xeea0c000eea0c000eea0c000eea0c000
def b17_R : List Nat := [0, 1, 2, 3, 4]
def b17_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b17_B b8_B b8_L (by decide +kernel)
def b17_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x2ea000002ea000002ea000002ea00000000000000000000000000000000000004e20c0004e20c0004e20c0004e20c0000000000000000000000000000000000004a0c00004a0c00004a0c00004a0c000000000000000000000000000000000004420c0004420c0004420c0004420c0000000000000000000000000000000000022a0400022a0400022a0400022a04000))
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := [0]
noncomputable def b17_D5 : List StD := ([
([c0,c5,c6,a0,b0],0x1000001001000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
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
def b18_T : Nat := 0xfff8c000fff8c000fff8c000fff8c000
def b18_R : List Nat := [0, 1, 2, 3, 4]
def b18_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b18_B b0_B b0_L (by decide +kernel)
def b18_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3ff800003ff800003ff800003ff80000000000000000000000000000000000000738c0000738c0000738c0000738c000000000000000000000000000000000000070c0000070c0000070c0000070c000000000000000000000000000000000000018c0000018c0000018c0000018c0000000000000000000000000000000000000084000000840000008400000084000))
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := []
def b18_P : List Nat := [0]
noncomputable def b18_D6 : List StD := ([
([c0,c5,c6,a0,b0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D5 : List StD := []
theorem b18_I5 : LevelN true b18_T 5 b18_D5 := by intro s h; cases h
theorem b18_C6x0:lv true b18_T b18_t 5 b18_D5 b18_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I6 : LevelN true b18_T 6 b18_D6 := levelStep b18_B b18_W b18_I5 (chunks 24 b18_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C6x0
  ))
theorem b18_L : LowN true b18_R b18_T 7 := lowSearch b18_B b18_I6 (by decide +kernel)
def b19_T : Nat := 0xfff08800fff08800fff08800fff08800
def b19_R : List Nat := [0, 1, 2, 3, 4]
def b19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN true b19_R b19_T (0xaaaaaaaa,4,[1, 2, 4, 3]) := mkSlice (w:=1) b19_B b9_B b9_L (by decide +kernel)
def b19_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 4, 3])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN true b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b19_t : Tabs := (b19_C.map (mkCut true b19_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x77f0000077f0000077f0000077f00000000000000000000000000000000000000f7088000f7088000f7088000f7088000000000000000000000000000000000000f0080000f0080000f0080000f0080000000000000000000000000000000000003088000030880000308800003088000000000000000000000000000000000000108800001088000010880000108800))
theorem b19_W : TabsP true b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_d : List Nat := []
def b19_P : List Nat := [0]
noncomputable def b19_D4 : List StD := ([
([c0,c5,c6,a0,b0],0x100000000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
def b19_D3 : List StD := []
theorem b19_I3 : LevelN true b19_T 3 b19_D3 := by intro s h; cases h
theorem b19_C4x0:lv true b19_T b19_t 3 b19_D3 b19_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I4 : LevelN true b19_T 4 b19_D4 := levelStep b19_B b19_W b19_I3 (chunks 24 b19_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C4x0
  ))
theorem b19_L : LowN true b19_R b19_T 5 := lowSearch b19_B b19_I4 (by decide +kernel)
def b20_T : Nat := 0xffc08000ffc08000ffc08000ffc08000
def b20_R : List Nat := [0, 1, 2, 3, 4]
def b20_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,6,22)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN true b20_R b20_T (0xcccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) b20_B b8_B b8_L (by decide +kernel)
def b20_Z : List SliceD := [(0xcccccccc,5,[0, 2, 3, 4])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN true b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b20_t : Tabs := (b20_C.map (mkCut true b20_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x7fc000007fc000007fc000007fc00000000000000000000000000000000000003f4080003f4080003f4080003f4080000000000000000000000000000000000003c0800003c0800003c0800003c080000000000000000000000000000000000000c0800000c0800000c0800000c080000000000000000000000000000000000000408000004080000040800000408000))
theorem b20_W : TabsP true b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b20_d : List Nat := []
def b20_P : List Nat := [0]
noncomputable def b20_D5 : List StD := ([
([c0,c5,c6,a0,b0],0x1000000101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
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
def b21_T : Nat := 0xfffffffffcfca000f800000088000000
def b21_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b21_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,56,60),(3,19,27),(4,11,27),(5,28,60),(6,13,77)]
theorem b21_B : baseOK b21_T b21_R b21_E = true := by decide +kernel
theorem b21_S0 : SliceN false b21_R b21_T (0xcccccccccccccccccccccccccccccccc,9,[2, 0, 3, 5, 4, 6]) := mkSlice (w:=2) b21_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b21_S1 : SliceN false b21_R b21_T (0xff00ff00ff00ff00ff00ff00ff00ff00,10,[1, 0, 2, 5, 4, 6]) := mkSlice (w:=8) b21_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b21_S2 : SliceN false b21_R b21_T (0x22222222222222222222222222222222,8,[3, 4, 2, 5, 6]) := mkSlice (w:=1) b21_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b21_S3 : SliceN false b21_R b21_T (0x10101010101010101010101010101010,5,[3, 4, 5, 6]) := mkSlice (w:=4) b21_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b21_S4 : SliceN false b21_R b21_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[3, 1, 4, 5, 6]) := mkSlice (w:=1) b21_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b21_S5 : SliceN false b21_R b21_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 5, 3, 4, 6]) := mkSlice (w:=5) b21_B b16_B (lower_down b16_L) (by decide +kernel)
theorem b21_S6 : SliceN false b21_R b21_T (0x55005500550055005500550055005500,7,[1, 2, 4, 5, 6]) := mkSlice (w:=8) b21_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b21_S7 : SliceN false b21_R b21_T (0xaaaaaaaa00000000aaaaaaaa,6,[1, 2, 3, 6, 4]) := mkSlice (w:=1) b21_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b21_S8 : SliceN false b21_R b21_T (0x30303030303030303030303030303030,7,[0, 3, 4, 5, 6]) := mkSlice (w:=4) b21_B b18_B (lower_down b18_L) (by decide +kernel)
theorem b21_S9 : SliceN false b21_R b21_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 3, 5, 4, 6]) := mkSlice (w:=2) b21_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b21_S10 : SliceN false b21_R b21_T (0x11110000111100001111000011110000,5,[3, 2, 5, 6]) := mkSlice (w:=16) b21_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b21_S11 : SliceN false b21_R b21_T (0xcccccccc00000000cccccccc,6,[2, 0, 3, 6, 4]) := mkSlice (w:=2) b21_B b20_B (lower_down b20_L) (by decide +kernel)
theorem b21_S12 : SliceN false b21_R b21_T (0xf000f000f000f000f000f000f000f000,7,[1, 0, 5, 4, 6]) := mkSlice (w:=12) b21_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b21_S13 : SliceN false b21_R b21_T (0xf0f00000f0f00000f0f00000f0f0000,5,[0, 3, 5, 1, 6]) := mkSlice (w:=16) b21_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b21_S14 : SliceN false b21_R b21_T (0xf0f0f0f000000000f0f0f0f0,6,[1, 0, 3, 4, 6]) := mkSlice (w:=4) b21_B b20_B (lower_down b20_L) (by decide +kernel)
theorem b21_S15 : SliceN false b21_R b21_T (0xff000000ff000000ff000000ff000000,7,[0, 2, 5, 1, 6]) := mkSlice (w:=24) b21_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b21_S16 : SliceN false b21_R b21_T (0xff00ff0000000000ff00ff00,6,[1, 2, 0, 6, 4]) := mkSlice (w:=8) b21_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b21_S17 : SliceN false b21_R b21_T (0xffffffff0000000000000000,5,[0, 3, 1, 2, 4]) := mkSlice (w:=64) b21_B b19_B (lower_down b19_L) (by decide +kernel)
def b21_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,9,[2, 0, 3, 5, 4, 6]),(0xff00ff00ff00ff00ff00ff00ff00ff00,10,[1, 0, 2, 5, 4, 6]),(0x22222222222222222222222222222222,8,[3, 4, 2, 5, 6]),(0x10101010101010101010101010101010,5,[3, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[3, 1, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[1, 5, 3, 4, 6]),(0x55005500550055005500550055005500,7,[1, 2, 4, 5, 6]),(0xaaaaaaaa00000000aaaaaaaa,6,[1, 2, 3, 6, 4]),(0x30303030303030303030303030303030,7,[0, 3, 4, 5, 6]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 3, 5, 4, 6]),(0x11110000111100001111000011110000,5,[3, 2, 5, 6]),(0xcccccccc00000000cccccccc,6,[2, 0, 3, 6, 4]),(0xf000f000f000f000f000f000f000f000,7,[1, 0, 5, 4, 6]),(0xf0f00000f0f00000f0f00000f0f0000,5,[0, 3, 5, 1, 6]),(0xf0f0f0f000000000f0f0f0f0,6,[1, 0, 3, 4, 6]),(0xff000000ff000000ff000000ff000000,7,[0, 2, 5, 1, 6]),(0xff00ff0000000000ff00ff00,6,[1, 2, 0, 6, 4]),(0xffffffff0000000000000000,5,[0, 3, 1, 2, 4])]
theorem b21_Y : ∀ s ∈ b21_Z, SliceN false b21_R b21_T s := by
  unfold b21_Z
  simp only [List.forall_mem_cons]
  exact ⟨b21_S0,b21_S1,b21_S2,b21_S3,b21_S4,b21_S5,b21_S6,b21_S7,b21_S8,b21_S9,b21_S10,b21_S11,b21_S12,b21_S13,b21_S14,b21_S15,b21_S16,b21_S17,by simp⟩
def b21_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(13,[]),(3,[]),(4,[]),(5,[]),(14,[]),(15,[]),(17,[]),(11,[]),(10,[]),(2,[]),(1,[]),(0,[]),(6,[]),(1,[(0,0,4)]),(8,[]),(1,[(0,2,4)]),(0,[(0,0,4)]),(1,[(0,2,3)]),(12,[]),(1,[(0,2,5)]),(0,[(0,0,5)]),(2,[(0,1,3)]),(1,[(0,3,4)]),(2,[(1,1,3)]),(0,[(1,3,4)]),(2,[(0,1,4)]),(1,[(0,4,5)]),(0,[(0,4,5)]),(2,[(1,1,4)]),(0,[(1,4,5)]),(2,[(0,3,4)]),(1,[(0,3,5)]),(2,[(1,3,4)]),(1,[(1,3,5)]),(0,[(1,3,5)]),(2,[(0,1,2)]),(5,[(0,3,4)]),(6,[(0,2,4)]),(6,[(0,3,4)]),(0,[(0,0,1)]),(0,[(0,1,4)]),(0,[(0,1,5)]),(1,[(0,0,4),(0,2,4)]),(2,[(0,2,3)]),(1,[(0,0,4),(0,2,3)]),(1,[(0,0,4),(0,2,5)]),(8,[(0,2,4)]),(1,[(0,0,4),(0,3,5)]),(1,[(0,0,4),(1,3,5)]),(8,[(1,3,4)]),(9,[]),(16,[]),(0,[(0,0,4),(1,3,6)]),(8,[(1,2,3)]),(1,[(0,2,4),(1,3,6)]),(1,[(0,2,4),(0,5,6)]),(0,[(0,0,4),(1,5,6)]),(8,[(1,2,4)]),(1,[(0,2,4),(1,5,6)]),(1,[(0,2,4),(0,2,5)]),(8,[(0,2,3)]),(8,[(0,3,4)]),(5,[(1,1,4)]),(1,[(0,2,3),(1,5,6)]),(1,[(0,2,3),(0,2,5)]),(1,[(0,2,3),(0,4,5)]),(12,[(0,3,4)]),(2,[(0,2,4)]),(1,[(0,2,5),(1,0,6)]),(0,[(0,0,5),(1,4,6)]),(0,[(0,0,5),(1,3,6)]),(1,[(0,2,5),(1,3,6)]),(1,[(0,2,5),(0,4,5)]),(1,[(0,2,5),(0,3,5)]),(12,[(1,2,4)]),(2,[(0,1,3),(1,4,5)]),(1,[(0,3,4),(1,5,6)]),(2,[(0,1,3),(0,1,4)]),(0,[(1,3,4),(1,3,5)]),(2,[(1,1,3),(0,4,5)]),(0,[(1,3,4),(0,5,6)]),(1,[(0,4,5),(1,1,6)]),(15,[(1,0,4)]),(1,[(0,4,5),(0,2,6)]),(1,[(0,4,5),(0,3,6)]),(2,[(0,1,4),(0,3,5)]),(1,[(0,4,5),(1,3,6)]),(0,[(0,4,5),(1,3,6)]),(2,[(0,1,4),(1,3,5)]),(1,[(0,4,5),(0,3,5)]),(1,[(0,4,5),(1,3,5)]),(0,[(1,4,5),(0,1,6)]),(2,[(1,1,4),(0,2,5)]),(0,[(1,4,5),(0,0,6)]),(2,[(1,1,4),(0,0,5)]),(0,[(1,4,5),(0,2,6)]),(1,[(0,3,5),(1,1,6)]),(1,[(0,3,5),(1,0,6)]),(2,[(0,3,4),(1,3,4)]),(1,[(0,3,5),(1,3,5)]),(0,[(1,3,5),(0,0,6)]),(2,[(1,3,4),(0,2,5)]),(1,[(1,3,5),(0,2,6)]),(2,[(1,3,4),(0,1,5)]),(1,[(1,3,5),(0,4,6)]),(0,[(1,3,5),(0,4,6)]),(2,[(1,3,4),(0,3,4)]),(2,[(0,1,2),(0,1,4)]),(1,[(0,0,4),(0,2,4),(0,2,5)]),(1,[(0,0,4),(0,2,3),(1,6,7)]),(1,[(0,0,4),(0,2,3),(1,5,7)]),(1,[(0,0,4),(0,2,5),(1,6,7)]),(2,[(0,1,3),(0,3,4)]),(1,[(0,0,4),(0,3,5),(1,6,7)]),(5,[(0,0,3)]),(12,[(0,0,3)]),(2,[(0,3,4),(1,1,5)]),(1,[(0,0,4),(0,3,5),(1,3,5)]),(1,[(0,0,4),(1,3,5),(0,2,7)]),(1,[(0,0,4),(1,3,5),(0,4,7)]),(8,[(1,3,4),(0,2,5)]),(8,[(1,2,3),(0,2,3)]),(1,[(0,2,4),(0,5,6),(1,1,7)]),(1,[(0,2,4),(0,5,6),(1,0,7)]),(1,[(0,2,4),(0,5,6),(1,3,7)]),(8,[(0,2,4),(1,3,5)]),(8,[(1,2,4),(0,3,5)]),(1,[(0,2,4),(1,5,6),(0,2,5)]),(8,[(0,3,4),(1,2,5)]),(2,[(0,2,3),(1,4,5)]),(1,[(0,2,3),(1,1,6)]),(17,[(0,0,1)]),(14,[(0,0,3)]),(1,[(0,2,3),(1,5,6),(0,2,5)]),(1,[(0,2,3),(1,5,6),(0,2,7)]),(11,[(0,0,3)]),(16,[(0,1,3)]),(12,[(1,0,4)]),(5,[(1,0,4)]),(0,[(1,0,3),(0,5,6)]),(0,[(0,0,5),(1,0,5)]),(0,[(0,0,5),(1,4,6),(0,2,7)]),(1,[(0,2,5),(1,3,6),(0,3,5)]),(15,[(0,1,4)]),(2,[(0,1,3),(1,4,5),(0,2,6)]),(1,[(0,3,4),(1,5,6),(0,2,7)]),(2,[(0,1,3),(1,4,5),(0,1,6)]),(0,[(1,3,4),(1,3,5),(0,0,7)]),(0,[(1,3,4),(1,3,5),(0,6,7)]),(0,[(0,4,5),(1,1,6)]),(1,[(0,4,5),(0,2,6),(1,3,7)]),(1,[(0,4,5),(1,3,6),(0,3,5)]),(1,[(0,4,5),(1,3,5),(0,2,7)]),(1,[(0,3,5),(1,0,6),(0,4,7)]),(7,[(0,1,3)]),(1,[(0,3,5),(1,3,5),(0,2,7)]),(2,[(0,3,4),(1,3,4),(0,2,6)]),(1,[(0,3,5),(1,3,5),(0,4,7)]),(2,[(1,3,4),(0,2,5),(0,1,5)]),(1,[(1,3,5),(0,2,6),(1,0,7)]),(1,[(0,0,4),(0,2,5),(1,6,7),(0,1,8)]),(1,[(0,0,4),(0,3,5),(1,6,7),(1,3,5)]),(1,[(0,0,4),(0,3,5),(1,3,5),(0,2,8)]),(1,[(0,0,4),(0,3,5),(1,3,5),(0,4,8)]),(2,[(0,3,4),(1,3,4),(0,1,6)]),(2,[(1,3,4),(0,2,5),(0,1,6)]),(11,[(0,1,2)]),(2,[(0,2,3),(0,1,5)]),(9,[(0,0,1)]),(12,[(0,3,4),(1,2,5)]),(1,[(0,3,5),(1,3,5),(0,2,7),(1,0,8)]),(1,[(1,3,5),(0,2,6),(1,0,7),(0,4,8)]),(1,[(0,0,4),(0,3,5),(1,6,7),(1,3,5),(0,2,9)]),(1,[(0,0,4),(0,3,5),(1,6,7),(1,3,5),(0,4,9)]),(1,[(0,3,5),(1,3,5),(0,2,7),(1,0,8),(0,4,9)]),(1,[(1,3,5),(0,2,6),(1,0,7),(0,4,8),(1,3,9)]),(1,[(0,3,5),(1,3,5),(0,2,7),(1,0,8),(0,4,9),(1,6,10)])]
def b21_t : Tabs := (b21_C.map (mkCut false b21_Z),[],[(82,57,89,27,55,96),(82,29,89,27,30,77),(84,58,89,60,55,82),(77,58,78,27,75,60),(60,75,57,77,47,27),(60,71,55,77,29,96),(84,75,89,77,71,82),(60,71,55,77,47,84),(77,58,78,27,29,96),(27,78,30,77,47,82),(77,55,71,27,47,82),(77,55,71,27,47,96),(96,30,89,60,47,82),(27,78,30,77,47,60)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,30),(0,27),(48,0),(0,25),(20,0),(0,48),(0,52),(0,41),(12,0),(0,7),(0,11)],0x1818fca000f800000088000000000000000000000000000000000000000000000180aca000f800000088000000000000000000000000000000000000000000000002000f8000000880000000000000000000000000000000000000000006bffe0ffcfca000f80000000000000000000000000000000000000000000000fff07ffffcf42000f800000000000000000000000000000000000000000000005fff07fffcfc2000f800000000000000000000000000000000000000000000000000000000030000000880000000000000000000000000000000000000000000000606bffc0ca000f80000008800000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000181afff83ca000f8000000880000000000000000000000000000000000000000c0d7ffc0fca000d8000000800000000000000000000000000000000000000007ffffff74fca00000000000000000000000000000000000000000000000000003035fff04fca000700000000000000000000000000000000000000000000000000003035cfc0000f8000000880000000000000000000000000000000000000000000003005ca000f80000008800000000000000000000000000000000000000000000003034a000780000000800000000000000000000000000000000000000000000000c0c2000180000008800000000000000000000000000000000000000000000000404a0000800000088000000))
theorem b21_W : TabsP false b21_R b21_T b21_t := ⟨cutsGood b21_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b21_d : List Nat := [0,179,1,2,3,4,5,6,7,8,180,9,193]
def b21_P : List Nat := [182,181,186,184,15,13,10,19,52,51,26,50,136,102,33,101,37,187,31,67,189,12,188,44,47,21,28,36,75,103,191,104,17,137,62,39,190,94,20,29,156,126,157,35,87,121,58,80,61,54,68,38,24,185,22,34,138,139,89,99,93,96,88,82,64,30,100,18,27,32,183,117,81,83,25,90,16,11,145,132,76,114,92,95,69,71,43,48,55,60,72,73,84,105,14,23,155,127,172,112,125,65,151,46,49,53,56,59,66,85,91,168,175,176,133,167,130,142,171,109,78,118,119,120,135,70,143,152,153,158,160,41,42,57,74,77,97,106,177,129,147,162,163,164,159,166,170,108,110,140,192,146,45,98,173,174,161,165,169,107,111,113,115,116,122,123,124,128,131,134,141,144,148,149,150,154,40,63,79,86]
noncomputable def b21_D11 : List StD := ([
([c0,c5,c6,a0,b0,c7,c8],0x1000019e019e019e000019e02e702e702e7019e072e070707019e0707)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D10 : List StD := ([
([c0,d0,c6,a0,b0,c7,c8],0x100001bf01bf00505001bf0707001bf07070707071bf0707),
([l8,c0,c5,c6,a0,b0,c7,c8],0x100006060600000707070700006060707060606060070),
([d1,c0,c5,c6,a0,b0,c7,c8],0x10000606000006070707000607006060060600606070),
([p9,c0,c5,c6,a0,b0,c7,c8],0x10000606060000600070000700600060060606070),
([m6,c0,c5,c6,a0,b0,c7,c8],0x1000060606000060707070700700606007006060606070),
([c0,c5,d2,c6,a0,b0,c7,c8],0x1000019d019d0000019d000019d00495049505019d05052e49000019d00605),
([c0,c5,d4,c6,a0,b0,c7,c8],0x1000018c018c018c000018c000018c005005018c0502e7000018c007605),
([c0,c5,d5,c6,a0,b0,c7,c8],0x100004f04f04f00004f00004f003a503a503a504f0502e53a00004f00605),
([c0,c5,c6,a0,d9,b0,c7,c8],0x100000001c80001c8000001c806f006f02e701c806f0000601c8006f),
([c0,c5,c6,a0,e6,b0,c7,c8],0x1000000018d018d018d018d0000018d03b1b03b1b01b03b1b018d01b3b01b01b0071b6018d01b01b),
([c0,c5,c6,a0,b0,g8,c7,c8],0x10000000000000000505070000000000),
([c0,c5,c6,a0,b0,d6,c7,c8],0x1000000018e018e018e018e0000018e02b002e702b018e02b000760018e002b),
([c0,c5,c6,a0,b0,c7,f9,c8],0x1000000018018018018000001805070505050000001800),
([c0,c5,c6,a0,b0,c7,i3,c8],0x1000000000000000019b07019b00019b06d0606d0006d0),
([c0,c5,c6,a0,b0,c7,c8,j7],0x10000000180180180180000007050505050000001800),
([c0,c5,c6,a0,b0,c7,c8,l4],0x100000000000000007018a018a00018a06058058000580),
([c0,c5,c6,a0,b0,c7,c8,d8],0x1000000078078078078000007805c1f05c1f05c1f05c1f07801f5c01f601f01f01f07801f01f)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D9 : List StD := ([
([c0,d0,d2,c6,a0,c7,c8],0x1001af01af050501af0001af003c03c003c03c03c03c01af03c03c0),
([c0,c5,c6,s9,b0,c7,c8],0x100000000000505000000000),
([c0,c5,c6,a0,b0,f5,c8],0x1000018018018000000050000001800),
([c0,c5,c6,a0,b0,o5,c8],0x1000000000000000000000),
([c0,c5,c6,l5,b0,c7,c8],0x1000000000007e07e0007e01ac01ac0001ac0),
([w2,c5,c6,a0,b0,c7,c8],0x100000000000505000000000),
([c0,c5,h7,a0,b0,c7,c8],0x1000000000004e04e0004e07d07d0007d0),
([c0,c5,c9,a0,b0,c7,c8],0x103e0003e03e03e00003e0281e0281e0281e03e0281e01e01e01e03e01e01e),
([q0,c5,c6,a0,b0,c7,c8],0x1000000000001ab01ab00006060000),
([c0,c5,a0,b0,c7,f7,c8],0x1000000018001801800005000000180),
([c0,c5,c6,a0,c7,f2,c8],0x1000000000000000000000),
([c0,c5,d4,c6,a0,b0,d6,c8],0x100001900000000000000000000019000),
([l8,c0,c5,d2,a0,b0,c7,c8],0x100000000000003c000000000000000),
([c0,c5,k4,c6,a0,b0,c7,c8],0x1002a00000000000000000002e000019000),
([c0,d0,d2,c6,a0,b0,c7,c8],0x1000000005000000003c03c0003c03c00000070),
([c0,c5,d2,d5,a0,b0,c7,c8],0x102f04001ba0000001ba040001ba0051a01a0501ba01a01a00001ba0005),
([c0,c5,j8,c6,a0,b0,c7,c8],0x1001000000001db00001db00391a01a03901db02902e1a00001db00039),
([c0,d0,d4,c6,a0,b0,c7,c8],0x1002a0000005050030002b900380380003803800002b9007380),
([c0,c5,d4,d5,a0,b0,c7,c8],0x1000000000000001ce00501a0501ce01a01a00001ce0005),
([c0,c5,w3,c6,a0,b0,c7,c8],0x100100000000000000000002e000019000),
([c0,d0,d5,c6,a0,b0,c7,c8],0x10304001d8000500501d800001d8005050000500001d80070),
([c0,c5,w6,c6,a0,b0,c7,c8],0x100000000000000001a01a00001a0000000),
([c0,c5,h7,c6,a0,b0,c7,c8],0x100000000000000004e04e0005f4e01a000007d00),
([c0,c5,c9,c6,a0,b0,c7,c8],0x1004d003e0000003e030003e00281e02801e03e0281e02e2800003e01e001c),
([c5,d4,c6,k5,a0,b0,c7,c8],0x1002a00000000190000000001900000380000),
([c0,d4,c6,k6,a0,b0,c7,c8],0x1002a000000000000000001900000019000),
([c0,d5,c6,i4,a0,b0,c7,c8],0x10304001ad0003a03a03a03a050001ad03a00001ad0000001ad03a006b),
([c0,c5,c6,a0,d9,b0,d6,c8],0x1001000001900000000000000000001900),
([c0,c5,c6,a0,w5,b0,c7,c8],0x1001000000000000000002e00000001900),
([c0,d0,c6,a0,d9,b0,c7,c8],0x100000000000000006f06f006f006f00007000),
([c0,c5,c6,a0,X4,b0,c7,c8],0x1001000000001800000180505050500000001800),
([c0,d0,c6,a0,e6,b0,c7,c8],0x10100001000000402a00139001b01b001b001b01b01b001b001b0),
([c0,c5,c6,a0,D4,b0,c7,c8],0x1004004000001801800000050505000000001800),
([c0,c5,c6,a0,j2,b0,c7,c8],0x102010010001be001be01be02d0000029a48029a04804801be029a000001be0048),
([c5,c6,a0,e6,b0,t7,c7,c8],0x10101b01b019a0101b00100018801880188018801880402a01b04029102918801b01b01b01b01b01b01b),
([c0,c5,c6,a0,b0,X2,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,X3,c7,c8],0x1030030000000000000505050000000000),
([c0,d0,c6,a0,b0,d6,c7,c8],0x10200010001b801b801b80030050002b02b02b001b802b02b002b001b8002b),
([c0,c5,c6,a0,b0,f5,c7,c8],0x100004d0001801800000000002e0500000001800),
([c0,c5,c6,a0,b0,o5,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,W8,c8],0x10000100006000000006d006d06d0000000600),
([c0,c5,c6,a0,b0,c7,D2,c8],0x101f00018f000606000000001f001f01f0001f000606001f),
([c5,c6,a0,b0,d6,c7,o6,c8],0x1000000010000299029900192990000000000002b00),
([c0,c6,a0,b0,d6,c7,m9,c8],0x10000000100002ba000192ba0000000000000190),
([c0,c5,c6,a0,b0,c7,g9,c8],0x10000100001b901b90000001b901da6a01da01da06a01b90000001b9006a),
([c0,c5,c6,a0,b0,c7,m8,c8],0x1003030404001801801801800000180502e50505050000001800),
([c0,c5,d2,a0,b0,c7,f9,c8],0x1000040000180000000180500505005000001800),
([c0,c5,c6,a0,b0,c7,i5,c8],0x1030004d0001bb01bb00000001bb01ae1c01ae01ae01c01bb0000001bb001c),
([c0,c5,d4,a0,b0,c7,f9,c8],0x100002a00000180000000000500000001800),
([c0,c5,a0,b0,d6,c7,f7,c8],0x100000001000019000180000000000000190),
([c0,c5,c6,a0,b0,c7,k0,c8],0x1001010000000001000019901990199000199068068068000680),
([c0,c5,c6,a0,b0,c7,n5,c8],0x10102005d0005d05d005d02d000007f7b07b07f07b05d07f000005d007b),
([c0,c5,c6,a0,d6,c7,f2,c8],0x1010000001900000000000000000001900),
([c0,c5,c6,a0,b0,c7,c8,W9],0x10000018f00600000000058005805800060605805806060),
([c0,c5,c6,a0,b0,c7,c8,X0],0x1001f00010060000000000001f000001f00600),
([c0,c5,c6,a0,b0,c7,c8,m7],0x1000004001dc01dc0000400005f05f028e05f01dc028e0040001dc005f),
([c0,c5,c6,a0,b0,c7,c8,j9],0x100002d04d02d01890189018901890303002f018901c01c001c018901c06e06e006e018902ea01c),
([c0,c5,d5,a0,b0,c7,c8,j7],0x100000403f0180180180180003040180005050505000001800),
([c0,c5,c6,a0,b0,c7,c8,o0],0x1000001002980000000001a901a9001a90298000000298001a9),
([c0,c5,c6,a0,b0,d6,c8,d8],0x1000020102018b018b018b018b0303002f018b07c07c007c018b07c0202002018b0207c),
([c0,d0,c6,a0,b0,c7,c8,d8],0x10002001001d901d900001c00001f01f01f001d901f0700001d9001f),
([c0,c5,c9,a0,b0,c7,c8,d8],0x1000001003e0000000001e2801e02801e03e02801e00003e001e),
([X1,c0,c5,d2,c6,a0,b0,c7,c8],0x10000000000000000000000000000040000000),
([d1,c0,c5,d2,c6,a0,b0,c7,c8],0x10040000000000000000000000000000000000),
([p9,c0,c5,d2,c6,a0,b0,c7,c8],0x1000000000000000000000000000000000000),
([m6,c0,c5,d2,c6,a0,b0,c7,c8],0x10000000000040000000000000000000000000),
([c0,c5,k4,d2,c6,a0,b0,c7,c8],0x100000000000000002f000000001a00004900000000),
([c0,c5,j8,d2,c6,a0,b0,c7,c8],0x1000000000000000000000000390001a04900000000),
([d1,c0,c5,d4,c6,a0,b0,c7,c8],0x1000000000006e000000000028c000000000000000),
([m6,c0,c5,d4,c6,a0,b0,c7,c8],0x1000000000006e000000000028d000000000000000),
([D3,c0,c5,d5,c6,a0,b0,c7,c8],0x1000000000000000000000000000000000003a0),
([d1,c0,c5,d5,c6,a0,b0,c7,c8],0x100000000000000000000028c000000000000000),
([p9,c0,c5,d5,c6,a0,b0,c7,c8],0x1000000000000000000000000000000000000),
([m6,c0,c5,d5,c6,a0,b0,c7,c8],0x100000000000000000000028d000000000000000),
([c0,c5,d2,d4,c6,a0,b0,c7,c8],0x1000000000002f0000000000000500049000000000),
([c0,c5,j8,d5,c6,a0,b0,c7,c8],0x1000000040000000000004f000000001a03a00000000),
([c0,c5,d2,d5,c6,a0,b0,c7,c8],0x1000000000000000040000000050004903a00000000),
([c0,c5,w3,d5,c6,a0,b0,c7,c8],0x100000000000000000004f0000000003a00000000),
([c0,c5,d4,d5,c6,a0,b0,c7,c8],0x1000000000000000030000000000003a00000000),
([l8,c0,c5,c6,a0,d9,b0,c7,c8],0x1000000000000000000000000000000000000),
([d1,c0,c5,c6,a0,d9,b0,c7,c8],0x1006e0000000000000000000000000000000000),
([m6,c0,c5,c6,a0,d9,b0,c7,c8],0x1000000000000000000000000000000000000),
([c0,c5,d2,c6,a0,d9,b0,c7,c8],0x10000000000000000000000006904900000000000),
([c0,c5,d5,c6,a0,d9,b0,c7,c8],0x100000000000000000000000003a00000000000),
([l8,c0,c5,c6,a0,e6,b0,c7,c8],0x10000000006c066c0000000000001b0001b001b002902900290000),
([X5,c0,c5,c6,a0,e6,b0,c7,c8],0x10000000006c06c0000000000000001b00000100002900),
([d1,c0,c5,c6,a0,e6,b0,c7,c8],0x10006e0000000000400000000001b001b000018f01001b002900),
([p9,c0,c5,c6,a0,e6,b0,c7,c8],0x10000000006c06c00000000000001b001b000010001002900),
([m6,c0,c5,c6,a0,e6,b0,c7,c8],0x102000000006c06c0000000000001b0001b0000018f00002900),
([c0,c5,j8,c6,a0,e6,b0,c7,c8],0x10000000001bd01bd000001bd0010001bd000010391a0003b10000101bd001b10),
([c0,c5,d2,c6,a0,e6,b0,c7,c8],0x1000000000004040000402a00400000390490003b0004040001b0),
([c0,c5,d4,c6,a0,e6,b0,c7,c8],0x10000000001dd01dd002a00004d002a02a01dd00002a00003b2a00002a01dd001b2a0),
([c0,c5,d5,c6,a0,e6,b0,c7,c8],0x10000000001bc01bc040040401bc004d040101bc0000403a0003b40000401bc001b0),
([c0,c5,c6,a0,w5,e6,b0,c7,c8],0x100000000000001de01de01de000001290000102ec03b1000000101b101de00),
([c0,c5,c6,a0,d9,e6,b0,c7,c8],0x1010000001000100000000002a00001f9003b000006e0101b000),
([c0,c5,d4,c6,a0,b0,q7,c7,c8],0x1002a000000000000002d0000000038000000000000),
([c0,c5,d5,c6,a0,b0,w4,c7,c8],0x1000040000000400000000000006b00001fe00000000),
([c0,c5,c6,a0,e6,b0,X6,c7,c8],0x1002902a000400000002c02c02c0402900000003b03903900290001b002902c00),
([l8,c0,c5,c6,a0,b0,d6,c7,c8],0x1020000000060000000002b2e900000000002b04c0000000),
([d1,c0,c5,c6,a0,b0,d6,c7,c8],0x1020000000000000000028c00004c00000000000002b0),
([m6,c0,c5,c6,a0,b0,d6,c7,c8],0x102000200000600000000028d02b0000004c04c002b004c0004c04c00),
([c0,c5,d2,c6,a0,b0,d6,c7,c8],0x102f00000000002f00000000000004904b00000000000),
([c0,c5,d5,c6,a0,b0,d6,c7,c8],0x103000000004f000002f028f00300028f004b003a0300030000028f004c0),
([c0,c5,c6,a0,e6,b0,d6,c7,c8],0x1010000101001010019c019c019c019c019c0001290000003b10102b0002001b1001019c00),
([c0,c5,d2,c6,a0,b0,c7,g9,c8],0x10000000000000000000000049006a0001da00000000),
([c0,c5,d5,c6,a0,b0,c7,i5,c8],0x100300000000030000000000003a000001ae00000000),
([c0,c5,c6,a0,e6,b0,c7,f9,c8],0x10400001000291040002c002c02c029002a0402902c003b0039000001b0002902c00),
([c0,c5,d4,c6,a0,b0,c7,i3,c8],0x100000000000000002d0000000380000019b00000006d0),
([c0,c5,d5,c6,a0,b0,c7,i3,c8],0x1000000000003f0000000000006b0000019b00000000),
([c0,c5,c6,a0,e6,b0,c7,n5,c8],0x10101000100000005d005d05d002a04000003b07f0107f7b00001b000105d00),
([c0,c5,c6,a0,b0,d6,c7,f2,c8],0x1010200000100000000000000002b0000000000000),
([c0,c5,c6,a0,b0,d6,c7,i3,c8],0x101020000000000000000000002b0019b00000006d0000),
([c0,c5,c6,a0,b0,c7,f9,i3,c8],0x1000000000000000000000000000000000000),
([c0,c5,d2,c6,a0,b0,c7,c8,m7],0x1000000000000400000000000005f00028e00000000),
([c0,c5,d4,c6,a0,b0,c7,c8,j9],0x100000000000000000002d0190000030000000019000),
([c0,c5,c6,a0,e6,b0,c7,c8,j7],0x1004d004000002d002c0002c02c00402900003b000390390001b00002902c00),
([c0,c5,c6,a0,b0,c7,i3,c8,j7],0x1000000000000000003f0000000000000000000),
([c0,c5,d4,c6,a0,b0,c7,c8,l4],0x100000000000000000000003800000018a0000000580),
([c0,c5,d5,c6,a0,b0,c7,c8,l4],0x100000000000000000000006b00000018a00000000),
([c0,c5,c6,a0,d9,b0,c7,c8,o0],0x1000000000000000000000000000000000000),
([l8,c0,c5,c6,a0,b0,c7,c8,d8],0x100020000000000000000000000001f01f00000000),
([d1,c0,c5,c6,a0,b0,c7,c8,d8],0x10002000000000000000000000000000000001f0),
([p9,c0,c5,c6,a0,b0,c7,c8,d8],0x1000000000000000000000000000000000000),
([m6,c0,c5,c6,a0,b0,c7,c8,d8],0x1000200000000000000000000000001f00000000),
([D5,c0,c5,c6,a0,b0,c7,c8,d8],0x1000200000000000000000001f0000001f00000000),
([c0,c5,d2,c6,a0,b0,c7,c8,d8],0x10002f00000000000000000000001c00000000000),
([c0,c5,d4,c6,a0,b0,c7,c8,d8],0x100000000000000000000000000005c00000001f0),
([c0,c5,d5,c6,a0,b0,c7,c8,d8],0x1000300000000000000000000000005c00000000),
([c0,c5,c9,c6,a0,b0,c7,c8,d8],0x1000300000000000000000001c000002805c00000000),
([c0,c5,c6,a0,d9,b0,c7,c8,d8],0x1000000000000000000000000000000000000),
([c0,c5,c6,a0,e6,b0,c7,c8,d8],0x100010100000001df0001df01df04d0000003b000101f0001b00001f101df00),
([c0,c5,c6,a0,j2,b0,c7,c8,d8],0x1000200000100000000000000480004801f0000000000),
([c0,c5,c6,a0,b0,g8,c7,c8,d8],0x1000003000000000000000000001f00000000000),
([c0,c5,c6,a0,b0,d6,c7,c8,l4],0x100000000000000000000002b00018a0000000580000),
([c0,c5,c6,a0,b0,d6,c7,c8,d8],0x10000000200200190019078000000000005c020000001f001900),
([c0,c5,c6,a0,b0,c7,f9,c8,l4],0x1000400000000000000000000018a000000000000),
([c0,c5,c6,a0,b0,c7,f9,c8,d8],0x10003000000000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,c8,j7,l4],0x1000000000000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,i3,c8,d8],0x1000100200000000000000000001f02eb00000000000),
([c0,c5,c6,a0,b0,c7,c8,j7,d8],0x100000002d00003d0000000000001f0001c000000003d00),
([c0,c5,c6,a0,b0,c7,c8,l4,d8],0x1000000000000000000000001f0000000000000),
([c0,c5,c6,a0,b0,c7,c8,d8,D6],0x100000000000000000000001f00000000000000),
([c0,c5,c6,a0,b0,c7,c8,d8,D7],0x100000000000000000000001f00000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D8 : List StD := ([
([c0,d0,d2,d5,a0,c7,c8],0x10301f800001f8040000505005050001f8000),
([c5,d4,c6,n6,b0,c7,c8],0x1002a001a800000000002d9003800380380038),
([c0,c5,c9,a0,b0,d6,c8],0x100102059059059030302f05905b01d05b1d05905b1d0205b0205905b205b),
([c0,c5,c6,a0,b0,o8,c8],0x100400190000000000000001900),
([c0,c5,d5,a0,b0,f5,c8],0x100403f0180180180030401800505050500001800),
([c0,d0,c6,a0,j2,c7,c8],0x10201001fc0005e00004804804801fc04800001fc0048),
([c0,d0,c9,a0,b0,c7,c8],0x10201001fb000300001e01e001fb01e00001fb001e),
([c0,c5,l7,a0,b0,c7,c8],0x100100000000019f01a019f02b801a00002b80019f),
([c0,c5,c9,a0,b0,c7,c8],0x10010000000001c01a01c01fd01a00001fd001c),
([c0,c6,D8,a0,b0,c7,c8],0x100100000103802e202ad0000000002ad00),
([c0,c6,q8,a0,b0,c7,c8],0x10304001cc0006b0302e401cc050001cc000001cc00),
([c0,c9,r0,a0,b0,c7,c8],0x101d010028b000280280280280300028b0000028b0280),
([c6,k5,k6,a0,b0,c7,c8],0x1002a000000000000190000000),
([c0,c6,a0,b0,c7,l6,c8],0x102b0202b0102e2001aa01aa01aa00304b00002b02b0001aa0),
([c0,c6,a0,b0,f5,E4,c8],0x100004d000190000000000000190),
([c6,a0,b0,c7,o6,m9,c8],0x100000001000019001900000000),
([c0,c5,c6,a0,b0,i6,c8],0x1001000000001cd05a1a01a05a01cd05a00001cd005a),
([c0,a0,b0,c7,m9,f7,c8],0x100000001000019000000000019),
([c5,c6,a0,c7,o6,f2,c8],0x1010000000019000000001980000),
([c0,c6,a0,c7,m9,f2,c8],0x101000000190000000000000190),
([c0,c5,a0,c7,f7,f2,c8],0x101000000190000000000000190),
([c0,c5,c6,a0,e6,b0,c7,m8],0x1004000400002c02c02902a0402902c04003900000002902c00),
([c0,d0,k4,d2,c6,a0,c7,c8],0x1000000000002f00000069006900490000003c0),
([c0,d0,j8,d2,c6,a0,c7,c8],0x10000000000000000000390390490000003c0),
([c0,c5,d5,c6,a0,b0,c7,k0],0x100002dc0003f000000000000000000000),
([c0,d0,d2,c6,a0,d9,c7,c8],0x10000000000000000069049006900000000),
([c0,c5,d5,c6,w9,b0,c7,c8],0x1004000004000000000000001ee0000000),
([c0,d0,d4,c6,a0,b0,d6,c8],0x100000003000030000004b0004b00000000),
([c0,c5,d4,d5,a0,b0,d6,c8],0x1000000000000000304b003001d000004a000),
([c0,c5,c9,c6,a0,b0,d6,c8],0x100000003002f05900005900003005b030000590200),
([c0,c5,d2,c6,a0,b0,o8,c8],0x100000004000000000001ca0000000000),
([c0,c5,d5,c6,a0,b0,o5,c8],0x10000000000000000000000000000),
([d1,c0,c5,c6,a0,j2,c7,c8],0x10200000000000000000000000000480),
([a0f,c0,c5,c9,a0,b0,c7,c8],0x10200000000000000000001e01e000000280),
([l8,c0,c5,c9,a0,b0,c7,c8],0x102000000000000000000001e000000280),
([d1,c0,c5,c9,a0,b0,c7,c8],0x102000000000000000000000000001e0),
([p9,c0,c5,c9,a0,b0,c7,c8],0x1000000000000000000000000000280),
([m6,c0,c5,c9,a0,b0,c7,c8],0x102000000000000000000001e000000280),
([D5,c0,c5,c9,a0,b0,c7,c8],0x102000000000000000000001e0000000),
([c0,d0,d2,c6,a0,e6,c7,c8],0x100000004039000402a0390000049002ac03b0003c2ac0000),
([c0,d0,k4,c6,a0,b0,c7,c8],0x1002a000000000000000690006902e00000070),
([c0,c5,k4,d5,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,d0,d2,d5,a0,b0,c7,c8],0x10040000000004000000000500000000),
([c0,d0,j8,c6,a0,b0,c7,c8],0x10000000000000000000002e00000070),
([c0,c5,j8,c6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,t8,c9,a0,b0,c7,c8],0x102f000000000000000001a000280000001e0),
([c0,c5,d2,c9,a0,b0,c7,c8],0x102f000000000000000001c000280000000),
([c0,c5,t8,c6,a0,b0,c7,c8],0x10000000000000000005e0000000000),
([c0,d0,d4,d5,a0,b0,c7,c8],0x103000000000030000005000500000000),
([c0,d0,w3,c6,a0,b0,c7,c8],0x10000000000000000000004b00000070),
([c0,c5,d4,c6,l5,b0,c7,c8],0x10000000000000000000007e0000001ac0),
([c0,c5,a0e,h7,a0,b0,c7,c8],0x10000000000000000000004e0000007d0),
([c0,c5,d4,h7,a0,b0,c7,c8],0x10000000000000000000004e0000007d0),
([c0,c5,d4,c9,a0,b0,c7,c8],0x10000000000000000000001a0000000),
([q0,c5,d4,c6,a0,b0,c7,c8],0x10000000000000000000001ab0000000),
([c0,c5,X7,c6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,Y8,c6,a0,b0,c7,c8],0x103000000000000000000000000000),
([c0,d0,c9,c6,a0,b0,c7,c8],0x1030000001c00001c0000001e0001e01e0000000),
([c0,c5,d5,c6,l5,b0,c7,c8],0x10000000000000000000007e0000000),
([c0,c5,w6,d5,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,a05,c6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,a0d,c6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,d5,h7,a0,b0,c7,c8],0x10000000000000000000001a0000000),
([E2,c5,d5,c6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,d5,c9,a0,b0,c7,c8],0x103000000000000000000001a0000000),
([q0,c5,d5,c6,a0,b0,c7,c8],0x10000000000000000000001ab0000000),
([c0,c5,Y0,c6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,Y3,c6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,l7,c6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,c9,c6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,Y5,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,Z0,a0,b0,c7,c8],0x10000000000000000000000000000),
([c5,j8,c6,w7,a0,b0,c7,c8],0x100000000000000000002ce0000000001a),
([c0,c5,c6,v7,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,Y1,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,Z1,a0,b0,c7,c8],0x10000000000000000000000000000),
([c5,d4,d5,k5,a0,b0,c7,c8],0x100000000000000000000000000001a),
([c0,c5,c6,Y6,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,d4,c6,t9,a0,b0,c7,c8],0x1002a0000002a00000001eb02d000038200000000),
([c0,d5,c6,q9,a0,b0,c7,c8],0x10000000000040000000006b400000000),
([c0,j8,c6,w8,a0,b0,c7,c8],0x100000000000000000002cf000000000),
([c0,d4,c6,D8,a0,b0,c7,c8],0x100000000380000000380300000000000038),
([c0,d5,c6,q8,a0,b0,c7,c8],0x1000000000005000000000000000400),
([c0,d4,d5,k6,a0,b0,c7,c8],0x10000000000000000000000000000),
([D3,c0,c6,i4,a0,b0,c7,c8],0x10000000000000000000000000000),
([c0,d2,d5,i4,a0,b0,c7,c8],0x10000000001a0000000400000000001a00),
([c0,j8,c6,i4,a0,b0,c7,c8],0x100000000000000000001ad00000001a006b),
([c0,d4,d5,i4,a0,b0,c7,c8],0x101d000000000000000300000000001a00),
([c0,c9,c6,r0,a0,b0,c7,c8],0x103000000002802803000028000000000002800),
([c0,d0,c6,a0,d9,b0,d6,c8],0x100100200000000000002ca00000000000),
([c0,c5,c6,a0,j2,b0,d6,c8],0x1000200200028a028a000200000202000002020028a00),
([c0,c5,c6,a0,e6,b0,f5,c8],0x1000002d00002c02c04029000004d0390000029002902c00),
([c0,d0,c6,a0,d9,e6,c7,c8],0x1010001001000000002a0001f9003b000001f90000),
([c0,d0,c6,a0,w5,b0,c7,c8],0x100000000000000000002e0000007000),
([c0,c5,l7,a0,d9,b0,c7,c8],0x100000000000000000001a000000000),
([c0,c5,c9,a0,d9,b0,c7,c8],0x1000000000000000000028000000000),
([c0,c5,c6,a0,Y9,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,Z9,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,E3,b0,c7,c8],0x10000000000000000005e0000000000),
([c0,c5,c9,a0,e6,b0,c7,c8],0x1010000000028902890000000010281e00100001e1028900),
([c0,c5,c6,a0,Y4,b0,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,E1,b0,c7,c8],0x102d000000000000000005e0000000000),
([c0,c5,d5,a0,D4,b0,c7,c8],0x100000000000000000050000000000),
([c0,d0,c6,a0,j2,b0,c7,c8],0x102010000000000000004800000000000),
([c0,c5,c9,a0,j2,b0,c7,c8],0x1020001000000000000002a901e000000000),
([c0,c5,c6,a0,j2,b0,c7,c8],0x1020000000000000000029d0000000000),
([c0,c5,c6,a0,b0,Z2,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,Y7,c7,c8],0x10000000000000000000000000000),
([c5,j8,c6,a0,b0,t7,c7,c8],0x100000000000000000000188000000002df),
([c0,c5,d5,c6,a0,a03,c7,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,a04,c7,c8],0x10000000000000000000000000000),
([c0,c5,a0,e6,b0,a0c,c7,c8],0x1000000000000002c02c00003900000002902c0),
([c0,c5,c6,a0,b0,Z8,c7,c8],0x102d000000000000000000000000000),
([c5,c6,k5,a0,b0,q7,c7,c8],0x10018f000000000000000000000070000),
([c0,c6,k6,a0,b0,q7,c7,c8],0x10010000000000038000000000000000),
([c0,c5,c6,a0,b0,Z7,c7,c8],0x10000000000000000000000000000),
([c0,c5,c9,a0,b0,a0g,c7,c8],0x1020300000000000000001e0000000000),
([c0,c5,c9,a0,b0,g8,c7,c8],0x100300000000000000001e0000000000),
([c0,c6,i4,a0,b0,w4,c7,c8],0x1007a0040000000006b01fe004000000000001fe0),
([c0,d0,d2,c6,a0,d6,c7,c8],0x1030000003000000000004b004b00003c0000),
([c0,c5,c6,l5,b0,d6,c7,c8],0x10000000000000000007e0000001ac0000),
([c0,c5,h7,a0,b0,d6,c7,c8],0x10000000000000000004e0000007d0000),
([c0,c5,c9,a0,b0,d6,c7,c8],0x10000020004a03e00030300001d02802001d001c901e004a00),
([q0,c5,c6,a0,b0,d6,c7,c8],0x10000000000000000001ab000000580000),
([c0,c5,d5,a0,b0,f5,c7,c8],0x1000003f00018000030300005005001d000001800),
([c0,c6,a0,u2,b0,d6,c7,c8],0x102000000002b200002e8000000000000000),
([c0,c5,c6,a0,b0,c7,X8,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,Y2,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,d6,D2,c8],0x1000000004c0000300000002c80000004c04c004c),
([c0,c6,a0,b0,d6,c7,l6,c8],0x10020000000000001aa000000000002b000),
([c0,c5,j8,c6,a0,b0,i6,c8],0x1000000000000001cd00000001a0000000),
([c0,c5,d2,c6,a0,b0,i6,c8],0x10000000000000000001a0001a0000000),
([c0,c5,k4,c6,a0,b0,g9,c8],0x1000000000002f00000001a0000000000),
([c0,c5,d5,c6,a0,b0,i6,c8],0x100000004000000000000001a0000000),
([c0,c5,d4,c6,a0,b0,g9,c8],0x1000000000002f00000000000000000),
([c0,c5,c6,a0,d9,b0,g9,c8],0x10000000000000000002cd0000000000),
([c0,c5,c6,a0,e6,b0,i6,c8],0x10000000001cf01cf000001cf000105a1a000000101cf00),
([c0,d0,d2,c6,a0,c7,g9,c8],0x1000000000000000006a0006a06a0000000),
([c0,c5,c6,a0,b0,c7,Z3,c8],0x100100000000000000000000000000),
([c0,c5,c6,a0,b0,c7,E0,c8],0x1002f0000000002f0000000029c000000000),
([c0,c5,c6,a0,b0,c7,i6,c8],0x10000000000000000001a0000000000),
([c0,d0,c6,a0,b0,c7,g9,c8],0x1000000000000000006a00000000000),
([c0,c5,c6,a0,b0,c7,g9,c8],0x10000000000000000000000000000),
([c0,c5,d2,a0,b0,c7,m8,c8],0x1000040000000040001800400500000001800),
([c0,c5,d4,a0,b0,c7,m8,c8],0x100002a00000180003000001d00500000001800),
([c0,c5,c6,a0,b0,c7,a01,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,d6,i5,c8],0x1000000001ff00003002f01ff0000300000001ff00),
([c0,c5,d2,a0,b0,c7,i5,c8],0x1002f000000000000000001c000000000),
([c0,c5,d4,a0,b0,c7,i5,c8],0x10000000000000000000000000000),
([c0,d0,c6,a0,b0,c7,i5,c8],0x10030000000001c0000001c01c0000000000),
([c0,c5,c9,a0,b0,c7,i5,c8],0x103030000000000000001a00000000000),
([c0,c5,c6,a0,b0,c7,i5,c8],0x10000000000000000000000000000),
([c0,c5,h7,a0,b0,c7,E5,c8],0x10400000000000000004e00000000000),
([c0,c5,c6,a0,b0,c7,E5,c8],0x10000000000000000000000000000),
([c0,c5,w6,a0,b0,c7,f9,c8],0x104000000000000000000000000000),
([c0,c5,c6,l5,b0,c7,f9,c8],0x10400000000000000007e00000000000),
([c0,c5,h7,a0,b0,c7,f9,c8],0x10400000000000000004e00000000000),
([c0,c5,c9,a0,b0,c7,f9,c8],0x103000000000000000000000000000),
([c0,c6,i4,a0,b0,c7,i5,c8],0x107a03000000000000003000000000001ae0),
([c0,c5,a0,e6,b0,c7,f7,c8],0x102900290000001000002c02c00003900000002902c0),
([c0,d0,a0,b0,d6,c7,f7,c8],0x10020000000000002cc000004b0000002cb000),
([c0,c6,a0,b0,c7,m8,a02,c8],0x102ae0000030404040000790007a007a01d04079002ae07a000790),
([c0,c5,d5,c6,a0,c7,f2,c8],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,a06,c8],0x1000000000003f00000000000000000),
([c0,c5,c6,a0,b0,d6,n5,c8],0x10000020200028802880005a2000007f2020000020028800),
([c0,c5,c6,a0,b0,f5,a08,c8],0x1000000000003f00000000000000000),
([c0,c5,c6,a0,b0,f5,i3,c8],0x1000000000003f00000000000000000),
([c0,d0,c6,a0,b0,c7,n5,c8],0x100200000000000000007b0000000000),
([c0,c5,c6,a0,b0,c7,n5,c8],0x100200000000000000002de0000000000),
([c0,c5,c6,a0,b0,c7,a07,c8],0x10000000000000000000000000000),
([c0,c5,c9,a0,b0,c7,i3,c8],0x101020000000000000001e02dd0000000000),
([c5,c6,a0,b0,t7,c7,n5,c8],0x1019a0100000000000000000000007b0000),
([c0,d0,c6,a0,d6,c7,f2,c8],0x100200000000000000000198000000198000),
([c0,E6,c6,a0,d6,c7,f2,c8],0x100200000000000000000198000000198000),
([c5,c6,a0,b0,c7,o6,f2,c8],0x10100000010000000000000000700019800),
([c0,c6,a0,b0,c7,m9,f2,c8],0x101002b020001000000000000000000000),
([c0,c5,c6,a0,b0,f9,n5,c8],0x10040000000005a00000007f0000000000),
([c0,c5,d4,a0,b0,f9,i3,c8],0x1000000000002d00000000000000000),
([c0,c5,c6,a0,b0,i5,i3,c8],0x102af00000000002d00000000000000000),
([c0,c5,a0,b0,c7,f7,f2,c8],0x10100020001000000000000000000000),
([c0,c5,a0,b0,c7,f7,i3,c8],0x1010002000000000000000000000000),
([c5,c6,a0,b0,c7,k0,a0a,c8],0x10680000000019a00019a019a0019a0000000068068006800),
([c0,c5,c6,a0,b0,c7,Z6,c8],0x10000000000000000000000000000),
([c0,d0,d2,c6,a0,c7,c8,m7],0x10000000040000000000005f05f0000000),
([c0,d0,d2,c6,a0,c7,c8,d8],0x100030000000000000001c001c05c0000000),
([c0,c5,c6,a0,b0,c7,c8,D9],0x1000000000000000000000000001900),
([c0,c5,c6,a0,b0,o8,c8,m7],0x100000000000000001ca000000000000),
([c0,d0,c6,a0,b0,c7,c8,m7],0x1000004000000040000000005f0000000),
([c0,c5,d5,a0,b0,c7,c8,m7],0x100000000000000000004004000002d800),
([c0,c5,h7,a0,b0,c7,c8,m7],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,c8,m7],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,d6,c8,j9],0x100002d00019000000000000300000001900),
([c0,c5,c6,a0,b0,f5,c8,j9],0x100002d0003d0000000000001c00000003d00),
([c0,d0,c6,a0,b0,c7,c8,j9],0x1001c0303000000030301c01c001c001c0001c000002c900),
([c0,c5,d5,a0,b0,c7,c8,j9],0x100000000000000000003003000002da00),
([c0,c5,c9,a0,b0,c7,c8,j9],0x100000000000000001c0003003000001fd00),
([c0,c5,c6,a0,b0,c7,c8,j9],0x100000000000000000001c00000003d00),
([c5,c6,k5,a0,b0,c7,c8,j9],0x10000000000000001900000000001ed000),
([c0,c6,k6,a0,b0,c7,c8,j9],0x1000000000000002d0000000000001900),
([c0,c5,c6,a0,b0,c7,c8,a09],0x10000000000000000000000000000),
([c0,c5,c6,l5,b0,c7,c8,j7],0x10000000000000000000000000000),
([c0,c5,h7,a0,b0,c7,c8,j7],0x10000000000000000000000000000),
([c0,c5,c9,a0,b0,c7,c8,j7],0x100000000000000001e0001c003000003d00),
([c0,d5,i4,a0,b0,c7,c8,j7],0x1007a1d000000000000400003040790000007902db0),
([c0,c5,a0,b0,c7,f9,c8,m7],0x10000000000000000000000000000),
([c0,c5,a0,b0,c7,f9,c8,j9],0x100000000002d00000000001c00000003d0),
([c0,c5,a0,b0,c7,i5,c8,j7],0x1003000000002d00000000001c00000003d0),
([c0,c5,c6,a0,b0,d6,c8,o0],0x100002020019000000000000200000001900),
([c0,c5,c6,a0,b0,o5,c8,o0],0x10000000000000000000000000000),
([c0,d0,c6,a0,b0,c7,c8,o0],0x1000200100000000000001a90000000000),
([c0,c5,l7,a0,b0,c7,c8,o0],0x1000000000000000019f000000000000),
([c0,c5,c6,a0,b0,c7,c8,o0],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,c8,a00],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,f5,c8,l4],0x10000000000000000000000000000),
([c0,c5,c9,a0,b0,c7,c8,l4],0x100000000000000001e000000000000),
([c0,c5,c6,a0,b0,c7,c8,Z5],0x10000000000000000000000000000),
([c0,c5,c6,s9,b0,c7,c8,d8],0x10000000000000000000000000000),
([c0,d0,c6,a0,b0,d6,c8,d8],0x10000200201fa001fa00300203000020000007c001fa00),
([c0,c5,c9,a0,b0,d6,c8,d8],0x100002000590000000005b00020010200005900),
([c0,c5,c6,a0,b0,f5,c8,d8],0x100002d0003d0000000000001c00000003d00),
([c0,c5,c6,a0,b0,o5,c8,d8],0x10000000000000000000000000000),
([c0,d0,c6,a0,j2,c7,c8,d8],0x1000200000000000004800480000000000),
([c0,d0,c9,a0,b0,c7,c8,d8],0x1000200000000000001e001e0000000000),
([c0,c5,c6,l5,b0,c7,c8,d8],0x10000000000000000000000000000),
([w2,c5,c6,a0,b0,c7,c8,d8],0x10000000000000000000000000000),
([c0,c5,h7,a0,b0,c7,c8,d8],0x10000000000000000000000000000),
([c0,c5,c6,E8,b0,c7,c8,d8],0x10000000000000000000000000000),
([c0,c5,a0h,a0,b0,c7,c8,d8],0x10000000000000000000000000000),
([q0,c5,c6,a0,b0,c7,c8,d8],0x10000000000000000000000000000),
([E7,c5,c6,a0,b0,c7,c8,d8],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,c8,d8],0x10000000000000000000000000000),
([c0,c9,r0,a0,b0,c7,c8,d8],0x10001000000002800028028000000000000280),
([c0,c5,c6,a0,b0,c7,c8,X9],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,c8,Z4],0x10000000000000000000000000000),
([c0,c5,c9,a0,b0,c7,c8,D6],0x100000000000000001e000000000000),
([c0,c5,c9,a0,b0,c7,c8,D7],0x100000000000000001e000000000000),
([c5,c6,a0,b0,d6,o6,c8,d8],0x100000002000019001900000000000007c00),
([c0,c6,a0,b0,d6,m9,c8,d8],0x100000002002020190000000000000000190),
([c0,c5,c6,a0,b0,g9,c8,d8],0x100010000000000000000000000000),
([c0,c5,a0,b0,c7,f7,c8,l4],0x10000000000000000000000000000),
([c0,c5,a0,b0,d6,f7,c8,d8],0x100000002000201900000000020000000190),
([c0,c5,a0,b0,c7,f7,c8,d8],0x100000002000203d0000000001c00000003d0),
([c0,c5,c6,a0,d6,f2,c8,d8],0x10020000019000000000002000000001900),
([c0,c5,c6,a0,c7,f2,c8,d8],0x10000000000000000000000000000),
([c0,c5,d5,c6,a0,e6,b0,d6,c7],0x100000000000000000290000000000000000000),
([c0,c5,d4,c6,a0,e6,b0,d6,c8],0x10000000000000000029002d00000000000000000),
([c0,c5,d4,d5,a0,e6,b0,c7,c8],0x100000000001ce000000000001000000000000000),
([c0,c5,d4,c6,a0,b0,c7,k0,c8],0x1000000000000000002d000000000001990000000680),
([c0,c5,d5,c6,a0,b0,c7,k0,c8],0x1000000004f0003f00000002af000000000019900000000),
([c0,c5,c6,a0,b0,c7,f9,k0,c8],0x1000000000000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,m8,i3,c8],0x10000000000000000040000000000000000000),
([c0,c5,c6,a0,b0,c7,k0,a0b,c8],0x100000000000000003f00000000000000000000),
([c0,c5,c6,a0,b0,c7,k0,c8,j7],0x1000000000000000003f0000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D7 : List StD := ([
([c0,c9,n7,a0,c7,c8],0x101d01cb0010101cb03001cb030001cb030),
([c6,n6,k6,b0,c7,c8],0x1002a001ec001ec01a80001ec0000380),
([c0,d0,d2,c6,a0,o8,c8],0x10000400000000001ca0000000),
([c0,d0,t8,c9,a0,c7,c8],0x103000000000002aa002aa028000000),
([c0,d0,d2,c9,a0,c7,c8],0x103000000000001c001c028000000),
([c0,d0,t8,c6,a0,c7,c8],0x10000000000005e005e0000000),
([c0,d2,d5,q9,a0,c7,c8],0x100000000004040000000000),
([c0,c9,c6,n7,a0,c7,c8],0x10300002d0030003000030000000),
([c0,d0,k4,c6,a0,g9,c8],0x100000002f00000001eb0000000),
([c0,d0,d2,c6,a0,i6,c8],0x1000000000000005a05a000000),
([c5,d4,d5,n6,b0,c7,c8],0x101c900000000001a800000000002bf),
([c0,d0,c6,a0,E3,c7,c8],0x10000000000005e000000000),
([c0,c5,c9,a0r,b0,c7,c8],0x10200000000000000000000),
([c0,c5,c9,s9,b0,c7,c8],0x1000000000000000000000),
([c0,c6,i4,w9,b0,c7,c8],0x100400000001ee0040000000001ee0),
([c0,d0,c6,a0,j2,d6,c8],0x10002002a8000200002000002be002a800),
([c0,d0,c9,a0,b0,d6,c8],0x100020029f00020300020003005b0029f00),
([c0,c5,l7,a0,b0,d6,c8],0x1002000000000002001d00004a00),
([c0,c5,c9,a0,b0,d6,c8],0x100000000000002001d00004a00),
([c0,c9,r0,a0,b0,d6,c8],0x10001d001ef001d01d0101d001d001ef0001d001ef01d0),
([c0,d0,c6,a0,b0,o8,c8],0x1004000004000000001ca000000),
([c0,c5,d5,a0,b0,o8,c8],0x100000000000004001d00004a00),
([c0,c5,h7,a0,b0,o8,c8],0x1000000000000000000000),
([c0,c5,c6,l5,b0,f5,c8],0x1000000000000000000000),
([c0,c5,h7,a0,b0,f5,c8],0x1000000000000000000000),
([c0,c5,c9,a0,b0,f5,c8],0x100000000000001c001d00003d00),
([c0,c5,l7,a0,b0,o5,c8],0x1000000000000000000000),
([c0,c5,c9,a0,b0,o5,c8],0x1000000000000000000000),
([c0,d0,c6,a0,E1,c7,c8],0x103000000000005e0005e000000),
([c0,d0,c9,a0,j2,c7,c8],0x102000000000002a9000000000),
([c0,d0,c6,a0,j2,c7,c8],0x1020000000000029d000000000),
([c0,d0,l7,a0,b0,c7,c8],0x10201000000000019f000000000),
([c0,d0,c9,a0,b0,c7,c8],0x102000000000001c000000000),
([c0,c5,c9,l5,b0,c7,c8],0x1000000000000000000000),
([a0q,c5,c9,a0,b0,c7,c8],0x10200000000000000000000),
([w2,c5,c9,a0,b0,c7,c8],0x1000000000000000000000),
([c0,c5,c6,a0j,b0,c7,c8],0x1000000000000000000000),
([c0,c5,l7,a0,b0,c7,c8],0x1000000000000000000000),
([c0,c5,c9,E8,b0,c7,c8],0x1000000000000000000000),
([q0,c5,c9,a0,b0,c7,c8],0x1000000000000000000000),
([E7,c5,c9,a0,b0,c7,c8],0x1000000000000000000000),
([c0,c5,c9,a0,b0,c7,c8],0x1000000000000000000000),
([c0,c5,a0i,a0,b0,c7,c8],0x1000000000000000000000),
([c5,c6,a0n,a0,b0,c7,c8],0x1000000000000000000000),
([c5,c9,k5,a0,b0,c7,c8],0x1000000000000000000000),
([c0,d5,i4,a0,b0,f5,c8],0x1000000001d040001d040790007a007901d0),
([c0,c9,n7,a0,b0,c7,c8],0x1010100000010000000000000),
([c6,k5,t9,a0,b0,c7,c8],0x1002a0000001e80000000000001eb0),
([c6,w7,w8,a0,b0,c7,c8],0x1000000000000000000000),
([c0,c6,a0k,a0,b0,c7,c8],0x1000000000000000000000),
([c0,d2,q8,a0,b0,c7,c8],0x10040000000400400000000040),
([a0l,c6,q8,a0,b0,c7,c8],0x10000000030400030402bd0000000),
([c0,d4,q8,a0,b0,c7,c8],0x1030000000000300000000030),
([c0,c9,E9,a0,b0,c7,c8],0x10300000000283030300000000030),
([c0,c6,E9,a0,b0,c7,c8],0x100000000030301c00000000030),
([c0,c9,k6,a0,b0,c7,c8],0x1000000000000000000000),
([E2,c6,i4,a0,b0,c7,c8],0x1000000000000000000000),
([c0,h7,i4,a0,b0,c7,c8],0x10000000001a000000000001a0),
([c0,c9,i4,a0,b0,c7,c8],0x101d00000000000000000001a0),
([c0,l7,a0p,a0,b0,c7,c8],0x101d000000001a01a00000000001a0),
([c0,c9,r0,a0,b0,c7,c8],0x101d000000001a01a00000000001a0),
([d5,k5,k6,a0,b0,c7,c8],0x1000000000000000000000),
([c0,c6,a0,a0o,b0,f5,c8],0x1004d0000000003f000690000000),
([c0,c6,t9,a0,q7,c7,c8],0x10010000000000000000000),
([c0,c6,q9,a0,w4,c7,c8],0x1000000000000000000000),
([c5,c6,n6,b0,q7,c7,c8],0x10018f00000000000000007000),
([c5,c9,a0,b0,d6,o6,c8],0x1000000004a000000000005b001d),
([c6,a0,u2,b0,c7,o6,c8],0x1000000000000000000000),
([c0,d4,c6,a0,b0,l6,c8],0x10000000304b00030000000000),
([c0,c6,a0,d9,b0,l6,c8],0x100100200000000000000000),
([c0,d2,c6,a0,c7,l6,c8],0x100300000304b0000000000000),
([c0,c9,a0,b0,d6,m9,c8],0x1000002020000001d000000004a0),
([c0,d5,a0,b0,f5,E4,c8],0x101d00003f00000001d000000004a0),
([c0,d0,c6,a0,d9,g9,c8],0x1000000000000000000000),
([c0,d0,c6,a0,b0,i6,c8],0x1000000000000000000000),
([c0,c5,c9,a0,b0,i6,c8],0x10100000000000000000000),
([c0,c5,c6,a0,b0,i6,c8],0x1000000000000000000000),
([c0,c5,c9,a0,b0,g9,c8],0x10100000000000000000000),
([c5,c6,w7,a0,b0,i6,c8],0x1000000000000000000000),
([c0,c6,w8,a0,b0,i6,c8],0x1000000000000000000000),
([c0,c6,i4,a0,b0,i6,c8],0x1000000000000000000001a0),
([c5,c6,a0,b0,t7,i6,c8],0x1000000000000000000000),
([c0,d0,c6,a0,c7,E0,c8],0x10030000030000000029c000000),
([c0,d0,d2,a0,c7,i5,c8],0x100300000000001c01c00000000),
([c0,c5,a0,b0,c7,a0m,c8],0x1000000000000000000000),
([c0,c5,a0,b0,d6,u3,c8],0x100000020000001d0020000004a0),
([c0,c5,a0,b0,f5,u3,c8],0x100000020000001d001c0000003d0),
([c0,c5,a0,b0,c7,u3,c8],0x100000020000001d001c0000003d0),
([c0,c5,l5,b0,c7,f7,c8],0x1000000000000000000000),
([c0,c5,a0,b0,f5,i5,c8],0x1000000000000001c0000003d0),
([c0,a0,u2,b0,c7,f7,c8],0x1000000000000000000000),
([c0,a0,b0,c7,l6,f7,c8],0x10000200000000000000000),
([c0,c5,c9,a0,d6,f2,c8],0x10000000003000201d001d00004a00),
([c0,c5,c9,a0,c7,f2,c8],0x100000000000001d00000000),
([c0,c5,c6,a0,i5,f2,c8],0x1000000000000000000000),
([c0,c6,a0,u2,c7,f2,c8],0x1000000000000000000000),
([c0,c6,a0,c7,l6,f2,c8],0x10000200000000000000000),
([c0,c5,a0,b0,f7,n5,c8],0x100000000002ab00005a0000002ab0),
([c0,d0,a0,c7,f7,f2,c8],0x10000200000000000000000),
([c0,E6,a0,c7,f7,f2,c8],0x10000200000000000000000),
([c0,c9,n7,a0,c7,c8,d8],0x1000100001001000000000000),
([c5,c6,n6,b0,c7,c8,j9],0x1000000000001a801a800001ed0001ed00),
([c0,c6,a0,b0,l6,c8,d8],0x100002002029e00003000300000029e0),
([c0,c6,a0,m9,f2,c8,d8],0x1002000020190000000000000190),
([c0,c5,a0,f7,f2,c8,d8],0x1002000001900000020000000190),
([c0,c5,d4,d5,a0,e6,b0,d6],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,c7,m8,k0],0x10000000000000000000000000000),
([c0,c5,c6,a0,b0,f5,k0,c8],0x1000000000003f00000000000000000),
([c0,c5,d4,a0,b0,f9,k0,c8],0x100000000000040000000000000000),
([c0,c5,d4,a0,b0,m8,i3,c8],0x100000000000002000000000000000),
([c0,d0,c6,a0,b0,c7,c8,D9],0x10000000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D6 : List StD := ([
([c0,c6,q9,w9,c7,c8],0x1000000000000000),
([c0,c9,n7,a0,d6,c8],0x10001e90010001d01e90001d01e900),
([c0,h7,q9,a0,c7,c8],0x1000000000000000),
([c0,l7,n7,a0,c7,c8],0x101d000010000000000),
([c0,c9,n7,a0,c7,c8],0x101d000010000000000),
([c0,c9,n7,a0,a0t,c8],0x1010001001ea0001ea00001ea00),
([c5,c6,a0s,b0,c7,c8],0x1000000000000000),
([c5,c9,n6,b0,c7,c8],0x101c900000000000000),
([c6,n6,t9,b0,c7,c8],0x1002a0001e80000000001e80),
([d5,n6,k6,b0,c7,c8],0x101c900000000000000),
([c0,c6,a0,j2,l6,c8],0x1000000000000002bc0),
([c0,c9,a0,b0,l6,c8],0x100020000003000002bb0),
([c0,c9,a0,m9,f2,c8],0x100020000001d000004a0),
([c0,c5,a0,u3,f2,c8],0x100000000201d000004a0),
([c0,c5,d4,a0,b0,m8,k0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
noncomputable def b21_D5 : List StD := ([
([c0,c9,a0,a0u,c8],0x100000029b00029b0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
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
set_option maxRecDepth 100000 in
theorem b21_I7 : LevelN false b21_T 7 b21_D7 := levelStep b21_B b21_W b21_I6 (chunks 24 b21_D7 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C7x0
  · exact b21_C7x1
  · exact b21_C7x2
  · exact b21_C7x3
  · exact b21_C7x4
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
set_option maxRecDepth 100000 in
theorem b21_I8 : LevelN false b21_T 8 b21_D8 := levelStep b21_B b21_W b21_I7 (chunks 24 b21_D8 11 (by omega) (by decide +kernel) (by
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
  ))
theorem b21_C9x0:lv false b21_T b21_t 8 b21_D8 b21_D9 0:=lF (by decide +kernel)
theorem b21_C9x1:lv false b21_T b21_t 8 b21_D8 b21_D9 1:=lF (by decide +kernel)
theorem b21_C9x2:lv false b21_T b21_t 8 b21_D8 b21_D9 2:=lF (by decide +kernel)
theorem b21_C9x3:lv false b21_T b21_t 8 b21_D8 b21_D9 3:=lF (by decide +kernel)
theorem b21_C9x4:lv false b21_T b21_t 8 b21_D8 b21_D9 4:=lF (by decide +kernel)
theorem b21_C9x5:lv false b21_T b21_t 8 b21_D8 b21_D9 5:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I9 : LevelN false b21_T 9 b21_D9 := levelStep b21_B b21_W b21_I8 (chunks 24 b21_D9 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C9x0
  · exact b21_C9x1
  · exact b21_C9x2
  · exact b21_C9x3
  · exact b21_C9x4
  · exact b21_C9x5
  ))
theorem b21_C10x0:lv false b21_T b21_t 9 b21_D9 b21_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I10 : LevelN false b21_T 10 b21_D10 := levelStep b21_B b21_W b21_I9 (chunks 24 b21_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C10x0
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
def ffun (x : Fin 7 → Bool) : Bool := (340282366920005928327139656175817064448 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 3]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [15, 4]⟩, ⟨GateOp.and, [9, 6]⟩, ⟨GateOp.or, [16, 17]⟩]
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
      exact excludes b12_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_109913__k12

theorem PEqualNP.Outside.V_meta_109913__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920005928327139656175817064448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920005928327139656175817064448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_109913__k12.wg, 18⟩, PEqualNP.Outside.V_meta_109913__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_109913__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_109913__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
