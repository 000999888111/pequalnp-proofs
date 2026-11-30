import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92435_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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

def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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

abbrev Row := Fin 64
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

def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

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
  Nat.beq m 0 || Nat.beq m d ||
    bif u then
      let dm := Nat.xor d m
      P.any (fun x => Nat.beq x m || Nat.beq x dm)
    else P.any (Nat.beq m)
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
  unfold av at h
  simp only [Bool.or_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | h
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · cases u
    · rw [Bool.cond_false] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      rw [Nat.eq_of_beq_eq_true he]
      exact hP x hx
    · rw [Bool.cond_true] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · rw [←Nat.eq_of_beq_eq_true he]
        exact hP x hx
      · have e := hP x hx
        rw [Nat.eq_of_beq_eq_true he, rf_xor dom] at e
        have e' := avail_inv rfl e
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)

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

def posOK (T : Nat) (pm : Nat × Nat) : Bool :=
  Nat.blt pm.1 64 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
theorem testBit_land_shl1 (w p : Nat) : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0 = !(w.testBit p) := by
  have hsh : ∀ k, (Nat.shiftLeft 1 p).testBit k = decide (k = p) := by
    intro k
    have hs : (Nat.shiftLeft 1 p).testBit k = (decide (p ≤ k) && (1 : Nat).testBit (k - p)) := Nat.testBit_shiftLeft ..
    rw [hs]
    by_cases h : p ≤ k
    · simp only [h, decide_true, Bool.true_and]
      cases hk : k - p with
      | zero => simp [show k = p by omega]
      | succ m =>
        have hne : k ≠ p := by omega
        simp only [hne, decide_false]
        have : (1 : Nat) < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.testBit_lt_two_pow this
    · have hne : k ≠ p := by omega
      simp [h, hne]
  cases hw : w.testBit p
  · suffices h0 : Nat.land w (Nat.shiftLeft 1 p) = 0 by rw [h0]; rfl
    apply Nat.eq_of_testBit_eq; intro k
    rw [tb_land, hsh, Nat.zero_testBit]
    by_cases hk : k = p
    · subst hk; simp [hw]
    · simp [hk]
  · suffices hne : Nat.land w (Nat.shiftLeft 1 p) ≠ 0 by
      cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true he) hne
    intro h0
    have := congrArg (fun x => x.testBit p) h0
    simp [tb_land, hsh, hw] at this

def sepStep (u : Bool) (pm acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif Nat.beq (Nat.land w pm) 0 then Nat.xor full w else w)
  else bif Nat.beq (Nat.land w pm) 0 then acc else Nat.land acc w
def sepFold (u : Bool) (pm acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws
def sepMask (u : Bool) (T : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (pm : Nat) : Nat :=
  let m0 := sepStep u pm (Nat.xor full T) z
  let m1 := bif ka then sepStep u pm m0 a else m0
  let m2 := bif kb then sepStep u pm m1 b else m1
  sepFold u pm m2 rest
def sepAuto (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : Bool :=
  posRows.any fun pm => !(Nat.beq (sepMask u T rest a b z ka kb pm.2) 0)
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 64) := by
  by_cases h : n < 64
  · have : ∀ r : Fin 64, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 64 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 64)
    (h : (sepStep ub (Nat.shiftLeft 1 p) acc w).testBit n = true) : acc.testBit n = true ∧ same ub (p, n) w = true := by
  unfold sepStep at h
  rw [testBit_land_shl1] at h
  cases ub
  · simp only [Bool.cond_false] at h
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true] at h
      exact ⟨h, by simp [same, hw]⟩
    · rw [hw, Bool.not_true, Bool.cond_false, tb_land, Bool.and_eq_true] at h
      exact ⟨h.1, by simp [same, h.2]⟩
  · simp only [Bool.cond_true, tb_land, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true, tb_xor, full_testBit, decide_eq_true hn, Bool.true_xor, Bool.not_eq_true'] at h
      simp [same, hw, h.2]
    · rw [hw, Bool.not_true, Bool.cond_false] at h
      simp [same, hw, h.2]
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 64) : sepStep ub pm acc w < 2 ^ 64 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 64) :
    sepFold ub pm acc l < 2 ^ 64 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 64
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 64) (l : List Nat) (acc : Nat)
    (h : (sepFold ub (Nat.shiftLeft 1 p) acc l).testBit n = true) :
    acc.testBit n = true ∧ l.all (same ub (p, n)) = true := by
  induction l generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons w l ih =>
    unfold sepFold at h
    cases hz : Nat.beq acc 0
    · rw [hz, Bool.cond_false] at h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨ha, hw⟩ := sepStep_bit hn h1
      exact ⟨ha, by simp [hw, h2]⟩
    · rw [hz, Bool.cond_true, Nat.zero_testBit] at h
      exact Bool.noConfusion h
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
    (hpos : posRows.all (posOK T) = true)
    (h : sepAuto u T posRows rest a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm⟩, hp, hne⟩ := List.any_eq_true.mp h
  have hp' := List.all_eq_true.mp hpos (p, pm) hp
  simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp'
  obtain ⟨⟨hp1, hp2⟩, hpm⟩ := hp'
  have hpm_eq : pm = Nat.shiftLeft 1 p := Nat.eq_of_beq_eq_true hpm
  subst hpm_eq
  have hnz : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) ≠ 0 := by
    intro hz; rw [hz, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  have hex : ∃ n, (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n = true := by
    by_contra hnone
    apply hnz
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.zero_testBit]
    cases hb : (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n
    · rfl
    · exact False.elim (hnone ⟨n, hb⟩)
  obtain ⟨n, hn_bit⟩ := hex
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 64 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 64 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 64 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 64 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 64 := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    rw [this] at hn_bit; exact Bool.noConfusion hn_bit
  unfold sepMask at hn_bit
  obtain ⟨hm2, hrest⟩ := sepFold_bit hn64 rest _ hn_bit
  have ⟨hm1, hb_ok⟩ : (bif ka then sepStep u (Nat.shiftLeft 1 p) (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!kb || same u (p, n) b) = true := by
    cases kb
    · exact ⟨hm2, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm2; exact ⟨h1, by simp [h2]⟩
  have ⟨hm0, ha_ok⟩ : (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!ka || same u (p, n) a) = true := by
    cases ka
    · exact ⟨hm1, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm1; exact ⟨h1, by simp [h2]⟩
  obtain ⟨hxt, hz_ok⟩ := sepStep_bit hn64 hm0
  rw [tb_xor, full_testBit, decide_eq_true hn64, Bool.true_xor, Bool.not_eq_true'] at hxt
  have hsepOK : sepOK T (p, n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn64, hp2, hxt]
  have hsepEv : sepEval u rest a b (nb o a b) ka kb (p, n) = true := by
    simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
  exact sep_sound hsepOK hsepEv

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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
  | 0 => 0x2222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f0
  | 3 => 0x0000ff000000ff00
  | _ => 0x00000000ffff0000
def loM : Nat → Nat
  | 0 => 0x4444444444444444
  | 1 => 0x3030303030303030
  | 2 => 0x0f000f000f000f00
  | 3 => 0x00ff000000ff0000
  | _ => 0x0000ffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff
  | _ => 0xffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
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
def sigN : List Nat → Row → Row
  | [], r => r
  | i::l, r => sig i (sigN l r)
theorem rename_comp (f g : Row → Row) (a : Sig) : rename f (rename g a) = rename (fun r => g (f r)) a := by
  apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 5) = true) :
    (∀ v, W (permN l v) = rename (sigN l) (W v)) ∧ Function.Surjective (sigN l) := by
  induction l with
  | nil =>
    refine ⟨fun v => ?_, fun r => ⟨r, rfl⟩⟩
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    obtain ⟨ihW, ihS⟩ := ih hl.2
    have hsi : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hl.1⟩ r).2⟩
    refine ⟨fun v => ?_, fun r => by obtain ⟨r1, hr1⟩ := hsi r; obtain ⟨r2, hr2⟩ := ihS r1; exact ⟨r2, by simp [sigN, hr2, hr1]⟩⟩
    change W (permN l (swapN i v)) = rename (sigN (i::l)) (W v)
    rw [ihW (swapN i v), swap_ok i hl.1 v, rename_comp]
    rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true] at hT
  obtain ⟨hW, onto⟩ := permN_ok l hT.1
  intro k' hk run
  have r2 := live_rename run (sigN l) onto
  rw [←hW T, Nat.eq_of_beq_eq_true hT.2] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigN l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, hW]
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
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, i => f i && span f m (i + 1)
theorem span_ok {f : Nat → Bool} : ∀ {m lo : Nat}, span f m lo = true → ∀ i, lo ≤ i → i < lo + m → f i = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, h, i, h1, h2 => by
    simp only [span, Bool.and_eq_true] at h
    by_cases he : i = lo
    · subst he; exact h.1
    · exact span_ok h.2 i (by omega) (by omega)
abbrev sp (f : Nat → Bool) (m lo : Nat) : Prop := ∀ j, lo ≤ j → j < lo + m → f j = true
theorem range_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (by omega) hc

def mkCutF (u : Bool) (zAt : Nat → SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := zAt c.1
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2) c.2)

structure FTabs where
  nCuts : Nat
  cutAt : Nat → CutV
  posRows : List (Nat × Nat)
  nKws : Nat
  kwAt : Nat → KwD
  nPerms : Nat
  permAt : Nat → List Nat

def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp

inductive BTree (α : Type) where
  | l (vs : List α)
  | n (a b : BTree α)
abbrev TL {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev TN {α : Type} (a b : BTree α) : BTree α := BTree.n a b
def BTree.go {α : Type} : BTree α → Nat → List α
  | .l vs, _ => vs
  | .n a b, k => bif Nat.beq (k % 2) 0 then a.go (k / 2) else b.go (k / 2)
def BTree.get {α : Type} (d : α) (t : BTree α) (i : Nat) : α :=
  (t.go (i / 8)).getD (i % 8) d

def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 5000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    !u && Nat.blt j t.nKws && Nat.beq kd.length (k+1) && kwList kd (t.kwAt j)
  else
    let code := i - 5000
    let pi := code % t.nPerms
    let nj := code / t.nPerms
    Nat.blt pi t.nPerms && Nat.blt nj nextN &&
      let pl := t.permAt pi
      let kd := kidN rest a b z ka kb
      beqL (bif pl.isEmpty then kd else sortN (kd.map (permN pl))) (nextAt nj)

def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, x, acc =>
    let v := x % 4096
    bif Nat.beq v 0 then acc else swAt (v - 1) :: unpackW swAt n (x / 4096) acc
def getW (swAt : Nat → Nat) (p : Nat × Nat) : List Nat :=
  unpackW swAt 5 p.1 (unpackW swAt 5 p.2 [])
def unpackSh1 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let v := x % 4096
    bif Nat.beq v 0 then [] else (v - 1) :: unpackSh1 n (x / 4096)
def takeSh : List Nat → List Nat × List Nat
  | [] => ([], [])
  | w :: ws =>
    let h := unpackSh1 5 w
    bif w.testBit 60 then
      let r := takeSh ws
      (h ++ r.1, r.2)
    else (h, ws)
def unpackSp : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | w :: ws =>
    let v0 := w % 1073741824
    let v1 := (w / 1073741824) % 1073741824
    let h0 := v0 / 2048
    let h1 := v1 / 2048
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (v1 % 64, (v1 / 64) % 32, h1 - 1) :: rest
    bif Nat.beq h0 0 then r1 else (v0 % 64, (v0 / 64) % 32, h0 - 1) :: r1
def splitIdx (idx : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat) × List (Nat × Nat × Nat)
  | [] => ([], [])
  | (p, cid, h) :: xs =>
    bif Nat.beq p idx then
      let r := splitIdx idx xs
      ((cid, h) :: r.1, r.2)
    else ([], (p, cid, h) :: xs)
def allPairsIdx (f : Nat × Nat × List Nat → List (Nat × Nat) → Bool) :
    Nat → List (Nat × Nat × List Nat) → List (Nat × Nat × Nat) → Bool
  | _, [], _ => true
  | idx, p :: ps, sp =>
    let r := splitIdx idx sp
    f p r.1 && allPairsIdx f (idx + 1) ps r.2
theorem allPairsIdx_ok {f idx ps sp} (h : allPairsIdx f idx ps sp = true) :
    ∀ p ∈ ps, ∃ hs, f p hs = true := by
  induction ps generalizing idx sp with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    simp only [allPairsIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, h.1⟩
    · exact ih h.2 p hp

def keepsIdx : List (Bool × Bool × Nat) := [(true,true,0),(true,false,1),(false,true,2),(false,false,3)]
def kidOK (u : Bool) (T : Nat) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (rest : List Nat) (hints : List (Nat × Nat)) (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  shCuts.any (cutEval u k rest a b z kk.1 kk.2.1) ||
  sepAuto u T t.posRows rest a b z kk.1 kk.2.1

def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u T k rlen nextN nextAt t shCuts p.2.2 hints p.1 p.2.1 z oBase)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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

def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs
  let shCuts := (sh.1.filter (fun i => Nat.blt i t.nCuts)).map t.cutAt
  asc s && !(mem1 T s) && allPairsIdx (pairOK u T k nextN nextAt t shCuts s) 0 (pairs s) (unpackSp sh.2)

abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts, CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T) = true ∧
  (∀ i < t.nKws, kwOK T (t.kwAt i) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2

def LevelNF (u : Bool) (T k n : Nat) (stAt : Nat → List Nat) : Prop :=
  ∀ j < n, Impossible u (W T) k ((stAt j).map W).toFinset

theorem cutsGoodF {u R T nZ nC} {zAt : Nat → SliceD} {cAt : Nat → Nat × List (Nat × Nat × Nat)}
    (hZ : ∀ i < nZ, SliceN u R T (zAt i))
    (hC : span (fun i => Nat.blt (cAt i).1 nZ) nC 0 = true) :
    ∀ i < nC, CutP u R T (mkCutF u zAt (cAt i)) := by
  intro i hi
  have hlt : (cAt i).1 < nZ := by simpa only [Nat.blt_eq] using span_ok hC i (Nat.zero_le i) (by omega)
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ (cAt i).1 hlt
  have ps : PS u f (roots.map observe) (initPool (zAt (cAt i).1).1 (zAt (cAt i).1).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok (cAt i).2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCutF] using b1

theorem stStepF {u R T E t k nextN nextAt s hs} (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hn : LevelNF u T k nextN nextAt)
    (h : stOKF u T t k nextN nextAt s hs = true) : Impossible u (W T) (k+1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOKF,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ s.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x s = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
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
  obtain ⟨x,hx⟩ := allPairsIdx_ok hz p hp

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ s ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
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
    have hki : ∃ ki, (ja, jb, ki) ∈ keepsIdx := by
      cases ja <;> cases jb
      · exact ⟨3, by simp [keepsIdx]⟩
      · exact ⟨2, by simp [keepsIdx]⟩
      · exact ⟨1, by simp [keepsIdx]⟩
      · exact ⟨0, by simp [keepsIdx]⟩
    obtain ⟨ki, hkim⟩ := hki
    have hk := List.all_eq_true.mp hf (ja, jb, ki) hkim
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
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
    rcases hk with ((hk | hk) | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) := hk
      omega
    · obtain ⟨ch,_,hch⟩ := List.any_eq_true.mp hk
      have hi := (Bool.and_eq_true _ _ |>.mp hch).2
      let i := ch.2
      change hintOK u k nextN nextAt t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb i = true at hi
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ s := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 5000
        · rw [h2,Bool.cond_false] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
          rw [←kid_fin]
          cases hpl : (t.permAt ((i - 5000) % t.nPerms)).isEmpty
          · rw [hpl, Bool.cond_false] at he
            apply perm_sound (t.permAt ((i - 5000) % t.nPerms)) (ht.p _ hpi)
            have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 5000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 5000) / t.nPerms)).map W).toFinset := by
              rw [←beqL_ok he]
              ext v
              simp only [List.mem_toFinset,List.mem_map,mem_sortN]
            rw [this]
            exact hn _ hnj
          · rw [hpl, Bool.cond_true] at he
            rw [beqL_ok he]
            exact hn _ hnj
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hi
          obtain ⟨⟨⟨hu, hlt_kw⟩, hlen⟩, hkw⟩ := hi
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
                · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                · rfl
            unfold kidN kidW
            cases ja <;> cases jb <;> simp [kept,il]
          subst hu
          exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
    · exact sepAuto_sound b.lt ht.s hk
  have rp : (((s.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (s.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((s.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (s.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (s.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

theorem levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List Nat}
    (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hI : LevelNF u T k nextN nextAt)
    (h : ∀ j, 0 ≤ j → j < curN → stOKF u T t k nextN nextAt (curSt j) (curH j) = true) :
    LevelNF u T (k+1) curN curSt :=
  fun j hj => stStepF hB ht hI (h j (Nat.zero_le j) hj)

theorem lowSearchF {u R T E K curN} {curSt : Nat → List Nat} (hB : baseOK T R E = true)
    (hI : LevelNF u T K curN curSt) (h0 : 0 < curN) (heq : beqL (curSt 0) (R.map xN) = true) :
    LowN u R T (K+1) := by
  apply lowOf hB
  have h := hI 0 h0
  rw [beqL_ok heq] at h
  simpa only [rootsW,List.map_map,Function.comp_def] using h

noncomputable def swT : BTree Nat := TN (TN (TN (TN (TN (TN (
  TL [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x2aaa2aaa2aaa2aaa,0xff00ff00ff00ff00,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c0]) (
  TL [0xff00ff00ff00ff0,0xfff00000fff00000,0x222a222a222a222a,0xffffccc0ffffccc0,0xa0aaa0a0a0aaa0a0,0xe0e0e0e0e0e0e0e0,0xeeee0000eeee0000,0xf2f2f2f2f2f2f2f2])) (
  TL [0x505050f0505050f0,0xa0a0aaa0a0a0aaa,0xf8f8f8f0f8f8f8f0,0xc8c8c8c0c8c8c8c0,0xe0e0e0c0e0e0e0c,0xa0a0a000a0a0a00,0xc0c0ccc0c0c0ccc,0xc0c0c0f0c0c0c0f0])) (TN (TN (
  TL [0xffcc0000ffcc,0xf0c0f0c0f0c0f0c,0x8f8f8f008f8f8f00,0xf0f0f080f0f0f08,0x3f3f3f003f3f3f00,0xcfcfcf00cfcfcf00,0xc0c0c0c0c0c0c0c,0x5f4c5f4c5f4c5f4c]) (
  TL [0xbabababababababa,0x5500550055005500,0xffffffff00000000,0x7777707077777070,0xeeeeeeee,0xeeeee0e0eeeee0e0,0xf0f0fafaf0f0fafa,0xddddd0d0ddddd0d0])) (
  TL [0x337f0000337f0000,0xf3f3f0f0f3f3f0f0,0xffaaff00ffaaff00,0xccc8ccc0ccc8ccc0,0xaaa2aaa2aaa2aaa2,0x444c444c444c444c,0xeeeaccc0eeeaccc0,0xccc0eeeaccc0eeea]))) (TN (TN (TN (
  TL [0xfcfcfc00fcfcfc00,0xffffc0c0ffffc0c0,0xaaaaaa80aaaaaa80,0xfcfcfcc0fcfcfcc0,0xa8a8a800a8a8a800,0x5757570057575700,0xa8a8a8a8a8a8a8a8,0x3c3c3c003c3c3c00]) (
  TL [0x33ff20a033ff20a0,0xfafac800fafac800,0xffccff80ffccff80,0x33007f0033007f00,0xfafa0000fafa,0xfaf80000faf8,0xffffcc00ffffcc00,0x3300330033003300])) (
  TL [0xffffaa88ffffaa88,0xccccccc0ccccccc0,0xf0f0f0c0f0f0f0c,0x8888a8a88888a8a8,0xc0c0c0ccc0c0c0cc,0x808080808080808,0x888800008888,0xcececececececece])) (TN (
  TL [0xffa8ffa8ffa8ffa8,0xa8a80000a8a8,0x3c3c3c3c3c3c3c3c,0xff3cff3cff3cff3c,0x3c3c00003c3c,0x2828282828282828,0x8282828282828282,0x2a2a2aaa2a2a2aaa]) (
  TL [0xb3b3a0a0b3b3a0a0,0xa0ffa0a0a0ffa0a0,0xf0fff0f0f0fff0f0,0xc8c80000c8c80000,0x3377000033770000,0xcc88cc88cc88cc88,0x3232fafa3232fafa,0xf0a0f0a0f0a0f0a0])))) (TN (TN (TN (TN (
  TL [0xfefefefefefefefe,0xee00ee00ee00ee,0xeeeeeeeeeeeeeeee,0xe8e8e8c0e8e8e8c0,0x8f8f8f808f8f8f80,0x4c4c4c4c4c4c4c4c,0xaaaaaa88aaaaaa88,0xaaaaaa00aaaaaa00]) (
  TL [0xaaff0000aaff0000,0xfafaf0f0fafaf0f0,0x33ff000033ff0000,0xaa22aa22aa22aa22,0xf030f030f030f030,0xf000f000f000f00,0xf3f0f3f0f3f0f3f0,0xff30ff30ff30ff30])) (
  TL [0xff880000ff88,0xfffffff0fffffff0,0x8888f8f88888f8f8,0xff00fff0ff00fff0,0x202020202020202,0xc4c4c4c4c4c4c4c4,0xddd0ddd0ddd0ddd0,0xf0c0f0c0f0c0f0c0])) (TN (TN (
  TL [0x444444cc444444cc,0x8f8f8f888f8f8f88,0x2f2f2f002f2f2f00,0xd0d0d0d0d0d0d0d0,0xa0a0a0a0a0a0a0a,0x3333330033333300,0xf0caf8c0f0caf8c,0x2a2a2a2a2a2a2a2a]) (
  TL [0xc0caeae0c0caeae,0xffffa8a8ffffa8a8,0x5454545454545454,0xfafaf8f8fafaf8f8,0xffff2222ffff2222,0xf4f4f4f4f4f4f4f4,0xffff0a0affff0a0a,0xffffaaaaffffaaaa])) (
  TL [0xc00cc00cc00cc00c,0xaaaa8880aaaa8880,0xa2a2a2a2a2a2a2a2,0x88008800880088,0x2222222222222222,0xcccc0000cccc0000,0x3333000033330000,0xffa00000ffa00000]))) (TN (TN (TN (
  TL [0xa222a000a222a,0xecececccecececcc,0xfafafaf0fafafaf0,0x5a5a5af05a5a5af0,0x8888880088888800,0x7f7f7f007f7f7f00,0xf0f0f000f0f0f00,0xf8f8f8f8f8f8f8f8]) (
  TL [0xc800c800c800c8,0x3700370037003700,0xfac8fac8fac8fac8,0xaf8caf8caf8caf8c,0x7350735073507350,0xcae0cae0cae0cae,0xeeee0000eeee,0x88aa88aa88aa88aa])) (
  TL [0xc0c00000c0c,0x3030303030303030,0xccccfcfcccccfcfc,0xcc0ccc0ccc0ccc0c,0xcc000000cc,0xf000f000f000f0,0x44cc44cc44cc44cc,0xc8c8c8c8c8c8c8c8])) (TN (
  TL [0xaeaeae0caeaeae0c,0x5070507050705070,0xa0a2a2a0a0a2a2a,0xaaaa8888aaaa8888,0x88888a8a88888a8a,0x8880888088808880,0xeeec0000eeec,0xa080a080a080a08]) (
  TL [0xfffafff0fffafff0,0xfa00f000fa00f0,0xc000c000c000c,0xfcf0fcf0fcf0fcf0,0xcc00cc00cc00cc00,0x33f033f033f033f0,0xa0a2a0a2a0a2a0a2,0xa0a8a0a8a0a8a0a8]))))) (TN (TN (TN (TN (TN (
  TL [0x8080808080808080,0xaaa0aaa0aaa0aaa,0xffff0000ffff0000,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xfe00fe00fe00fe,0xffaaffaaffaaffaa]) (
  TL [0xbbbb0000bbbb0000,0xff000000ff0000,0x3232323232323232,0xfafafafafafafafa,0xfafa0000fafa0000,0xa000a000a000a,0xf0f00000f0f0000,0x88cc88cc88cc88cc])) (
  TL [0xffff8080ffff8080,0xecececececececec,0xffa0ffa0ffa0ffa0,0xcccc0000cccc,0xfff8fff8fff8fff8,0xecec0000ecec,0xff70ff70ff70ff70,0xffffff88ffffff88])) (TN (TN (
  TL [0xccc0ccc0ccc0ccc0,0xeeeceeeceeeceeec,0x44444c4c44444c4c,0x5f5f5f4c5f5f5f4c,0xaaaaaaa0aaaaaaa0,0x4c4c4ccc4c4c4ccc,0xcccccc00cccccc00,0xeeeeeecceeeeeecc]) (
  TL [0xbbbbb0b0bbbbb0b0,0xfafac8c8fafac8c8,0xfafa3232fafa3232,0xf5f5c4c4f5f5c4c4,0xa0acece0a0acece,0xfcfca8a8fcfca8a8,0xf3f3a2a2f3f3a2a2,0xfcfc5454fcfc5454])) (
  TL [0x3330fff03330fff0,0xf000f000f000f000,0xf333f000f333f000,0xcc00cc00cc00cc0,0xf330f330f330f330,0xccc0ccc0ccc0ccc,0x3330333033303330,0x333f0000333f0000]))) (TN (TN (TN (
  TL [0xc3c3c300c3c3c300,0x20202aa020202aa,0xfaf8faf8faf8faf8,0xffffa080ffffa080,0x5a5a78785a5a7878,0xaa88a080aa88a080,0xffffff00ffffff00,0xaaaaa0a0aaaaa0a0]) (
  TL [0xaaaa8800aaaa8800,0x3333202033332020,0xf0f0c000f0f0c000,0xff00a000ff00a0,0xeca0eca0eca0eca0,0x32fa32fa32fa32fa,0xb3a0b3a0b3a0b3a0,0xa080a080a080a080])) (
  TL [0xff0aff0aff0aff0a,0xa0a00000a0a,0xcccceeeecccceeee,0xcc00cc00cc00cc,0xc0c00000c0c0,0xfffcfffcfffcfffc,0xfcfc0000fcfc,0xff0cff0cff0cff0c])) (TN (
  TL [0x808080aa808080aa,0xf0f0f000f0f0f000,0x888888aa888888aa,0xcfcfcfc0cfcfcfc0,0x545454fc545454fc,0x8a8a8a008a8a8a00,0x8a8a8a8a8a8a8a8a,0x80808aa080808aa]) (
  TL [0xfa00fa00fa00fa,0xc8c8fafac8c8fafa,0xccc4ccc4ccc4ccc4,0xdcdc5050dcdc5050,0x5050505050505050,0xfcfcf0f0fcfcf0f0,0x7373505073735050,0x5550fff05550fff0])))) (TN (TN (TN (TN (
  TL [0xff88ff88ff88ff88,0xffff8888ffff8888,0xeaeaeac0eaeaeac0,0x5f5f5f005f5f5f00,0xaa88aa88aa88aa88,0xe0e0e0c0e0e0e0c0,0xfcfcfc54fcfcfc54,0xaaaa0000aaaa]) (
  TL [0xc0f0c0f0c0f0c0f0,0x2222aaaa2222aaaa,0x8888aaaa8888aaaa,0xfff0f0f0fff0f0f0,0xa0a0aaaaa0a0aaaa,0x5555000055550000,0xf0f00000f0f00000,0x22aa22aa22aa22aa])) (
  TL [0xff00ffccff00ffcc,0xdddddd00dddddd00,0xcc44cc44cc44cc44,0xf050f050f050f050,0xaa80aa80aa80aa80,0xc0c0c000c0c0c000,0xaaa8aaa8aaa8aaa8,0xfffc0000fffc])) (TN (TN (
  TL [0xff00ffaaff00ffaa,0xc0c0c0eac0c0c0ea,0xaa000000aa,0xc0c0cae0c0c0cae,0x2a2a2a002a2a2a00,0xffc0ffc0ffc0ffc0,0xffffffc0ffffffc0,0xffc00000ffc0]) (
  TL [0x3333222233332222,0xf0f0a0a0f0f0a0a,0xf0f0c0c0f0f0c0c,0xaaaa2222aaaa2222,0xf0f0fcfcf0f0fcfc,0x3333303033333030])) (
  TL [0x50f050f050f050f0,0xaaccaaccaaccaacc,0x54fc54fc54fc54fc,0xfc00fc00fc00fc,0xaa00aa00aa00aa00,0xa0eca0eca0eca0ec,0xf0fcf0fcf0fcf0fc,0xececa0a0ececa0a0]))) (TN (TN (TN (
  TL [0xfffff0f0fffff0f0,0xaaa0aaa0aaa0aaa0,0xffec0000ffec,0xffffa0a0ffffa0a0,0xffffccccffffcccc,0xf080f080f080f08,0x7070707070707070,0xffffffccffffffcc]) (
  TL [0xffff3030ffff3030,0xfffff000fffff000,0xa0aaa0aaa0aaa0aa,0x3332333233323332,0xfffafffafffafffa,0x5550555055505550,0xa8fca8fca8fca8fc,0xe0e0e0e0e0e0e0e])) (
  TL [0xc0ccc0ccc0ccc0cc,0xaa00aa00aa00aa,0x4444444444444444,0xaaaa0000aaaa0000,0x7770777077707770,0xc8c0c8c0c8c0c8c0,0xfaf0faf0faf0faf0,0x3230323032303230])) (TN (
  TL [0xaa880000aa88,0x55445f4c55445f4c,0xaa0aaa0aaa0aaa0a,0xffccf0c0ffccf0c0,0x8888888088888880,0xfafafaf8fafafaf8,0xa0a0a080a0a0a08,0x4444444c4444444c]) (
  TL [0xfcc0fcc0fcc0fcc,0xa8a8a0a0a8a8a0a0,0xffccff00ffccff00,0xfcccf000fcccf000,0xccfc00f0ccfc00f0,0xa2a2a0a0a2a2a0a0,0xccc0fff0ccc0fff0,0x33f300f033f300f0])))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s11_T : Nat := 0xe8e8e8e8e8e8e8e8
def s11_R : List Nat := [0, 1, 2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s11_Y : ∀ i < 0, SliceN true s11_R s11_T (s11_zAt i) := by omega
noncomputable def s11_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s11_cutAt (i : Nat) : CutV := mkCutF true s11_zAt (s11_cAt i)
noncomputable def s11_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s11_permAt (_ : Nat) : List Nat := []
noncomputable def s11_t : FTabs := ⟨0, s11_cutAt, [(3,8),(5,32),(6,64)], 0, s11_kwAt, 0, s11_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_W : FTabsP true s11_R s11_T s11_t :=
  ⟨cutsGoodF s11_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s11_T (s11_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s11_T (s11_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s11_st2 (_ : Nat) : List Nat := []
theorem s11_I2 : LevelNF true s11_T 2 0 s11_st2 := by intro j hj; omega
noncomputable def s11_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s11_st3 (i : Nat) : List Nat := getW swAt (s11_stT3.get (0,0) i)
noncomputable def s11_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s11_h3 (i : Nat) : List Nat := s11_hT3.get [] i
noncomputable def s11_chk3 (j : Nat) : Bool := stOKF true s11_T s11_t 2 0 s11_st2 (s11_st3 j) (s11_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s11_C3 : sp s11_chk3 1 0 := span_ok (by decide +kernel)
theorem s11_I3 : LevelNF true s11_T 3 1 s11_st3 := levelStepF s11_B s11_W s11_I2 s11_C3
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchF s11_B s11_I3 (by omega) (by decide +kernel)

def s20_T : Nat := 0xe880e880e880e880
def s20_R : List Nat := [0, 1, 2, 3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xcccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s20_B s11_B s11_L (by decide +kernel)
theorem s20_S1 : SliceN true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s20_B s11_B s11_L (by decide +kernel)
theorem s20_S2 : SliceN true s20_R s20_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s20_B s11_B s11_L (by decide +kernel)
theorem s20_S3 : SliceN true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s20_B s11_B s11_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,4,[0,2,3])
  | 1 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | 2 => (0xff00ff00ff00ff00,4,[0,1,2])
  | 3 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 4, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
  · exact s20_S1
  · exact s20_S2
  · exact s20_S3
noncomputable def s20_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s20_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s20_cT.get (0,[]) i
noncomputable def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
noncomputable def s20_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s20_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [0]
  | 5 => [0,2]
  | 6 => [2,1,0]
  | 7 => [0,1]
  | 8 => [0,2,1]
  | 9 => [1,2,0,1]
  | 10 => [1,2,0,1,0]
  | _ => []
noncomputable def s20_t : FTabs := ⟨4, s20_cutAt, [(7,128),(11,2048),(13,8192),(14,16384)], 0, s20_kwAt, 11, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s20_st2 (_ : Nat) : List Nat := []
theorem s20_I2 : LevelNF true s20_T 2 0 s20_st2 := by intro j hj; omega
noncomputable def s20_stT3 : BTree (Nat × Nat) := 
  TL [(0x5003002004,0),(0x5008007006,0)]
noncomputable def s20_st3 (i : Nat) : List Nat := getW swAt (s20_stT3.get (0,0) i)
noncomputable def s20_hT3 : BTree (List Nat) := 
  TL [[],[8193]]
noncomputable def s20_h3 (i : Nat) : List Nat := s20_hT3.get [] i
noncomputable def s20_chk3 (j : Nat) : Bool := stOKF true s20_T s20_t 2 0 s20_st2 (s20_st3 j) (s20_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C3 : sp s20_chk3 2 0 := span_ok (by decide +kernel)
theorem s20_I3 : LevelNF true s20_T 3 2 s20_st3 := levelStepF s20_B s20_W s20_I2 s20_C3
noncomputable def s20_stT4 : BTree (Nat × Nat) := 
  TL [(0x5003002001009,0),(0x500300200100a,0),(0x5003002007006,0)]
noncomputable def s20_st4 (i : Nat) : List Nat := getW swAt (s20_stT4.get (0,0) i)
noncomputable def s20_hT4 : BTree (List Nat) := 
  TL [[3,10255363],[],[16385,10264839]]
noncomputable def s20_h4 (i : Nat) : List Nat := s20_hT4.get [] i
noncomputable def s20_chk4 (j : Nat) : Bool := stOKF true s20_T s20_t 3 2 s20_st3 (s20_st4 j) (s20_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C4 : sp s20_chk4 3 0 := span_ok (by decide +kernel)
theorem s20_I4 : LevelNF true s20_T 4 3 s20_st4 := levelStepF s20_B s20_W s20_I3 s20_C4
noncomputable def s20_stT5 : BTree (Nat × Nat) := 
  TL [(0x5003002001006,0)]
noncomputable def s20_st5 (i : Nat) : List Nat := getW swAt (s20_stT5.get (0,0) i)
noncomputable def s20_hT5 : BTree (List Nat) := 
  TL [[0x3004002001,0x273af0809c48c2,0x273cf0c09c50c3,0x274031809cf8c5,0x274832009d18c7]]
noncomputable def s20_h5 (i : Nat) : List Nat := s20_hT5.get [] i
noncomputable def s20_chk5 (j : Nat) : Bool := stOKF true s20_T s20_t 4 3 s20_st4 (s20_st5 j) (s20_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C5 : sp s20_chk5 1 0 := span_ok (by decide +kernel)
theorem s20_I5 : LevelNF true s20_T 5 1 s20_st5 := levelStepF s20_B s20_W s20_I4 s20_C5
noncomputable def s20_stT6 : BTree (Nat × Nat) := 
  TL [(0x5003002001,0)]
noncomputable def s20_st6 (i : Nat) : List Nat := getW swAt (s20_stT6.get (0,0) i)
noncomputable def s20_hT6 : BTree (List Nat) := 
  TL [[0x3004002001,0x271610409c4840,0x272010c09c6042,0x272411409c8844]]
noncomputable def s20_h6 (i : Nat) : List Nat := s20_hT6.get [] i
noncomputable def s20_chk6 (j : Nat) : Bool := stOKF true s20_T s20_t 5 1 s20_st5 (s20_st6 j) (s20_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s20_C6 : sp s20_chk6 1 0 := span_ok (by decide +kernel)
theorem s20_I6 : LevelNF true s20_T 6 1 s20_st6 := levelStepF s20_B s20_W s20_I5 s20_C6
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchF s20_B s20_I6 (by omega) (by decide +kernel)

def s17_T : Nat := 0xe8a8e880e8a8e880
def s17_R : List Nat := [0, 1, 2, 3, 4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s17_B s20_B s20_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 1, SliceN true s17_R s17_T (s17_zAt i) := by
  intro i hi; interval_cases i
  · exact s17_S0
noncomputable def s17_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s17_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s17_cT.get (0,[]) i
noncomputable def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
noncomputable def s17_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s17_permAt (_ : Nat) : List Nat := []
noncomputable def s17_t : FTabs := ⟨1, s17_cutAt, [(7,128),(11,2048),(19,524288),(13,8192),(14,16384),(21,2097152),(30,0x40000000)], 0, s17_kwAt, 0, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s17_st6 (_ : Nat) : List Nat := []
theorem s17_I6 : LevelNF true s17_T 6 0 s17_st6 := by intro j hj; omega
noncomputable def s17_stT7 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s17_st7 (i : Nat) : List Nat := getW swAt (s17_stT7.get (0,0) i)
noncomputable def s17_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s17_h7 (i : Nat) : List Nat := s17_hT7.get [] i
noncomputable def s17_chk7 (j : Nat) : Bool := stOKF true s17_T s17_t 6 0 s17_st6 (s17_st7 j) (s17_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s17_C7 : sp s17_chk7 1 0 := span_ok (by decide +kernel)
theorem s17_I7 : LevelNF true s17_T 7 1 s17_st7 := levelStepF s17_B s17_W s17_I6 s17_C7
theorem s17_L : LowN true s17_R s17_T 8 := lowSearchF s17_B s17_I7 (by omega) (by decide +kernel)

def s16_T : Nat := 0xfee8fee8fee8fee8
def s16_R : List Nat := [0, 1, 2, 3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
theorem s16_S0 : SliceN true s16_R s16_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s16_B s11_B s11_L (by decide +kernel)
theorem s16_S1 : SliceN true s16_R s16_T (0x3333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) s16_B s11_B s11_L (by decide +kernel)
theorem s16_S2 : SliceN true s16_R s16_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s16_B s11_B s11_L (by decide +kernel)
theorem s16_S3 : SliceN true s16_R s16_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s16_B s11_B s11_L (by decide +kernel)
def s16_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s16_Y : ∀ i < 4, SliceN true s16_R s16_T (s16_zAt i) := by
  intro i hi; interval_cases i
  · exact s16_S0
  · exact s16_S1
  · exact s16_S2
  · exact s16_S3
noncomputable def s16_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s16_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s16_cT.get (0,[]) i
noncomputable def s16_cutAt (i : Nat) : CutV := mkCutF true s16_zAt (s16_cAt i)
noncomputable def s16_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s16_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | 6 => [1,0]
  | 7 => [0,1]
  | 8 => [0,2,1]
  | 9 => [1,2,0,1]
  | 10 => [0,1,2]
  | 11 => [0,1,2,1]
  | _ => []
noncomputable def s16_t : FTabs := ⟨4, s16_cutAt, [(3,8),(5,32),(9,512),(6,64),(12,4096),(10,1024),(7,128)], 0, s16_kwAt, 12, s16_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s16_W : FTabsP true s16_R s16_T s16_t :=
  ⟨cutsGoodF s16_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s16_T (s16_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s16_T (s16_permAt j)) 12 0 = true) i (Nat.zero_le i) hi⟩
def s16_st2 (_ : Nat) : List Nat := []
theorem s16_I2 : LevelNF true s16_T 2 0 s16_st2 := by intro j hj; omega
noncomputable def s16_stT3 : BTree (Nat × Nat) := 
  TL [(0xe00d00c001,0),(0x300200100f,0)]
noncomputable def s16_st3 (i : Nat) : List Nat := getW swAt (s16_stT3.get (0,0) i)
noncomputable def s16_hT3 : BTree (List Nat) := 
  TL [[12290],[]]
noncomputable def s16_h3 (i : Nat) : List Nat := s16_hT3.get [] i
noncomputable def s16_chk3 (j : Nat) : Bool := stOKF true s16_T s16_t 2 0 s16_st2 (s16_st3 j) (s16_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C3 : sp s16_chk3 2 0 := span_ok (by decide +kernel)
theorem s16_I3 : LevelNF true s16_T 3 2 s16_st3 := levelStepF s16_B s16_W s16_I2 s16_C3
noncomputable def s16_stT4 : BTree (Nat × Nat) := 
  TL [(0xd010003002001,0),(0x5011003002001,0),(0x5003002001012,0)]
noncomputable def s16_st4 (i : Nat) : List Nat := getW swAt (s16_stT4.get (0,0) i)
noncomputable def s16_hT4 : BTree (List Nat) := 
  TL [[8193,10254848],[4,10267401],[]]
noncomputable def s16_h4 (i : Nat) : List Nat := s16_hT4.get [] i
noncomputable def s16_chk4 (j : Nat) : Bool := stOKF true s16_T s16_t 3 2 s16_st3 (s16_st4 j) (s16_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C4 : sp s16_chk4 3 0 := span_ok (by decide +kernel)
theorem s16_I4 : LevelNF true s16_T 4 3 s16_st4 := levelStepF s16_B s16_W s16_I3 s16_C4
noncomputable def s16_stT5 : BTree (Nat × Nat) := 
  TL [(0x5003013002001,0)]
noncomputable def s16_st5 (i : Nat) : List Nat := getW swAt (s16_stT5.get (0,0) i)
noncomputable def s16_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,0x272870c09c99c2,0x271c71809c69c5,0x2744b1c09ca9c7,0x2742b2009cb1c8]]
noncomputable def s16_h5 (i : Nat) : List Nat := s16_hT5.get [] i
noncomputable def s16_chk5 (j : Nat) : Bool := stOKF true s16_T s16_t 4 3 s16_st4 (s16_st5 j) (s16_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C5 : sp s16_chk5 1 0 := span_ok (by decide +kernel)
theorem s16_I5 : LevelNF true s16_T 5 1 s16_st5 := levelStepF s16_B s16_W s16_I4 s16_C5
noncomputable def s16_stT6 : BTree (Nat × Nat) := 
  TL [(0x5003002001,0)]
noncomputable def s16_st6 (i : Nat) : List Nat := getW swAt (s16_stT6.get (0,0) i)
noncomputable def s16_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0x271650409c4940,0x272050c09c6142,0x272451409c8944]]
noncomputable def s16_h6 (i : Nat) : List Nat := s16_hT6.get [] i
noncomputable def s16_chk6 (j : Nat) : Bool := stOKF true s16_T s16_t 5 1 s16_st5 (s16_st6 j) (s16_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s16_C6 : sp s16_chk6 1 0 := span_ok (by decide +kernel)
theorem s16_I6 : LevelNF true s16_T 6 1 s16_st6 := levelStepF s16_B s16_W s16_I5 s16_C6
theorem s16_L : LowN true s16_R s16_T 7 := lowSearchF s16_B s16_I6 (by omega) (by decide +kernel)

def s13_T : Nat := 0xeee8eee8eee8eee8
def s13_R : List Nat := [0, 1, 2, 3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s13_B s11_B s11_L (by decide +kernel)
def s13_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | _ => (0,0,[])
theorem s13_Y : ∀ i < 1, SliceN true s13_R s13_T (s13_zAt i) := by
  intro i hi; interval_cases i
  · exact s13_S0
noncomputable def s13_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s13_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s13_cT.get (0,[]) i
noncomputable def s13_cutAt (i : Nat) : CutV := mkCutF true s13_zAt (s13_cAt i)
noncomputable def s13_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s13_permAt (_ : Nat) : List Nat := []
noncomputable def s13_t : FTabs := ⟨1, s13_cutAt, [(3,8),(5,32),(9,512),(6,64),(10,1024)], 0, s13_kwAt, 0, s13_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s13_W : FTabsP true s13_R s13_T s13_t :=
  ⟨cutsGoodF s13_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s13_T (s13_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s13_T (s13_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s13_st3 (_ : Nat) : List Nat := []
theorem s13_I3 : LevelNF true s13_T 3 0 s13_st3 := by intro j hj; omega
noncomputable def s13_stT4 : BTree (Nat × Nat) := 
  TL [(0x5003002001,0)]
noncomputable def s13_st4 (i : Nat) : List Nat := getW swAt (s13_stT4.get (0,0) i)
noncomputable def s13_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s13_h4 (i : Nat) : List Nat := s13_hT4.get [] i
noncomputable def s13_chk4 (j : Nat) : Bool := stOKF true s13_T s13_t 3 0 s13_st3 (s13_st4 j) (s13_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s13_C4 : sp s13_chk4 1 0 := span_ok (by decide +kernel)
theorem s13_I4 : LevelNF true s13_T 4 1 s13_st4 := levelStepF s13_B s13_W s13_I3 s13_C4
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchF s13_B s13_I4 (by omega) (by decide +kernel)

def s19_T : Nat := 0xa880a880a880a880
def s19_R : List Nat := [0, 1, 2, 3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
theorem s19_S0 : SliceN true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s19_B s11_B s11_L (by decide +kernel)
def s19_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s19_Y : ∀ i < 1, SliceN true s19_R s19_T (s19_zAt i) := by
  intro i hi; interval_cases i
  · exact s19_S0
noncomputable def s19_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s19_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s19_cT.get (0,[]) i
noncomputable def s19_cutAt (i : Nat) : CutV := mkCutF true s19_zAt (s19_cAt i)
noncomputable def s19_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s19_permAt (_ : Nat) : List Nat := []
noncomputable def s19_t : FTabs := ⟨1, s19_cutAt, [(7,128),(11,2048),(13,8192)], 0, s19_kwAt, 0, s19_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s19_W : FTabsP true s19_R s19_T s19_t :=
  ⟨cutsGoodF s19_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s19_T (s19_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s19_T (s19_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s19_st3 (_ : Nat) : List Nat := []
theorem s19_I3 : LevelNF true s19_T 3 0 s19_st3 := by intro j hj; omega
noncomputable def s19_stT4 : BTree (Nat × Nat) := 
  TL [(0x5003002001,0)]
noncomputable def s19_st4 (i : Nat) : List Nat := getW swAt (s19_stT4.get (0,0) i)
noncomputable def s19_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s19_h4 (i : Nat) : List Nat := s19_hT4.get [] i
noncomputable def s19_chk4 (j : Nat) : Bool := stOKF true s19_T s19_t 3 0 s19_st3 (s19_st4 j) (s19_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s19_C4 : sp s19_chk4 1 0 := span_ok (by decide +kernel)
theorem s19_I4 : LevelNF true s19_T 4 1 s19_st4 := levelStepF s19_B s19_W s19_I3 s19_C4
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchF s19_B s19_I4 (by omega) (by decide +kernel)

def s18_T : Nat := 0xeae8eae8eae8eae8
def s18_R : List Nat := [0, 1, 2, 3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
theorem s18_S0 : SliceN true s18_R s18_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s18_B s11_B s11_L (by decide +kernel)
def s18_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s18_Y : ∀ i < 1, SliceN true s18_R s18_T (s18_zAt i) := by
  intro i hi; interval_cases i
  · exact s18_S0
noncomputable def s18_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s18_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s18_cT.get (0,[]) i
noncomputable def s18_cutAt (i : Nat) : CutV := mkCutF true s18_zAt (s18_cAt i)
noncomputable def s18_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s18_permAt (_ : Nat) : List Nat := []
noncomputable def s18_t : FTabs := ⟨1, s18_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s18_kwAt, 0, s18_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s18_W : FTabsP true s18_R s18_T s18_t :=
  ⟨cutsGoodF s18_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s18_T (s18_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s18_T (s18_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s18_st3 (_ : Nat) : List Nat := []
theorem s18_I3 : LevelNF true s18_T 3 0 s18_st3 := by intro j hj; omega
noncomputable def s18_stT4 : BTree (Nat × Nat) := 
  TL [(0x5003002001,0)]
noncomputable def s18_st4 (i : Nat) : List Nat := getW swAt (s18_stT4.get (0,0) i)
noncomputable def s18_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s18_h4 (i : Nat) : List Nat := s18_hT4.get [] i
noncomputable def s18_chk4 (j : Nat) : Bool := stOKF true s18_T s18_t 3 0 s18_st3 (s18_st4 j) (s18_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s18_C4 : sp s18_chk4 1 0 := span_ok (by decide +kernel)
theorem s18_I4 : LevelNF true s18_T 4 1 s18_st4 := levelStepF s18_B s18_W s18_I3 s18_C4
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchF s18_B s18_I4 (by omega) (by decide +kernel)

def s25_T : Nat := 0xeae8e880eae8e880
def s25_R : List Nat := [0, 1, 2, 3, 4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN true s25_R s25_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s25_B s16_B s16_L (by decide +kernel)
theorem s25_S1 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s25_B s13_B s13_L (by decide +kernel)
theorem s25_S2 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s25_B s19_B s19_L (by decide +kernel)
theorem s25_S3 : SliceN true s25_R s25_T (0xf000f000f000f0,4,[0, 1, 4]) := mkSlice (w:=4) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S4 : SliceN true s25_R s25_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S5 : SliceN true s25_R s25_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s25_B s19_B s19_L (by decide +kernel)
theorem s25_S6 : SliceN true s25_R s25_T (0x2222222222222222,4,[2, 3, 4]) := mkSlice (w:=1) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S7 : SliceN true s25_R s25_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s25_B s18_B s18_L (by decide +kernel)
theorem s25_S8 : SliceN true s25_R s25_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s25_B s18_B s18_L (by decide +kernel)
theorem s25_S9 : SliceN true s25_R s25_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s25_B s20_B s20_L (by decide +kernel)
theorem s25_S10 : SliceN true s25_R s25_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s25_B s20_B s20_L (by decide +kernel)
theorem s25_S11 : SliceN true s25_R s25_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S12 : SliceN true s25_R s25_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s25_B s13_B s13_L (by decide +kernel)
theorem s25_S13 : SliceN true s25_R s25_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S14 : SliceN true s25_R s25_T (0xcc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S15 : SliceN true s25_R s25_T (0xaa00aa00aa00aa,4,[1, 2, 4]) := mkSlice (w:=1) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S16 : SliceN true s25_R s25_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S17 : SliceN true s25_R s25_T (0xff000000ff0000,4,[0, 1, 2]) := mkSlice (w:=16) s25_B s11_B s11_L (by decide +kernel)
theorem s25_S18 : SliceN true s25_R s25_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s25_B s11_B s11_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4])
  | 1 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 2 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 3 => (0xf000f000f000f0,4,[0,1,4])
  | 4 => (0xf0f00000f0f0,4,[0,1,3])
  | 5 => (0x3333333333333333,5,[0,2,3,4])
  | 6 => (0x2222222222222222,4,[2,3,4])
  | 7 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 8 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 9 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | 10 => (0xffff0000ffff,7,[0,1,2,3])
  | 11 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 12 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 13 => (0xcccc0000cccc,4,[0,2,3])
  | 14 => (0xcc00cc00cc00cc,4,[0,2,4])
  | 15 => (0xaa00aa00aa00aa,4,[1,2,4])
  | 16 => (0xff000000ff00,4,[0,1,2])
  | 17 => (0xff000000ff0000,4,[0,1,2])
  | 18 => (0xaaaa0000aaaa,4,[1,2,3])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 19, SliceN true s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
  · exact s25_S1
  · exact s25_S2
  · exact s25_S3
  · exact s25_S4
  · exact s25_S5
  · exact s25_S6
  · exact s25_S7
  · exact s25_S8
  · exact s25_S9
  · exact s25_S10
  · exact s25_S11
  · exact s25_S12
  · exact s25_S13
  · exact s25_S14
  · exact s25_S15
  · exact s25_S16
  · exact s25_S17
  · exact s25_S18
noncomputable def s25_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(0,[(1,0,2),(2,4,3)]),(9,[(0,0,3),(3,4,1)]),(9,[(0,0,3),(0,1,3)]),(9,[(0,0,3)]),(9,[(0,2,3),(3,4,0)]),(9,[(0,2,3),(3,4,1)]),(9,[(0,1,3),(0,2,3)]),(9,[(0,1,3)])])) (
  TL [(10,[(0,0,1),(0,1,2)]),(0,[(1,1,2)]),(9,[(0,0,2),(0,0,1)]),(0,[(1,0,2),(2,4,1)]),(0,[(1,0,1),(1,4,2)]),(0,[(1,0,3)]),(9,[(0,0,2),(0,4,3),(3,5,1)]),(9,[(0,0,1),(0,4,3)])])) (TN (
  TL [(0,[(1,1,2),(2,4,0)]),(13,[]),(0,[(1,0,1)]),(14,[]),(9,[(0,0,1),(3,4,2)]),(9,[(0,0,2),(3,4,1)]),(10,[(0,0,2),(3,4,1)]),(15,[])]) (
  TL [(0,[(1,1,2),(1,4,3)]),(0,[(1,1,3)]),(18,[]),(10,[(0,1,2),(3,4,0)]),(10,[(0,1,2)]),(0,[(1,2,3),(1,0,2)]),(9,[(0,1,2),(3,4,0)]),(9,[(0,1,2)])]))) (TN (TN (
  TL [(8,[]),(9,[]),(10,[]),(9,[(0,0,1),(0,4,2)]),(9,[(0,0,1),(0,4,2),(3,5,3)]),(10,[(0,0,1),(0,4,2)]),(11,[]),(12,[])]) (
  TL [(9,[(0,0,2),(3,4,3)]),(0,[(1,2,3),(2,4,1)]),(10,[(0,0,2),(3,4,3)]),(0,[(1,2,3)]),(9,[(0,0,1),(0,0,3),(0,1,3)]),(9,[(0,0,1),(0,0,3)]),(10,[(0,0,3),(0,0,1)]),(9,[(0,0,1),(0,1,3)])])) (TN (
  TL [(16,[]),(0,[(1,1,2),(1,0,1)]),(9,[(0,0,1)]),(17,[]),(0,[(1,2,3),(2,4,0)]),(0,[(1,0,2)]),(10,[(0,0,1)]),(9,[(0,0,1),(0,1,2)])]) (
  TL [(9,[(0,1,2),(3,4,3)]),(9,[(0,1,2),(0,4,3),(2,0,5)]),(9,[(0,1,2),(0,4,3)]),(9,[(0,1,2),(0,1,3),(0,2,3)]),(9,[(0,1,2),(0,1,3)]),(0,[(1,1,3),(2,4,0)]),(0,[(1,0,3),(1,2,3)]),(0,[(1,0,2),(1,4,3)])])))
noncomputable def s25_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s25_cT.get (0,[]) i
noncomputable def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
noncomputable def s25_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s25_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [1]
  | 3 => [1,3]
  | _ => []
noncomputable def s25_t : FTabs := ⟨72, s25_cutAt, [(7,128),(11,2048),(13,8192),(14,16384),(19,524288),(21,2097152),(25,33554432),(22,4194304),(30,0x40000000)], 0, s25_kwAt, 4, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 4 0 = true) i (Nat.zero_le i) hi⟩
def s25_st2 (_ : Nat) : List Nat := []
theorem s25_I2 : LevelNF true s25_T 2 0 s25_st2 := by intro j hj; omega
noncomputable def s25_stT3 : BTree (Nat × Nat) := 
  TL [(0xb005014001,0)]
noncomputable def s25_st3 (i : Nat) : List Nat := getW swAt (s25_stT3.get (0,0) i)
noncomputable def s25_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s25_h3 (i : Nat) : List Nat := s25_hT3.get [] i
noncomputable def s25_chk3 (j : Nat) : Bool := stOKF true s25_T s25_t 2 0 s25_st2 (s25_st3 j) (s25_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C3 : sp s25_chk3 1 0 := span_ok (by decide +kernel)
theorem s25_I3 : LevelNF true s25_T 3 1 s25_st3 := levelStepF s25_B s25_W s25_I2 s25_C3
noncomputable def s25_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0xb005002001015,0),(0xb005003017016,0),(0x1a019003002018,0),(0xb00500301b006,0),(0xb00300201d01c,0),(0xb00501e018006,0),(0xb00501f008001,0),(0x5021008001020,0)]) (
  TL [(0xb00500c01b001,0),(0xb00500800102a,0),(0x2c00502b002001,0),(0xb00500200102d,0),(0x2f00300200102e,0),(0x2f00300203001d,0),(0x2f003002001031,0),(0xb005033032001,0)])) (TN (
  TL [(0x22005021008001,0),(0xb00500c008023,0),(0xb005024008001,0),(0xb005008001025,0),(0xb005008001026,0),(0xb005008018027,0),(0xb005008001028,0),(0xb005029008001,0)]) (
  TL [(0xb005002001034,0),(0xb00501e001035,0)]))
noncomputable def s25_st4 (i : Nat) : List Nat := getW swAt (s25_stT4.get (0,0) i)
noncomputable def s25_hT4 : BTree (List Nat) := TN (TN (
  TL [[],[],[],[],[],[],[],[4]]) (
  TL [[0,10242308],[],[],[],[4],[73732],[],[0,10242308]])) (TN (
  TL [[4],[],[],[0,10242561],[],[],[],[]]) (
  TL [[],[0,10242561]]))
noncomputable def s25_h4 (i : Nat) : List Nat := s25_hT4.get [] i
noncomputable def s25_chk4 (j : Nat) : Bool := stOKF true s25_T s25_t 3 1 s25_st3 (s25_st4 j) (s25_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C4 : sp s25_chk4 26 0 := span_ok (by decide +kernel)
theorem s25_I4 : LevelNF true s25_T 4 26 s25_st4 := levelStepF s25_B s25_W s25_I3 s25_C4
noncomputable def s25_stT5 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x5003002001036,11),(0x5003002018009,11),(0x5002001009037,11),(0x1a005038002001,57),(0x503800203a006,11),(0x300200100703b,5),(0x3c005003001016,61),(0x500200103f03e,11)]) (
  TL [(0x500c008001060,11),(0x5003002008023,11),(0x61005008001027,11),(0x5008001027062,11),(0xb005008001027,47),(0x64005008001063,11),(0x5008001063065,11),(0xb005008001063,47)])) (TN (
  TL [(0xb00300203a006,47),(0x500300200101c,61),(0x500300200104c,11),(0x500300204d006,11),(0xb00500300104e,47),(0x500304f018006,11),(0x5002018007037,11),(0x5003050018006,11)]) (
  TL [(0x5003002074073,11),(0x5003002030075,11),(0x500300200101d,44),(0x500304a001076,11),(0x300200103a077,5),(0x5002001072078,11),(0x300200101d079,47),(0x500300200102e,11)]))) (TN (TN (
  TL [(0x1a019003002001,47),(0x1900300203a006,11),(0x5003002018006,26),(0x5002001006044,11),(0x500200800101c,11),(0x5003008018006,11),(0x5003001006045,11),(0x5008001006037,11)]) (
  TL [(0x5003002001069,11),(0x506a04f008001,11),(0x504f008001037,11),(0x5008001056037,11),(0x500300800106b,11),(0x506c002008001,11),(0x5003002001025,11),(0x5003002001026,11)])) (TN (
  TL [(0x59005003002058,11),(0x5900500c008001,11),(0x500300205a001,11),(0x500300205805b,11),(0x500c00800105b,11),(0x501f003002001,11),(0x500300200105c,11),(0x5003002058020,47)]) (
  TL [(0x500300201707f,11),(0x500300204d080,11),(0x5002001081037,11),(0x5003002018082,11),(0x500300201806b,11),(0x5083002001018,11),(0x500300101804e,11),(0x5003050001035,11)])))) (TN (TN (TN (
  TL [(0x500301d007016,11),(0x3d005003001016,47),(0xb005003001016,64),(0x5003001016041,11),(0x500200103f042,11),(0x5003002001043,11),(0x5003002018016,11),(0x5002001016037,11)]) (
  TL [(0x500c001063066,11),(0x500c001067063,11),(0x500c008001018,11),(0x500c008001045,11),(0xb005021008001,47),(0xb005021008001,0),(0x500301b002001,11),(0xb005003002068,47)])) (TN (
  TL [(0x5003018006051,11),(0x5003002001052,11),(0x5003002001053,11),(0x5054002001037,11),(0x5002001045055,11),(0x5008001056055,11),(0x5003002017055,11),(0x5003002001057,11)]) (
  TL [(0x500300200107a,11),(0x500300203001d,11),(0x3900300200101d,47),(0x500300207407b,11),(0x2f07c003002001,0),(0x5003002001031,11),(0x500300204d07d,11),(0x507e003002017,11)]))) (TN (TN (
  TL [(0x5003046001006,11),(0x500200101c047,11),(0x5002018007047,11),(0xb003002001048,47),(0x500304903a006,11),(0x500201d007042,11),(0x500304a03a006,11),(0x500303000604b,11)]) (
  TL [(0x5003002018027,11),(0x500300200106d,11),(0x500300200102a,11),(0x500300200106e,11),(0x500300201806f,11),(0x5003002001070,11),(0x5003002071001,11),(0x5002001072042,11)])) (TN (
  TL [(0x500c008001020,47),(0x21003002001020,5),(0x3046002001020,5),(0x500300200105d,11),(0x5002001058037,11),(0x2205e003002001,47),(0x2200500c008001,47),(0xb00500c008001,95)]) (
  TL [(0x5003084001018,11),(0x5002001018085,11),(0x5002001081086,11),(0x5003001056087,11),(0x5002088001037,11)]))))
noncomputable def s25_st5 (i : Nat) : List Nat := getW swAt (s25_stT5.get (0,0) i)
noncomputable def s25_hT5 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[53251],[36872],[36872,10242560],[6],[4],[],[3],[]]) (
  TL [[],[0,10316297],[8196],[5],[0x7005004,0x277301009da904,10348808],[4],[5],[4,0x278b01009e0904]])) (TN (
  TL [[61444,10279940],[6,10277128],[8193],[0x5009004008002,10255362],[39],[184328],[0x9008002],[0,10283273]]) (
  TL [[1],[8193],[3,10390018],[0,0x27a681009ec401],[],[0,10400256],[73733],[0x3006002004,10406414]]))) (TN (TN (
  TL [[49158,10258692],[],[28,10258947],[],[16],[0,10267141],[1],[2]]) (
  TL [[3],[0x3c008004],[0x9008002],[2],[2],[2],[0x4005002003,10332425],[0,10340617]])) (TN (
  TL [[],[],[],[3],[2,10292226],[0,10291461],[],[61447]]) (
  TL [[],[],[],[1],[0x9008001],[6,10435073],[],[0,0x27ce80809f5c01,10447113]])))) (TN (TN (TN (
  TL [[16],[6],[3,0x271a42009c5c04],[],[],[3],[],[]]) (
  TL [[7],[7],[8195,0x276a40809e4a01,10348806],[2,10356994],[83894276],[20484,0x279aa0409da881,0x274aa0c09d3282,0x2782e1009d8984,0x275261809d5185],[0x3002008001,0x272e40809ca900,10373638],[58]])) (TN (
  TL [[],[2],[],[],[],[2],[3],[]]) (
  TL [[],[65538,10414606],[4,0x27ba41c09ec903],[3],[83988484,0x27c4a0809ec882],[0,10422798],[0x5009004008002,10255362],[0x1012008014010040,9]]))) (TN (TN (
  TL [[],[],[],[5],[2],[65538],[15],[]]) (
  TL [[0x9008002,10348809],[],[0,10381577],[3],[3],[],[2],[]])) (TN (
  TL [[4,10299661],[20484,10299657],[],[],[],[67133443],[16387,10307851],[8199,0x276242c09d6904]]) (
  TL [[2,0x273e41809f7902],[],[0,10439168],[],[]]))))
noncomputable def s25_h5 (i : Nat) : List Nat := s25_hT5.get [] i
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 26 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5_0 : sp s25_chk5 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5_1 : sp s25_chk5 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5_2 : sp s25_chk5 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C5_3 : sp s25_chk5 29 96 := span_ok (by decide +kernel)
private theorem s25_C5 : sp s25_chk5 125 0 := (range_split s25_C5_0 (range_split s25_C5_1 (range_split s25_C5_2 s25_C5_3)))
theorem s25_I5 : LevelNF true s25_T 5 125 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
noncomputable def s25_stT6 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x89005003002001,0),(0x5003002001009,192523),(0x500308a002001,45195),(0x5038002001006,45070),(0x308a00100708c,45061),(0x5003002001006,45197),(0x300200100708e,45061),(0xb00508a008001,0)]) (
  TL [(0x3900d003002001,47),(0x7c005003002001,11),(0x500300200107b,249867),(0x3d00500304f001,0),(0x5003002001017,11),(0xb005003002017,0),(0xb0050030a2001,0),(0xb0050020010a3,0)])) (
  TL [(0x5003002001047,45145),(0x300200800105b,45061),(0xc00300200105b,45061),(0x300200104705b,45061),(0x5003002058020,11),(0x500c008001020,11),(0x3002008001020,192517),(0xc003002001020,192517)])) (TN (
  TL [(0x5002001007042,11),(0x5003002001006,192569),(0x5003002001006,598027),(0x3002001007041,45061),(0x3002001093006,45061),(0x5003002001006,45204),(0x5003002001035,192523),(0x300200100701c,45061)]) (
  TL [(0x5002008001037,192523),(0x5002008001037,11),(0x5003002001027,45153),(0x3002001027062,45061),(0x5003002001027,192523),(0x500300200109f,11),(0xb00500300209f,0),(0x50030020010a0,0)]))) (TN (TN (TN (
  TL [(0x5003002001006,233498),(0x300200100603e,45061),(0x5003002001006,192538),(0x5003002001006,589835),(0x3002001006091,45061),(0x5003008001006,192523),(0x5002001007047,192523),(0x3002001006042,45061)]) (
  TL [(0x3002001018051,45061),(0x5003002001082,192523),(0x5003002001087,192523),(0x306a00204f001,45061),(0x300204f001037,45061),(0x500300200106b,192523),(0x50030020a5001,192523),(0x3002001056037,45061)])) (
  TL [(0x3002008001060,45061),(0x500300200109d,11),(0x5003002001063,11),(0xb005002001063,0),(0x500c008001027,11),(0xb005008001027,0),(0x500c008001063,11),(0xb005008001063,0)])) (TN (
  TL [(0xb005008001095,0),(0x5003002096001,192523),(0x5002008001055,192523),(0x5003097002001,45070),(0x5098002001055,45069),(0x5003002001055,192573),(0x5003002001055,262155),(0x3002001055041,45061)]) (
  TL [(0x506a002001047,11),(0x500300200104b,233483),(0x309800200101d,45061),(0x300200101d042,45061),(0x300200103a076,45061),(0x2b00300200101d,45061),(0x300200101d078,45061),(0x300200103004b,45061)])))) (TN (TN (TN (TN (
  TL [(0x5003002001006,45199),(0x5003002001016,45195),(0x5003001007016,45069),(0xd005003001016,11),(0x5003002001016,45070),(0x5003002001016,192523),(0x19005003002001,106507),(0x5002001007047,45195)]) (
  TL [(0x300200107b08c,45061),(0x50030020010a4,11),(0x5003002001051,192523),(0x300204f001018,45061),(0x3002001018037,45061),(0x3002001018035,45061),(0x3050002001018,45061),(0x3002001018086,45061)])) (
  TL [(0x3002001047020,192517),(0xd003002001020,47),(0x5003002001058,192523),(0xb00500c008001,0),(0x5e005003002001,139275),(0x5e00500c008001,11),(0x5003002008001,192546),(0x5003002008001,389131)])) (TN (
  TL [(0x500300200101c,192523),(0x500300200101c,11),(0x5003002018006,192523),(0x5003002018006,11),(0x500304f001006,192523),(0x5002001007037,192523),(0x5002001007037,11),(0x3002001006037,45061)]) (
  TL [(0xc003002001018,45061),(0x5021003002001,192523),(0x5021003002001,11),(0x500300200106f,192523),(0x5003046002001,192523),(0x5003046002001,11),(0x3002001018047,45061),(0x506a002001047,192523)]))) (TN (TN (TN (
  TL [(0x5003002001076,45070),(0x3002001007048,45061),(0x5003002001048,45069),(0x5003002001048,11),(0x500300203a006,45070),(0x500300203a006,11),(0x5003049001006,45070),(0x5002001007042,45069)]) (
  TL [(0x500300200106b,11)])) (
  TL [(0xb00500c001063,0),(0xb00500c008001,47),(0x3002008001018,45061),(0x500300209e001,192523),(0x3002008001045,45061),(0x5003002001045,192523),(0x5003002001045,11),(0x500304f008001,192523)])) (TN (
  TL [(0x5003002001055,45209),(0x500309a002001,192523),(0x3002001056055,45061),(0x506a002001055,192523),(0x500300209b001,233483),(0x309c00200108c,45061),(0x5003002008001,45145),(0x500c003002001,45145)]) (
  TL [(0x500300200101d,659467),(0x300200101d079,45061),(0x500300200101d,233483),(0x300200103a08c,45061),(0xb00300200101d,47),(0x5003002001073,249867),(0x5003002001075,233483),(0x5003002001075,11)]))))
noncomputable def s25_st6 (i : Nat) : List Nat := getW swAt (s25_stT6.get (0,0) i)
noncomputable def s25_hT6 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x9007006003],[0x1005009004003008,0xc006007,0x271a42809c4c05,0x272304409c9c0e],[0x10007008004003,10273288],[67121158,0x273242409cb203],[24579],[0xe011001010,10287892],[0x12009007003],[0x12010007003]]) (
  TL [[0xa005019012004,0x2a6820c0a98882,11127052],[0x1001003002012004,5,0x2a7ca0c0a92883,11127309],[0x800900f004,11118858],[0x14009007006],[0x1003009010001008,262146,0x2882b180a0b8c6],[0x10009008,0x2a8a5040aa1841,0x2a9ed040aa4a41],[0x6005004002],[0x10005004002]])) (
  TL [[0x1900901c008002],[0x1002006010008003,24,0x28aac180a28a01,10668559],[8200,0x28b242c0a2ec03],[0x1009018003008002,25,10684928],[0x100f006003005007,52,0x28aab0c0a249c3,10693006],[0x4003007005,0x28b2b0c0a269c3,10701198],[0x1009033007018004,61465,0x28d283c0a32b06],[0x9005004,0x28da44c0a3490b]])) (TN (
  TL [[0x1003001025005002,16400],[0x101400901900c004,15,0x27f101009d7c02,0x28144240a07c05],[0x1009004008006002,0x10001005,0x282701409d9c02,10529034],[0x1008010003009012,20,10333191],[3],[0x1005006008003004,28],[0x2801d005004,10542082],[0x8001002]]) (
  TL [[0x9003008004,0x29ab0440a68911],[0x5004010002,0x29ba7040a6dbc0,0x28f2a1409c8885,0x287ea1809f2886],[33587204,10782987],[36869,10791183],[0x7009005008004,0x29cb0140a70905,0x293242c0a7490a],[0x4010005001002],[0x10005004002],[0x10005004002]]))) (TN (TN (TN (
  TL [[20486,0x274700809caa02,10383626],[0x600c002,10300424],[0xc00501c006,0x27a242809e4a03],[0xf01d001010,10398737],[0x1900900c006],[0x100f007018006004,32,0x27ba42809edc05,0x27cb04409f0c0e],[0x4007003002,0x27db02809f5c05,10455310],[0x600c003018002,10341384]]) (
  TL [[0x6018008010,0x285242c0ab9b07],[0x1001002009008004,282639,11184394],[0x1006002009008004,70,11250702],[0x1005003009008004,0x47006012,10905868],[0x1005006003012002,0x9008004,0x29a243c0abbc0c],[0x100500900401d008,0x12001006,11192586],[0x1003005009004008,24633,11262990],[0x10003039002,0x2af30200abdc02,10922255]])) (
  TL [[0x19009004003,10766863],[0x100400600c007008,0x1009005001002003,25],[0x1005004007003002,6],[0x1012006005007004,0x14003002],[0x3005004002007],[0x2005004007,0x292c9080a48942,0x292a90c0a49143,10799433],[0x3005004007],[0x2003005004007,0x29449080a4e942,0x294290c0a4f143,10824009]])) (TN (
  TL [[0x5004007002],[0x1005009006004008,8207,0x286f0380a19c0a],[0x700300f002004,0x287b0440a1cc0e],[16],[8200],[0x7005004],[0x300100f008002,10619146],[0x1200900f002]]) (
  TL [[0x1000500f004003],[0x600f002001,11027470],[0x7004003,0x27f64200a85307],[50360322,0x2a0b0200a88401,10479884],[0x100400800f002010,24581,0x2a268140a86401,11053575],[0x1010003002008007,18,0x280641c0a8b902,11066131],[8195,0x2a3b0200a88401],[0x600f002010,0x280a42c0a90307]])))) (TN (TN (TN (TN (
  TL [[0x1011004015008006,0x10001014],[0x6004008,0x274f03409d120c],[0x16010003,0x275243409d1208],[0x100300700c004006,22,0x276273809d71cd,10332878],[0x18002006,10345485],[0x1005009004006008,0x16003007,0x278242809dfc05,0x275a83409d720c,0x278b04409d8a0e],[0x900e00800c,10373648],[12314]]) (
  TL [[61444],[0x1004002001003005,0x1000f008],[0x1001005009004008,0x42006018,11181070],[0x1007012006009008,274456,0x283a41c0aabb06],[50429954,0x2aa30200aadc01,10553612],[0x1019009018008010,6,0x2aba80c0aabc01,0x2aca81c0ab1c03],[0x9006010008018,0x284a4180ab2901,0x2adac3c0ab590f],[8195,0x2ae30200aadc01]])) (
  TL [[0x1018019033004009,15,10722314],[0x101c007019004012,0xb00503600a033],[0x1009005004007008,0x34003006,0x28ccc200a3a905,0x28aac280a32b09,0x28f30440a3dc0e],[0x5007004002003],[0x9005008004,10742288],[0x5003007004,0x290a7380a411cd,10767054],[0x400600501c003,0x290282c0a3ea08],[0x3010039007002,0x290a82c0a46905]])) (TN (
  TL [[0x29003005004],[0x102a029003001002,0x2b004005010006,0x27daa2409ec889,0x281a62c0a0718a],[0x2e001009008,0x28470380a0e90e],[0x100902e018008010,47,0x2786f0809c68c2,0x27a261009e9183,0x2852e140a12985,0x27e6f2409ee8c9],[0x30010007009008,10545418],[0x402a009003008,10553614],[0x1004007001031002,5,0x278af1809c88c6],[0x1004008010006002,20489,0x27224200a16a00,10430735]]) (
  TL [[0x18003006010002,0x29db00c0a70903,0x296242c0a74908],[33574916,10864902],[0x1003002012005004,24577,0x29e2a080a70882,0x28daa100a37283,10873093],[0x1009005004007008,0x1201000f,0x29f24280a7a905],[0x12003005004],[0x1014001002003012,67129350,0x29ea20409f4880,0x28e4a0c0a7fa81,10717828],[0x1019009008018002,50356240,0x29ef0000a80a00,0x27e24300a7dc01],[0x4002009008]]))) (TN (TN (TN (
  TL [[0x101c011004002003,5],[0x8001002],[50348038],[0x1006004003001002,0x16009005,10463694],[0xf001008002,0x27ff03409fc90d],[0x100802300201000f,5,0x2756e0809cc982,0x280261409e6983,0x28127380a03385],[0x10007008002,10471689],[0x24010003008,10479885]]) (
  TL [[0x1002003001008010,0x9005004,10930377]])) (
  TL [[0x3007005004002,0x295ad000a54840],[0x3007005004,0x28d4a080a4c881,0x29622100a34a83,0x294ae140a2ca84,0x290261c0a41186,0x296ae200a42988,0x297a42c0a5c8cb],[0x18002010006003,0x28eac040a60a01,0x27ba41c09c6906,0x296283c09ef908],[0x3b039018004005,10889984],[0x3010008002,10856975],[0x39003005004],[0x1005008001002003,4,0x2992f000a3a8c0,0x2876a1409f0885,0x2872a1809f1886],[0x3d010009008004,0x29a30440a66911]])) (TN (
  TL [[0xf008002],[0x12010004005],[0x301000f002,0x287a43c0a1bc02],[0x2008005004],[0x8002014006,10634250],[0x5009006012003],[0x1c003008018,0x289a82c0a24b00],[0x201c018008,10643718]]) (
  TL [[0x7008005009012],[0x9005012,11078164],[0x7005009003002,0x2a590140a92905,0x2a628480a9690a],[0x101000f012005006,9,11125761],[0x100400a036008012,49159,0x28163180a90a83,11110796],[0xf005007001002,11028746],[0x100500900303e002,4102,11036938],[0x1004003001002010,0x14009005008]]))))
noncomputable def s25_h6 (i : Nat) : List Nat := s25_hT6.get [] i
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF true s25_T s25_t 5 125 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_0 : sp s25_chk6 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_1 : sp s25_chk6 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_2 : sp s25_chk6 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_3 : sp s25_chk6 32 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C6_4 : sp s25_chk6 25 128 := span_ok (by decide +kernel)
private theorem s25_C6 : sp s25_chk6 153 0 := (range_split s25_C6_0 (range_split s25_C6_1 (range_split s25_C6_2 (range_split s25_C6_3 s25_C6_4))))
theorem s25_I6 : LevelNF true s25_T 6 153 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
noncomputable def s25_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x5003002007055,11),(0x5003002001009,11),(0x38003002001006,45061),(0x500308a002001,11),(0x50030020010a6,11),(0x3002001007016,45061),(0x5003002001016,11),(0x5003002001006,45081)]) (
  TL [(0x5003002001047,192523),(0x500300200101d,45069),(0x500300200101d,11),(0x500300200108c,61),(0x5003002049001,45070),(0x5003002049001,11),(0x5003002001042,45069),(0x5003002001042,11)])) (
  TL [(0x3002008001020,45061),(0xc003002001020,45061),(0x3002001047020,45061),(0x5003002001020,45069),(0x30020010ac020,45061),(0x300200108c020,5),(0x5003002001020,47),(0x5003002001058,11)])) (TN (TN (
  TL [(0x300200100708c,45061),(0x5003002001006,192523),(0x50030a8002001,11),(0x5003002001095,11),(0x5003002096001,11),(0xa9005003002001,11),(0x50030020010aa,11),(0x5002008001055,11)]) (
  TL [(0x99005003002001,11),(0x50030020010b5,11),(0x30020010b608c,45061),(0x5003002001018,192523),(0x5003002001018,11),(0x500300204f001,192523),(0x500300204f001,11),(0x5003002001037,192523)])) (
  TL [(0x5003002008001,45069),(0x5003002008001,192523),(0xc003002001027,45061),(0x5003002001027,11),(0x500c002001047,11),(0xae005003002001,11),(0x50030020010af,11),(0x500c003002001,192523)]))) (TN (TN (TN (
  TL [(0x19005003002001,11),(0x50030020010a7,11),(0x5003008001006,11),(0xc003002001006,45061),(0x3002001007047,45061),(0x5002001007047,11),(0x5003002001006,45069),(0x5003002001006,45070)]) (
  TL [(0xd005003002001,233483),(0x500300200108c,45070),(0x3d005003002001,47),(0xb005003002001,64),(0x5003002001041,11),(0x500300200107b,11),(0x50030b3002001,11),(0x50030020b4001,11)])) (
  TL [(0x5003008001047,11),(0x5003002001047,11),(0x5003002008001,45150),(0x5e005003002001,11),(0x50030020010ad,11),(0xc003002008001,45061),(0x500c002008001,11),(0xb00500c008001,0)])) (TN (TN (
  TL [(0x5002001047055,11),(0x5003002001055,45069),(0x300200105508c,45061),(0x5003002001055,192523),(0x50030ab002001,11),(0x500300209b001,11),(0x59005003002001,11),(0x500300200105b,11)]) (
  TL [(0x5003002001037,11)])) (
  TL [(0x500300200106f,11),(0x5003002008001,11),(0x500c003002001,11),(0xb0005003002001,11),(0x50030020010b1,11),(0x30020010b2047,45061),(0x50020010b2047,11),(0x5003002001047,45069)])))
noncomputable def s25_st7 (i : Nat) : List Nat := getW swAt (s25_stT7.get (0,0) i)
noncomputable def s25_hT7 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x5004001003002],[0x1004008007006003,0x100c00b00500900a,14,0x271281009c5203,10250574],[0x100500400f007006,0xe00c001,0x272871409c99c4,0x2738b4009ca9d0,0x2736b4409cb1d1,0x2748b4809ce9d2,0x2746b4c09cf1d3],[0x1013012007003010,0x100400200100f014,0x9005008,10299654],[0x7006005004002],[0x1001002010003007,0x17016005004,0x275871409d59c4,0x275c72809d69c9,0x276474409d89d0],[0x1017016007003006,0x1009004008002001,5,0x276c72c09da9ca,0x277453409dc94c,10348878],[0x101901b00c007006,0xe00f001,0x275ef0809c99c2,0x278ef2c09e09c5,0x273a64009e518f,0x27a474c09e6b90,0x27b2b5009ea9d4]]) (
  TL [[0x1012002008005004,0x100b00900a035018,0x3010006014007,0x2a76f140a9bbc0,0x27c221c0a9fc05,0x2952a240a55288,0x292aa280aa088a,0x2a924440aa28d1],[0x1006004012007008,0xc01e01000a,0x2aa0f0809f58c2,0x2aa224009fd8c7,11185040],[0x101201000c008007,0x1b00900200301e,0x2aba5080aad842,0x2ad0d080ab0a42,0x2ada9100ab4944,0x2ae253409ff8c6,0x2af27380abba4d],[0x1001012007009006,20],[0x100f014005004002,7,0x2b00a0009f4880,0x28b6a040a00881,11180164],[0x1002005004007006,0x9003001008],[0x100a007012008004,0x5010024003006,0x280a21c0ac23c0,11184265],[0x1001010005004002,0x2400300a,0x27ca1140ac43c0,10504326]])) (
  TL [[0x103300f009005007,0x1001004002003006,0x35018019,0x291ab100a409c4,0x293a83c0a4cb06,10815892],[0x1010006009007005,0x1013004033002003,0xb01901800f,0x2922b100a429c4,0x294a6500a4e90b],[0x1006033009007005,0x1019001004002003,45080,0x292ab100a449c4,10832276],[0x100900401c007012,0x101e033008010006,0xb01900500f018,0x295a84c0a3e3c2],[0x100500401201c007,0x100f008006014019,98313,10744771],[0xf00101c009007],[0x100b01c01802c009,0x100a014019001004,61447,0x294a5240a50849,0x2956d240a54a49,0x295e6300a5698a],[0x100100f006003007,0x1034009005008004,55,0x2932b200a4d2c7,10848590]])) (TN (TN (
  TL [[0x1012003006005007,0x1019014026004002,9,0x283e7100a0d9c0,10275207],[0x101802c01f01201b,0x100e00c006008004,0xf010014009005,0x277ef0809c68c2,0x27a261009e9183,0x27aa6140a108c5,0x2856f140a13b85,0x28623280a17c05,0x27ba32c0a1a90a,0x287233809f1bcb,0x28870380a1fbce,0x281a6400a0718f,0x288ae440a08991],[0x100200500400700f,0x12009008001010],[0x1013007005004002,15,10635529],[0x1001005004007006,0x9008003002,10643790],[0x100100500f008004,33656835],[0x1010032005004002,6],[0x1005004002003007,15,0x28a25380a24b02]]) (
  TL [[0x1007009012006008,0x200300401c,0x28d29040a0f841],[0x1001009008007006,12290],[0x100601901c014005,0x100200f012004003,0x9010007008,0x2b52f180ad63c1],[0x101801901c009008,0x4400401202c,0x2b62f040a108c1,0x2b66f080a118c2,0x286631c0a188c6,0x2b76e380ada88e,0x2b72e440adb891],[0x102c009019018008,0x2003010006,0x2b825040ade841,0x2b92d040ae3a41,0x2b865080adf842,0x2b96d080ae2a42,0x286e3180a1a8c5,0x2a525240a78849,0x2a86d240aa0a49],[0x101901c012009008,0x1005007018014004,72,0x2b9ea000a10880,0x28eea040a1c881,0x29ea31c0ada885,0x2a0a32c0ae9bc7,0x2baa2440aa3bcb,11455377],[0x1012009008007006,0x100400b003002001,0x1400500a,0x2b2c8280aa5bc9,11315723],[0x1018009008005004,0x2a003012,0x2bc2f040aefbc0,0x2b722280a1e887,0x2bb22380a8488b,11479950]])) (
  TL [[0x1012010007004006,0x5002003008],[0x1038012035005004,0x1009007018003008,0x2010006014,0x2962a0009c6880,0x28a6a0409ee881,0x28a2a0809ef882,0x2942a100a51283,0x291aa140a78885,0x29826240a61188,0x298a6280a7a8ca,0x29faf280a7cb8a,0x29da82c0a80c0a,0x2a16f380a828ce,0x2a0e3440a87c0e,0x2a1b0440a84bd1],[0x1010005004007002,61446,10930443],[0x1010002005004007,0x900801300f,0x2a2c90c0a88943,0x2a2a9100a89144,0x2a325380a6e909],[0x1001005004006002,7,10857473],[0x1001010005004002,11,0x2a4240c0a8e883,11086606],[0x1006012009004005,0x1001c002008003],[0x1007018012005004,0x8002003010006,0x294ca0c0a8c882,0x2a522140a52a84,0x29da4180a48a85,0x2a624440a968d1]]))) (TN (TN (TN (
  TL [[0x101401901b006008,0x100200300401e007,36869],[0x1003002009007006,0x1c004008],[0x100200100f007006,135200,0x27ba53809d3a02],[0x101401000f007006,0x1005004002003012,57356],[0x1005004007003002,4115],[0x1003002005004007,19,0x278c52009e2947,10422606],[0x1004012007010006,0xe00f01800800c,0x27cae4009ddbc2],[0x100601b00201400f,0x100500800400300c,0xe01002201c,0x2766e0809ca982,0x279460c09dbc02,0x273a61009f48c4,0x27e6f1009f7b84,0x27f232409fbc04,0x280233409fe909,0x28170340a03bcd,0x28227500a071d3,10533588]]) (
  TL [[0x100600700f012004,0x9005002003010,0x2ae82140ab8883,0x2b1a44c0ac4a10],[0x100f00601c014005,0x1012008004002003,0x900b019010007,0x2aea2240aca3c0],[0x100a00400b014009,24639,0x28ba9040a07841,0x2af420c0a57282,0x2b146240aca908],[0x1001040010009008,8195,0x28c29040a09841,0x2b3a4100acc884,0x2b4b02c0ad190b],[0x1001014008012009,0x100400300200500a,65601,0x28ca9180a0a846],[0x100500900f003004,25,0x2b5292c0ac894b],[0x1014001010003005,32772,11364481],[0x1001006007003004,20489]])) (
  TL [[0x1001007004003002,5,10856962],[0x1006007005004002,12289],[0x1019004006007003,20536,0x297a82c0a5c9ca,0x298a7500a611d3,10898132],[0x1007006008003004,0x9005014001019,10905731],[0x1009006007005003,67141633],[0x1005004007002003,6,10914824],[0x1005004007003006,0x12002010,10923014],[0x2003005004007,0x29ba2040a6c841,0x293c9080a24a81,0x29c2d100a4ea43,0x29d2f100a72b84,0x297c5180a5e945,10971465]])) (TN (TN (
  TL [[0x5001004007002],[0x100f00201e007004,0x101201c008006010,20483,0x28b23400a2bbc4,0x28c27500a2f1d3,10693332],[0x100200300f007005,0x14019004,10701252],[0x100f00202c005004,0x3007018008012,0x28def140a26bc1,0x28bc6300a2888b,0x28c26380a2e98d,0x28ea3440a38b8e],[0x1009012014007010,0x100200300b001033,32772],[0x1014001008007006,0x1005009004003002,25,0x28fe9340a3c94d],[0x101c001033019008,0x100200301000600b,16393,0x290a5140a40845,0x2916d140a44a45],[0x100601002c009008,12290,0x29225240a46849,0x292ed240a4aa49]]) (
  TL [[0x1010001005004002,172038,0x288a1140af5bc0,0x28822180a39a45,11036809]])) (
  TL [[0x100201000300700f,0x1012009005008004,20,11118926],[0x1005004006007003,0x35009008001002,10856969],[0x1007006005004002,12307,10856709],[0x1005007006008004,0x2014019001],[0x1001006005004002,7],[0x1005004007003002,6,10914304],[0x1010004003002006,0x12007005,10922496],[0x1010012006007004,0x5002003038]])))
noncomputable def s25_h7 (i : Nat) : List Nat := s25_hT7.get [] i
noncomputable def s25_chk7 (j : Nat) : Bool := stOKF true s25_T s25_t 6 153 s25_st6 (s25_st7 j) (s25_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_0 : sp s25_chk7 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_1 : sp s25_chk7 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C7_2 : sp s25_chk7 25 64 := span_ok (by decide +kernel)
private theorem s25_C7 : sp s25_chk7 89 0 := (range_split s25_C7_0 (range_split s25_C7_1 s25_C7_2))
theorem s25_I7 : LevelNF true s25_T 7 89 s25_st7 := levelStepF s25_B s25_W s25_I6 s25_C7
noncomputable def s25_stT8 : BTree (Nat × Nat) := TN (
  TL [(0x5003002001006,11),(0x5003002001055,11),(0x5003002001020,11),(0x5003002008001,11),(0x500c003002001,11),(0x5003002001047,11),(0xd005003002001,11),(0x500300200108c,11)]) (
  TL [(0xb005003002001,47)])
noncomputable def s25_st8 (i : Nat) : List Nat := getW swAt (s25_stT8.get (0,0) i)
noncomputable def s25_hT8 : BTree (List Nat) := TN (
  TL [[0x100a01f01b006001,11,0x271a30809c5b80,0x272e70809c8942,0x273ed0809ccac2,0x274a50c09d1bc2,0x275cb0c09d49c3,0x275471009d3144,0x2716b1409d6ac4,0x276a52409d88c9,0x277ef2409ddb49,0x278452c09e094a,0x279893009e294c,0x279693409e314d,10381646],[0x100f005004002001,45066,0x273230409c4b80,0x27aab0409e89c1,0x27ba70c09ecbc1,0x27bc71009f12c3,0x271231809f0ac4,0x27d2a2409f2889,0x27e492809f694a,0x27e292c09f714b,10463566],[0x103301c00900b001,10,0x27f270409d68c1,0x27fcf0409f1ac1,0x27f670809d78c2,0x2800f0809f0ac2,0x280ab0c0a009c3,0x281a5240a04849,0x2826d240a08a49,0x28329280a0a94a,0x282e5300a0ea8b,0x283ea340a0da4c,10553742],[0x1035038006007003,0xb00a00f001,0x284aa0009c6880,0x27cea0409d8881,0x27caa0809d9882,0x28129100a05243,0x285af140a14b85,0x285ef180a15b86,0x286a71c0a18947,0x28645200a1d2c7,0x2872b200a1b1c8,0x28826240a1e949,0x288a8240a219c9,0x2856e240a14ac9,0x289452c0a2494a,0x28985340a2594c,10643790],[0x1002005004013010,0xb00a012014001,0x276e10409da840,0x28aa2080a28842,0x281c90c09eaa82,0x287a1140a06a44,0x28863140a20885,0x28b2a140a22905,0x285ee180a2dbc5,0x285ae240a2dbc6,0x28ba7300a2cbc9,0x28bc7340a312cc,0x28ca5380a30acd],[0x1005004006007002,0xb00a001,0x28d6f0009cc8c0,0x28daf040a14b81,0x28e27080a2c982,0x28f4b0c0a3a9c3,0x28f2b100a3b1c4,0x277a21809dc846,0x282491c09f4a86,0x28523240a08a48,0x28fad240a2c989,0x2906f240a40b89,0x290c52c0a4294a,10766670],[0x101000801201e00a,45057,0x278e10409e0840,0x291a10c09f6a41,0x27c8a0c0a48883,0x28921140a0aa44,0x292ca180a42a45,0x293e2280a4d84a,0x28f8a280a2e98a,0x294ae280a50b4a,0x295e92c0a5494b,0x29647340a4b3cc,0x2972b380a5a9ce],[0x101c01200700b006,0x900a001,0x2980f0009d68c0,0x29867080a1c8c2,0x2990f080a3cac2,0x299ab0c0a649c3,0x27921180a4a984,0x283491c09f8a46,0x292a62c0a0ea88,0x29a29300a5694c]]) (
  TL [[0x100102c00800b00a,9,0x27ee90009e6840,0x27ea90409e7841,0x2842a0c0a11282,0x29b22100a6a844,0x289a1140a02a84,0x29129140a32945,0x29646180a45b45,0x29ba1200a58987,0x296a6200a70888,0x29ced200a66a88,0x29686240a75b88,0x29be12c0a5998a,0x296e62c0a7188b,0x29cad2c0a67a8b,10963851]])
noncomputable def s25_h8 (i : Nat) : List Nat := s25_hT8.get [] i
noncomputable def s25_chk8 (j : Nat) : Bool := stOKF true s25_T s25_t 7 89 s25_st7 (s25_st8 j) (s25_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C8 : sp s25_chk8 9 0 := span_ok (by decide +kernel)
theorem s25_I8 : LevelNF true s25_T 8 9 s25_st8 := levelStepF s25_B s25_W s25_I7 s25_C8
noncomputable def s25_stT9 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s25_st9 (i : Nat) : List Nat := getW swAt (s25_stT9.get (0,0) i)
noncomputable def s25_hT9 : BTree (List Nat) := 
  TL [[0xb00a001,0x271e90009c4840,0x271a90409c5841,0x272290c09c9242,0x273251009ca844,0x273ed1009cea44,0x274c91409d0945,0x274a91809d1146,0x275091c09d1947,0x274e92009d2148,10307913]]
noncomputable def s25_h9 (i : Nat) : List Nat := s25_hT9.get [] i
noncomputable def s25_chk9 (j : Nat) : Bool := stOKF true s25_T s25_t 8 9 s25_st8 (s25_st9 j) (s25_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s25_C9 : sp s25_chk9 1 0 := span_ok (by decide +kernel)
theorem s25_I9 : LevelNF true s25_T 9 1 s25_st9 := levelStepF s25_B s25_W s25_I8 s25_C9
theorem s25_L : LowN true s25_R s25_T 10 := lowSearchF s25_B s25_I9 (by omega) (by decide +kernel)

def s21_T : Nat := 0xfeeefae8feeefae8
def s21_R : List Nat := [0, 1, 2, 3, 4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_S0 : SliceN true s21_R s21_T (0x3333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s21_B s18_B s18_L (by decide +kernel)
theorem s21_S1 : SliceN true s21_R s21_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 4, 3]) := mkSlice (w:=0) s21_B s18_B s18_L (by decide +kernel)
theorem s21_S2 : SliceN true s21_R s21_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s21_B s13_B s13_L (by decide +kernel)
theorem s21_S3 : SliceN true s21_R s21_T (0xffff0000ffff,5,[0, 2, 1, 3]) := mkSlice (w:=0) s21_B s13_B s13_L (by decide +kernel)
def s21_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,5,[0,2,3,4])
  | 1 => (0xf0f0f0f0f0f0f0f,5,[0,1,4,3])
  | 2 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 3 => (0xffff0000ffff,5,[0,2,1,3])
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 4, SliceN true s21_R s21_T (s21_zAt i) := by
  intro i hi; interval_cases i
  · exact s21_S0
  · exact s21_S1
  · exact s21_S2
  · exact s21_S3
noncomputable def s21_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s21_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s21_cT.get (0,[]) i
noncomputable def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
noncomputable def s21_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s21_permAt (_ : Nat) : List Nat := []
noncomputable def s21_t : FTabs := ⟨4, s21_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(12,4096),(18,262144),(26,67108864),(28,0x10000000)], 0, s21_kwAt, 0, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s21_st5 (_ : Nat) : List Nat := []
theorem s21_I5 : LevelNF true s21_T 5 0 s21_st5 := by intro j hj; omega
noncomputable def s21_stT6 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s21_st6 (i : Nat) : List Nat := getW swAt (s21_stT6.get (0,0) i)
noncomputable def s21_hT6 : BTree (List Nat) := 
  TL [[0x4003002001]]
noncomputable def s21_h6 (i : Nat) : List Nat := s21_hT6.get [] i
noncomputable def s21_chk6 (j : Nat) : Bool := stOKF true s21_T s21_t 5 0 s21_st5 (s21_st6 j) (s21_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s21_C6 : sp s21_chk6 1 0 := span_ok (by decide +kernel)
theorem s21_I6 : LevelNF true s21_T 6 1 s21_st6 := levelStepF s21_B s21_W s21_I5 s21_C6
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchF s21_B s21_I6 (by omega) (by decide +kernel)

def s2_T : Nat := 0xeac8eac8eac8eac8
def s2_R : List Nat := [0, 1, 2, 3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s2_Y : ∀ i < 0, SliceN true s2_R s2_T (s2_zAt i) := by omega
noncomputable def s2_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s2_cutAt (i : Nat) : CutV := mkCutF true s2_zAt (s2_cAt i)
noncomputable def s2_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s2_permAt (_ : Nat) : List Nat := []
noncomputable def s2_t : FTabs := ⟨0, s2_cutAt, [(3,8),(6,64),(9,512)], 0, s2_kwAt, 0, s2_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s2_W : FTabsP true s2_R s2_T s2_t :=
  ⟨cutsGoodF s2_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s2_T (s2_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s2_T (s2_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s2_st2 (_ : Nat) : List Nat := []
theorem s2_I2 : LevelNF true s2_T 2 0 s2_st2 := by intro j hj; omega
noncomputable def s2_stT3 : BTree (Nat × Nat) := 
  TL [(0x5003002001,0)]
noncomputable def s2_st3 (i : Nat) : List Nat := getW swAt (s2_stT3.get (0,0) i)
noncomputable def s2_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s2_h3 (i : Nat) : List Nat := s2_hT3.get [] i
noncomputable def s2_chk3 (j : Nat) : Bool := stOKF true s2_T s2_t 2 0 s2_st2 (s2_st3 j) (s2_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s2_C3 : sp s2_chk3 1 0 := span_ok (by decide +kernel)
theorem s2_I3 : LevelNF true s2_T 3 1 s2_st3 := levelStepF s2_B s2_W s2_I2 s2_C3
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchF s2_B s2_I3 (by omega) (by decide +kernel)

def s24_T : Nat := 0xeaa8eaa8eaa8eaa8
def s24_R : List Nat := [0, 1, 2, 3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 0, SliceN true s24_R s24_T (s24_zAt i) := by omega
noncomputable def s24_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
noncomputable def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s24_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [1]
  | 3 => [2,1]
  | 4 => [1,2]
  | 5 => [1,2,1]
  | _ => []
noncomputable def s24_t : FTabs := ⟨0, s24_cutAt, [(3,8),(5,32),(14,16384),(9,512),(7,128),(11,2048),(13,8192)], 0, s24_kwAt, 6, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 6 0 = true) i (Nat.zero_le i) hi⟩
def s24_st2 (_ : Nat) : List Nat := []
theorem s24_I2 : LevelNF true s24_T 2 0 s24_st2 := by intro j hj; omega
noncomputable def s24_stT3 : BTree (Nat × Nat) := 
  TL [(0x19003002001,0),(0x50030010b7,0),(0x50030b8001,0),(0x3002001012,0),(0x500c008001,0),(0xb0003002001,0),(0x50030b9001,0)]
noncomputable def s24_st3 (i : Nat) : List Nat := getW swAt (s24_stT3.get (0,0) i)
noncomputable def s24_hT3 : BTree (List Nat) := 
  TL [[],[],[],[],[],[],[]]
noncomputable def s24_h3 (i : Nat) : List Nat := s24_hT3.get [] i
noncomputable def s24_chk3 (j : Nat) : Bool := stOKF true s24_T s24_t 2 0 s24_st2 (s24_st3 j) (s24_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C3 : sp s24_chk3 7 0 := span_ok (by decide +kernel)
theorem s24_I3 : LevelNF true s24_T 3 7 s24_st3 := levelStepF s24_B s24_W s24_I2 s24_C3
noncomputable def s24_stT4 : BTree (Nat × Nat) := 
  TL [(0x5003002001006,0),(0x5003013002001,0),(0x50030020010ba,0),(0x50030020010bb,0),(0x5003002008001,0),(0x500c003002001,0),(0x50030020010ac,0)]
noncomputable def s24_st4 (i : Nat) : List Nat := getW swAt (s24_stT4.get (0,0) i)
noncomputable def s24_hT4 : BTree (List Nat) := 
  TL [[0,0x272700809c5202,0x272900c09c4a03],[0,0x2738c1c09cb907,0x2736c2009cc108],[],[],[0,10291719],[0,10291460],[0,0x276300809d4202]]
noncomputable def s24_h4 (i : Nat) : List Nat := s24_hT4.get [] i
noncomputable def s24_chk4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 7 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C4 : sp s24_chk4 7 0 := span_ok (by decide +kernel)
theorem s24_I4 : LevelNF true s24_T 4 7 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
noncomputable def s24_stT5 : BTree (Nat × Nat) := 
  TL [(0x5003002001,0)]
noncomputable def s24_st5 (i : Nat) : List Nat := getW swAt (s24_stT5.get (0,0) i)
noncomputable def s24_hT5 : BTree (List Nat) := 
  TL [[0,0x271e50009c4840,0x2736d0009cca40,0x272250409c5841,0x273ad0409cb241,0x272450809c6042,0x273cd0809caa42,0x274e50c09d0843,0x2762d0c09d7243,0x275051009d1044,0x2764d1009d6a44,0x275651409d2845,0x2760d1409d7a45]]
noncomputable def s24_h5 (i : Nat) : List Nat := s24_hT5.get [] i
noncomputable def s24_chk5 (j : Nat) : Bool := stOKF true s24_T s24_t 4 7 s24_st4 (s24_st5 j) (s24_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s24_C5 : sp s24_chk5 1 0 := span_ok (by decide +kernel)
theorem s24_I5 : LevelNF true s24_T 5 1 s24_st5 := levelStepF s24_B s24_W s24_I4 s24_C5
theorem s24_L : LowN true s24_R s24_T 6 := lowSearchF s24_B s24_I5 (by omega) (by decide +kernel)

def s23_T : Nat := 0xeaa8c880eaa8c880
def s23_R : List Nat := [0, 1, 2, 3, 4]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_S0 : SliceN true s23_R s23_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s23_B s18_B s18_L (by decide +kernel)
theorem s23_S1 : SliceN true s23_R s23_T (0xaaaaaaaaaaaaaaaa,5,[1, 4, 2, 3]) := mkSlice (w:=1) s23_B s13_B s13_L (by decide +kernel)
theorem s23_S2 : SliceN true s23_R s23_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s23_B s11_B s11_L (by decide +kernel)
theorem s23_S3 : SliceN true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3, 4]) := mkSlice (w:=4) s23_B s2_B s2_L (by decide +kernel)
theorem s23_S4 : SliceN true s23_R s23_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s23_B s19_B s19_L (by decide +kernel)
theorem s23_S5 : SliceN true s23_R s23_T (0xff00ff00ff00ff00,4,[0, 1, 2, 4]) := mkSlice (w:=8) s23_B s2_B s2_L (by decide +kernel)
theorem s23_S6 : SliceN true s23_R s23_T (0xffff0000ffff,5,[1, 0, 2, 3]) := mkSlice (w:=0) s23_B s19_B s19_L (by decide +kernel)
theorem s23_S7 : SliceN true s23_R s23_T (0xffff0000ffff0000,6,[0, 1, 2, 3]) := mkSlice (w:=16) s23_B s24_B s24_L (by decide +kernel)
theorem s23_S8 : SliceN true s23_R s23_T (0xaa00aa00aa00aa,4,[1, 2, 4]) := mkSlice (w:=1) s23_B s11_B s11_L (by decide +kernel)
theorem s23_S9 : SliceN true s23_R s23_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s23_B s11_B s11_L (by decide +kernel)
def s23_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 1 => (0xaaaaaaaaaaaaaaaa,5,[1,4,2,3])
  | 2 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 3 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4])
  | 4 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 5 => (0xff00ff00ff00ff00,4,[0,1,2,4])
  | 6 => (0xffff0000ffff,5,[1,0,2,3])
  | 7 => (0xffff0000ffff0000,6,[0,1,2,3])
  | 8 => (0xaa00aa00aa00aa,4,[1,2,4])
  | 9 => (0xcccc0000cccc,4,[0,2,3])
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 10, SliceN true s23_R s23_T (s23_zAt i) := by
  intro i hi; interval_cases i
  · exact s23_S0
  · exact s23_S1
  · exact s23_S2
  · exact s23_S3
  · exact s23_S4
  · exact s23_S5
  · exact s23_S6
  · exact s23_S7
  · exact s23_S8
  · exact s23_S9
noncomputable def s23_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(7,[(3,2,3),(3,4,1)]),(7,[(2,2,3)]),(7,[(3,2,3)])])) (
  TL [(7,[(0,0,2)]),(7,[(1,0,2),(0,4,1)]),(7,[(1,0,2)]),(7,[(1,0,3),(0,4,2)]),(7,[(1,0,2),(2,4,3)]),(7,[(2,0,3)]),(7,[(3,0,2)]),(7,[(1,2,3)])])) (TN (
  TL [(8,[]),(9,[]),(7,[(0,0,1)]),(7,[(2,0,1)]),(7,[(0,0,3),(3,4,1)]),(7,[(0,0,3),(1,4,2)]),(7,[(0,0,2),(1,4,3)]),(7,[(0,0,3),(3,4,2)])]) (
  TL [(7,[(1,1,2)]),(7,[(2,1,3)]),(7,[(0,1,3)]),(7,[(0,1,2)]),(7,[(2,1,3),(1,4,2)]),(7,[(2,1,2)]),(7,[(0,2,3)]),(7,[(0,2,3),(1,2,3)])]))
noncomputable def s23_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s23_cT.get (0,[]) i
noncomputable def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
noncomputable def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s23_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
noncomputable def s23_t : FTabs := ⟨35, s23_cutAt, [(7,128),(11,2048),(14,16384),(19,524288),(21,2097152),(25,33554432),(30,0x40000000),(29,0x20000000),(15,32768),(23,8388608),(27,0x8000000)], 0, s23_kwAt, 2, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s23_st3 (_ : Nat) : List Nat := []
theorem s23_I3 : LevelNF true s23_T 3 0 s23_st3 := by intro j hj; omega
noncomputable def s23_stT4 : BTree (Nat × Nat) := TN (TN (
  TL [(0x50030020bc076,0),(0x50030020bc0bd,0),(0x50030490bc006,0),(0xb0bf0be0010ac,0),(0xb0bf0010c00ac,0),(0x8b0030020010c1,0),(0xb08b0c2002001,0),(0xc30030020bc03a,0)]) (
  TL [(0xb00e0020010cc,0),(0xb00e0cd002001,0),(0xb00e0490010ce,0),(0xb00e0010cf0ce,0),(0xe0ca0020010d0,0),(0xb00e0020d1001,0),(0x50030020490d2,0)])) (
  TL [(0x50030c40010bc,0),(0x50030020bc0c5,0),(0x30020bc03a0ac,0),(0x50030020bc0c6,0),(0x50030c7002001,0),(0x50030020c8001,0),(0xb0ca0020010c9,0),(0xb00e0cb002001,0)])
noncomputable def s23_st4 (i : Nat) : List Nat := getW swAt (s23_stT4.get (0,0) i)
noncomputable def s23_hT4 : BTree (List Nat) := TN (TN (
  TL [[8],[],[],[],[],[],[],[3]]) (
  TL [[],[],[],[],[],[],[]])) (
  TL [[],[],[3],[],[8],[],[],[]])
noncomputable def s23_h4 (i : Nat) : List Nat := s23_hT4.get [] i
noncomputable def s23_chk4 (j : Nat) : Bool := stOKF true s23_T s23_t 3 0 s23_st3 (s23_st4 j) (s23_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C4 : sp s23_chk4 23 0 := span_ok (by decide +kernel)
theorem s23_I4 : LevelNF true s23_T 4 23 s23_st4 := levelStepF s23_B s23_W s23_I3 s23_C4
noncomputable def s23_stT5 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x380030020bc006,5),(0x50030020d3006,11),(0x30020bc0060d4,5),(0x50030020bc006,14),(0x5003002001076,11),(0x50030020010bd,11),(0x500300203a006,11),(0x5003049001006,11)]) (
  TL [(0xe0020f5008001,11),(0x50df002008001,11),(0xe0020080010ac,11),(0xe0030020010f6,11),(0x50030020010f7,11),(0x50030020010f8,11),(0x50030020010c5,11),(0xe0020010470ac,11)])) (TN (
  TL [(0x50030b80010d7,11),(0x50030b80e4001,11),(0x50030e60010e5,11),(0x50030020010e7,11),(0x50e80020d6001,11),(0x30020d60010e9,11),(0x50030020ea001,11),(0x50e80020010d7,11)]) (
  TL [(0x5003002049001,260),(0x30020490010d0,5),(0x5003002001105,11)]))) (TN (TN (
  TL [(0x8b0030020010d7,11),(0x8b0d8003002001,11),(0x50020d60010d9,11),(0x50020010d90d7,11),(0x30020da0010ac,11),(0x50030020010db,11),(0x500300201d007,11),(0x30020010dd0dc,11)]) (
  TL [(0x50030fd002001,11),(0x50030020010fe,11),(0x50c20020010b6,11),(0x50cb003002001,11),(0xe0ca0020010d7,11),(0x50030020ff001,11),(0x50030490010d7,11),(0x5003002001100,11)])) (
  TL [(0x50030020010bc,241),(0x30020010bc0f2,5),(0xdf0030020010bc,5),(0x30020010bc0f3,5),(0x30020010bc0ac,14),(0x30020010bc0f0,5),(0x50030020bc03a,14),(0x50030020bc03a,0)]))) (TN (TN (TN (
  TL [(0x5003097002001,11),(0x50030490010d5,11),(0x50030020be001,11),(0xbf0030020010ac,11),(0xb0bf0020010ac,0),(0x50bf0020be001,11),(0x50bf0020010c0,11),(0x8b0030020d6001,11)]) (
  TL [(0x300200103a0ac,11),(0x30020010f90ac,11),(0x50030020010fa,11),(0xfb0030ca002001,11),(0x50fc003002001,11),(0xe0ca0020d6001,11),(0x50030020010c9,11),(0x50030d6049001,11)])) (
  TL [(0x30020010d70e9,11),(0x50030020eb001,11),(0x50030ec002001,11),(0x50ee0020010ed,11),(0x50030020010ef,11),(0x50030020010f0,11),(0x50030020bc03a,11),(0xc30030020010bc,14)])) (TN (TN (
  TL [(0x50030020010de,11),(0x50df002001007,11),(0x50030e0002001,11),(0x50030020e1001,11),(0x50c2002001007,11),(0x50030020010e2,11),(0x50e3002001007,11),(0x50030d60b8001,11)]) (
  TL [(0xb00e0020010ce,0),(0xe0ca002049001,11),(0xe0ca0020010cf,11),(0xb00e002001101,0),(0xe1020ca002001,11),(0x50030020010c6,11),(0x50030020010d0,14),(0x5003002001103,11)])) (
  TL [(0x30020490010bc,5),(0x30020010dc020,5),(0xdf003002001020,5),(0x30020010f3020,5),(0x30020010ac020,14),(0x3002049001020,5),(0x50f4002008001,11),(0x5003002049001,11)])))
noncomputable def s23_st5 (i : Nat) : List Nat := getW swAt (s23_stT5.get (0,0) i)
noncomputable def s23_hT5 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[8195],[1],[9],[0xa009003,0x271701009c4904,10250507],[0x7008003004,10242312],[0,10246408],[0x9001003],[0x6004002,10250504]]) (
  TL [[4099],[29],[4099],[3],[3],[3],[0,10279176],[12289]])) (TN (
  TL [[],[12292],[],[8193],[36870],[],[2],[]]) (
  TL [[7,10332420],[8],[3]]))) (TN (TN (
  TL [[3,10267138],[],[],[],[],[3],[1],[4]]) (
  TL [[],[],[],[0,10304010],[3,10304002],[7],[8],[]])) (
  TL [[0xa002008,10275083],[],[],[2,10279937],[3,10283275],[8200],[0x9002003],[0x8003009,0x273ef0409c48c1,0x272e61809cc185,0x273aa2009cf287]]))) (TN (TN (TN (
  TL [[28680],[],[0x7008004],[3],[0x9005003,0x2722f1c09c78c7],[0x400e003005,0x271ec2809ca408],[20483,10259210],[]]) (
  TL [[20483,10283275],[5],[83910660],[4],[],[4,10300423],[0,10299660],[4]])) (
  TL [[],[28680],[2],[7],[2],[2],[50364420],[28675,10270984]])) (TN (TN (
  TL [[3],[6],[],[],[0,10267139],[3],[6],[50348034]]) (
  TL [[3,0x2756f0809d48c2,0x275ef1c09d68c7],[67239939,0x276302009d4b06,10316553],[3,0x275ec2409d5a02],[3,0x2766f0409d48c1],[4],[0,10287368],[0,10324236],[32775]])) (
  TL [[8199,0x271241409d0a01,10250502],[],[],[],[3],[8,10295809],[],[28680]])))
noncomputable def s23_h5 (i : Nat) : List Nat := s23_hT5.get [] i
noncomputable def s23_chk5 (j : Nat) : Bool := stOKF true s23_T s23_t 4 23 s23_st4 (s23_st5 j) (s23_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C5_0 : sp s23_chk5 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C5_1 : sp s23_chk5 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C5_2 : sp s23_chk5 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C5_3 : sp s23_chk5 3 96 := span_ok (by decide +kernel)
private theorem s23_C5 : sp s23_chk5 99 0 := (range_split s23_C5_0 (range_split s23_C5_1 (range_split s23_C5_2 s23_C5_3)))
theorem s23_I5 : LevelNF true s23_T 5 99 s23_st5 := levelStepF s23_B s23_W s23_I4 s23_C5
noncomputable def s23_stT6 : BTree (Nat × Nat) := TN (TN (TN (TN (
  TL [(0x38003002001006,45061),(0x5038003002001,11),(0x30020010060d4,45061),(0x50030020010d4,11),(0x30020010bc006,5),(0x50030020bc006,0),(0x3002001006020,5),(0x30020010060ac,45061)]) (
  TL [(0x30020011140ac,45061),(0x50030020010d3,11),(0xdf0030020010ac,45061),(0x50df003002001,11),(0x50030020010f3,11),(0x31150020010ac,45061),(0x30020010470ac,45061),(0xe0030020010ac,11)])) (TN (
  TL [(0x10c0030020010d7,45061),(0xb0050e8002001,0),(0xb0030020010e9,0),(0x510d003002001,0),(0x500300200110e,11),(0xc0030020010ba,45061),(0x30020010470ba,45061),(0x30020010ac0ba,11)]) (
  TL [(0x11c005003002001,11),(0x500300200111d,11),(0x50e3003002001,11)]))) (TN (TN (
  TL [(0x5003002109001,0),(0x50030020bc0bb,0),(0x50030020010b7,11),(0x50bf003002001,11),(0xb08b003002001,0),(0xb0050020010d9,0),(0x30020010dd0ac,11),(0x5003002001007,45069)]) (
  TL [(0x30020d60010b6,45061),(0x500300200111b,11),(0x50c2003002001,11),(0x30ca0020010d7,45061),(0x50030020010d7,45070),(0x30020010d70b6,45061),(0x50030020010ce,11),(0xb00e0ca002001,0)])) (
  TL [(0x50030020010bc,45070),(0x1120030020010bc,5),(0x30020010bc0ac,5),(0x50030020010bc,14),(0x50030020010bc,0),(0xc003002001020,5),(0x30020010ac020,5),(0x5003002001020,14)]))) (TN (TN (TN (
  TL [(0x5003002001006,45070),(0xb005106002001,0),(0xb003002001012,0),(0x5003107002001,0),(0x5003002001006,11),(0x5108003002001,11),(0x30020010d5020,5),(0x50030020010d5,45070)]) (
  TL [(0x30020011160ac,11),(0x5117003002001,11),(0xb118003002001,0),(0xb005002119001,0),(0x500300200111a,11),(0x50ee003002001,11),(0x30ca0020d6001,45061),(0x50030020d6001,45070)])) (
  TL [(0x30020d60010ba,45061),(0x30020010d70ba,45061),(0x300200110f0ba,45061),(0x5003002001110,11),(0x5003002111001,0),(0x30020d60010ed,45061),(0x30020010ed0d7,45061),(0x5112003002001,11)])) (TN (TN (
  TL [(0x30020010070ac,45061),(0x30020d6001007,45061),(0x30020010070d7,45061),(0x300200100710a,45061),(0x50030020b8001,11),(0xb0050030b8001,0),(0xb00500300110b,0),(0x10c0030020d6001,45061)]) (
  TL [(0x500300200103a,45070),(0x500300200103a,11),(0x5003002049001,45070),(0x5003002049001,11),(0x50030020010cf,45070),(0x102005003002001,45070),(0x50030020b9001,11),(0xe005003002001,11)])) (
  TL [(0x50030020010ac,11),(0x50f4003002001,11),(0x5003002001113,0),(0x30020f5008001,45061),(0x30020080010ac,45061),(0xe005002008001,11),(0x5003002001027,11),(0x50030020010dc,11)])))
noncomputable def s23_st6 (i : Nat) : List Nat := getW swAt (s23_stT6.get (0,0) i)
noncomputable def s23_hT6 : BTree (List Nat) := TN (TN (TN (TN (
  TL [[0x1002004003,10242314],[0x1005001002004003,0x8007006],[0x6005009,0x271a43809c6401],[0x1008004003009006,7],[0x100700900300200a,8],[0x200900300a,0x271c90809c4942,0x271a90c09c5143,10254665],[0x100900300200b00a,8],[0xa009005002006,10249217]]) (
  TL [[0x1005009002006],[0x1005001002004003,0x8007006,10246341],[0x5001003006],[0x1006005002001004,0x800700301d,0x282620809dd881,0x27faa1009f6884,10508421],[0x7008006002004,0x280ef040a0abc0,0x27fea2009f7888],[0x5001003004006],[0x5006003004,10533394],[0x1009001005006003,10,0x27e22200a0c887,0x281a2240a00a88,10533513]])) (TN (
  TL [[0x8007002001,0x279243009eac03,0x27b2c4809ec112],[0x14009003002,0x27aed1809e8846],[0x15009006003002,0x27b2d2009e9848],[0x9007003002],[0x1007008001004003,24585,10410945],[0x5009001006],[0x5009003006004],[0x1005001002009006,3]]) (
  TL [[0x400500a007009],[0x100500200400a003,28678],[0x100300600700a004,84029442,0x289a20809e2881]]))) (TN (TN (
  TL [[0x9007003002],[0x900300a002],[0x1003006005001009,0xd008007002004],[0x1007005001004003,8,0x273ea1c09ce886],[0x900f006003,0x274811409d1284,0x274e11809d3345,0x275612409d4b46],[0x10005003,0x275ed2009d6848],[0x1001006003002005,36874,0x273e71c09d8980,10291719],[0x2001005006003,0x276a42409da404,10339344]]) (
  TL [[0x5006007003,10570241],[0x100400300b007001,24581],[0x101e002001007004,24581,0x285620809e0881,10578634],[0x7008003001,0x28628480a17a02],[0x1005006003001004,28680,0x286a4340a19c04,10586383],[0x7008001003,0x285a8200a1ba00],[0x1007001004005003,8,10603020],[0x20004003,0x28761140a1ca84,0x28461180a1eb45,0x287ef1c0a18b46,10618953]])) (
  TL [[0x1005006007003004,0x8018002,0x27ca42409f1c04],[0x900700a003,0x27d273809f41cd,10443470],[0x300700900a,0x27deb0c09f69c3,10455438],[0xa007018009003,0x27ce60c09f4182,0x27e6e1009f4984,0x27ea32009c78c5,0x27e4a2409fb908,0x27f222c09f8a8a,10451595],[0x900a003007002],[0x901900800300a,10476238],[0x300801a00a009,0x27feb1c09fe9c7,10488206],[0xa008009018003,0x2802a280a01289,0x27fea2c0a0188b]]))) (TN (TN (TN (
  TL [[0x1002005006004003,4105,0x272701009c8904,0x271e42809ca909,10270989],[0x9003002001],[0x9006003002001],[0x7003002001],[0x1006005003001002,0x900a008007],[0x1006005001004003,32775],[0x100900300c00200a,8],[0x1005006001004003,9,0x273643409ccc04]]) (
  TL [[0x1006001003009005,10,10541440],[0x100700a005009001,32772],[0xa001003],[83890179],[0x100100800a00c007,0x6005004003],[0x100200100a007004,0x3006005008019,0x283a20809efb81,10551498],[83914755,0x28408200a10a07,0x28468480a0fa09],[0x8001004007,0x284e4340a12c09,10557711]])) (
  TL [[36870],[0x1008007009001006,5],[0x5009004006],[0x1007001005003002,8],[0x7005003002],[0x3008002007,0x27be83009eea01],[0x7008002001,10422784],[0x600500a004003]])) (TN (TN (
  TL [[0x9005006003,0x277680c09dca00],[28675,0x274e81009dea01,10318852],[0x7008001003,0x278280c09dfa00,0x276102409d4a09],[83910659,0x278a80c09e1a00],[0x1005009003001002,0x12008007006,0x2792f2c09e38cb],[0x12009003002,0x279cd1809e5846],[0x9003002001],[0x1001002003004007,8,0x278e43009e7c08,0x27a6c4809e9112]]) (
  TL [[0x9002004003,10463498],[0x1001004002009003,0x6008007,0x2886f0409c88c1,0x27ca32009ca8c5,0x2834a2409fb908,10537610],[0x1018001005003004,6,0x287643c0a22c0a],[0x1007003002001004,24584,0x288ea0009c8880,0x2736a0409cb881,0x2806a1009fc884,0x2896e200a24988,0x286af2c0a138cb],[0x1006005003004,0x287a43c0a03c04],[16392,10619147],[0x1003005001004009,0x21008007],[0x1001006005004003,32775,10500231]])) (
  TL [[0x1002001009005006,0x7008004003],[0x1003005001009004,32775,0x280e2180a02885],[0xa009007005],[0x100500400100a003,114715,0x280c8240a03a06,0x28128480a02a0c],[0x101a006004005003,10,0x281a8480a05a03],[0xa001005004003,0x28122240a083c7,10513033],[0x1006005002001003,0xa008007,10334407],[0x100200a004006001,0x7008003,0x276e21c0a093c0,10476168]])))
noncomputable def s23_h6 (i : Nat) : List Nat := s23_hT6.get [] i
noncomputable def s23_chk6 (j : Nat) : Bool := stOKF true s23_T s23_t 5 99 s23_st5 (s23_st6 j) (s23_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C6_0 : sp s23_chk6 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C6_1 : sp s23_chk6 32 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C6_2 : sp s23_chk6 32 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C6_3 : sp s23_chk6 3 96 := span_ok (by decide +kernel)
private theorem s23_C6 : sp s23_chk6 99 0 := (range_split s23_C6_0 (range_split s23_C6_1 (range_split s23_C6_2 s23_C6_3)))
theorem s23_I6 : LevelNF true s23_T 6 99 s23_st6 := levelStepF s23_B s23_W s23_I5 s23_C6
noncomputable def s23_stT7 : BTree (Nat × Nat) := TN (TN (
  TL [(0x5003002001006,11),(0x5003013002001,11),(0x50030020010d5,11),(0x50030020010bb,11),(0x5003002001007,11),(0x510c003002001,11),(0x50030020010ba,11),(0x50030020010ed,11)]) (
  TL [(0x50030020d6001,11),(0x50030020010d7,11),(0x50030ca002001,11),(0xe005003002001,11),(0x50030020010b6,11),(0x500311f002001,11),(0x500300200110a,11)])) (
  TL [(0x50030020010bc,11),(0x50030020010bc,0),(0x5003002001020,0),(0x500300200111e,11),(0x5003002008001,11),(0x500c003002001,11),(0x50030020010ac,11),(0x50030020010b2,11)])
noncomputable def s23_st7 (i : Nat) : List Nat := getW swAt (s23_stT7.get (0,0) i)
noncomputable def s23_hT7 : BTree (List Nat) := TN (TN (
  TL [[0x100b00100a009003,2,0x271670809c4942,0x2720b0809c7242,0x271870c09c5143,0x271eb0c09c6a43,0x272642009c8888,0x273092409caa88,0x273253009cba4a],[0x1005009003002001,32775,0x273cc2409cd909,0x273ac2809ce10a,10287371],[0x100500a009003001,33583112,0x274670809d0bc0,0x274aa2009d21c3,10303820],[0x100a001009003002,28680,0x275301009d0bc1,10311944],[0x1001011002009003,0x7008005,0x276070c09d73c1,0x276900c09d8a03,0x276e52809db289,0x277612c09dca4a,0x277ed3809deb4b],[0x1013001009003002,0x8007005,0x278641809e0886,0x278e12009e2c06,0x279843009e4b48,0x279e43409e6b0c],[0x1002006003005009,0x8007001016,0x27a2b0809c78c1,0x27aa92409e9949,0x27b212c09eba8a,0x27bad3409edb4b],[0x1008001009003002,94215,0x27c501009f03c1,0x27cad2c09f184b]]) (
  TL [[0x100200100800a007,20483,0x27761080a10a80,0x27b490809e3942,0x277810c09f1b42,0x27b290c09e4143,0x284671809f2343,0x284a1300a121c7,0x28529300a1394c,10572620],[0x1003002008007001,5,0x285a7080a15bc0,0x277a1180a171c3,0x27b891809e4946,0x277c11c09f2b46,0x27b691c09e5147,0x285e13009f3347,0x28669300a1894c,10593100],[0x100801f001005003,7,0x284a1200a1aa85,0x286e8300a17b48],[0x1018006005004003,0x8007001009,0x274e90009cc840,0x287620c0a1c843,0x27d211009e8a83,0x27eea1009f7884,0x2830a140a01885,0x282ea180a02086,0x287e21c0a1e847,0x2882d1c0a08a87,0x2862d200a13848,0x28861380a1b909],[0x1008001006005003,139271,0x288e70c0a233c1,0x285212c0a0d289,10591051],[0x500100a007003,10637770],[0x100800a005006007,0x9003001002,0x289a7080a263c0,0x27bc91809df846]])) (
  TL [[0x100900a003008007,83890178,0x27d070c09f39c2,10438988],[0x100800700900300a,2,0x27d850c09f5942,0x272631009c8844,0x27dc91c09d5bc4,0x27de52409f6a48],[0x2009003008,0x272a11009f8bc0,0x27e651c09d2a44,0x27e852009fb247,0x27ee52409faa48],[0x100900a007003002,1,10456068],[0x100800500a001003,114695,0x27f871c09fd3c5,0x27fe12809ff408,0x28067300a00a4a],[0x100200400a003001,0x8007005,0x277010c0a02882,0x27e6a1009e9a43,0x280eb3009fd389],[0x100100900a005006,0x700301a,0x2812d0009c78c0,0x281a5080a063c0,0x2822b080a079c2,0x272e1140a09b42,0x27ac91809dc846,0x27aea1c09da887,0x27eaa2009f6888,0x282a9240a00849,0x2832e300a0b98c],[0x1008005002003001,40967,0x283a80c0a0e1c3,10552323]])
noncomputable def s23_h7 (i : Nat) : List Nat := s23_hT7.get [] i
noncomputable def s23_chk7 (j : Nat) : Bool := stOKF true s23_T s23_t 6 99 s23_st6 (s23_st7 j) (s23_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C7 : sp s23_chk7 23 0 := span_ok (by decide +kernel)
theorem s23_I7 : LevelNF true s23_T 7 23 s23_st7 := levelStepF s23_B s23_W s23_I6 s23_C7
noncomputable def s23_stT8 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s23_st8 (i : Nat) : List Nat := getW swAt (s23_stT8.get (0,0) i)
noncomputable def s23_hT8 : BTree (List Nat) := 
  TL [[8,0x271650009c4840,0x271ed0009c6a40,0x272650409c8841,0x272ed0409cb241,0x272850809c9042,0x2730d0809caa42,0x273620c09cc843,0x273ed0c09cea83,0x274651009d0844,0x274ed1009d3244,0x274851409d1045,0x2750d1409d2a45,0x2756d1809d4846,0x275e51c09d6847,0x2764d1c09d8a47,0x276cd2009d9848,0x276ad2409da049]]
noncomputable def s23_h8 (i : Nat) : List Nat := s23_hT8.get [] i
noncomputable def s23_chk8 (j : Nat) : Bool := stOKF true s23_T s23_t 7 23 s23_st7 (s23_st8 j) (s23_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s23_C8 : sp s23_chk8 1 0 := span_ok (by decide +kernel)
theorem s23_I8 : LevelNF true s23_T 8 1 s23_st8 := levelStepF s23_B s23_W s23_I7 s23_C8
theorem s23_L : LowN true s23_R s23_T 9 := lowSearchF s23_B s23_I8 (by omega) (by decide +kernel)

def s12_T : Nat := 0xfefefee8fefefee8
def s12_R : List Nat := [0, 1, 2, 3, 4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xff00ff00ff00ff,7,[0, 1, 2, 4]) := mkSlice (w:=0) s12_B s16_B s16_L (by decide +kernel)
def s12_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,7,[0,1,2,4])
  | _ => (0,0,[])
theorem s12_Y : ∀ i < 1, SliceN true s12_R s12_T (s12_zAt i) := by
  intro i hi; interval_cases i
  · exact s12_S0
noncomputable def s12_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s12_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s12_cT.get (0,[]) i
noncomputable def s12_cutAt (i : Nat) : CutV := mkCutF true s12_zAt (s12_cAt i)
noncomputable def s12_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s12_permAt (_ : Nat) : List Nat := []
noncomputable def s12_t : FTabs := ⟨1, s12_cutAt, [(3,8),(5,32),(9,512),(17,131072),(6,64),(10,1024),(12,4096),(18,262144),(20,1048576)], 0, s12_kwAt, 0, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s12_st6 (_ : Nat) : List Nat := []
theorem s12_I6 : LevelNF true s12_T 6 0 s12_st6 := by intro j hj; omega
noncomputable def s12_stT7 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s12_st7 (i : Nat) : List Nat := getW swAt (s12_stT7.get (0,0) i)
noncomputable def s12_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s12_h7 (i : Nat) : List Nat := s12_hT7.get [] i
noncomputable def s12_chk7 (j : Nat) : Bool := stOKF true s12_T s12_t 6 0 s12_st6 (s12_st7 j) (s12_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s12_C7 : sp s12_chk7 1 0 := span_ok (by decide +kernel)
theorem s12_I7 : LevelNF true s12_T 7 1 s12_st7 := levelStepF s12_B s12_W s12_I6 s12_C7
theorem s12_L : LowN true s12_R s12_T 8 := lowSearchF s12_B s12_I7 (by omega) (by decide +kernel)

def s10_T : Nat := 0xe8a8e8a8e8a8e8a8
def s10_R : List Nat := [0, 1, 2, 3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s10_B s11_B s11_L (by decide +kernel)
def s10_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s10_Y : ∀ i < 1, SliceN true s10_R s10_T (s10_zAt i) := by
  intro i hi; interval_cases i
  · exact s10_S0
noncomputable def s10_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s10_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s10_cT.get (0,[]) i
noncomputable def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
noncomputable def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s10_permAt (_ : Nat) : List Nat := []
noncomputable def s10_t : FTabs := ⟨1, s10_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s10_kwAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st3 (_ : Nat) : List Nat := []
theorem s10_I3 : LevelNF true s10_T 3 0 s10_st3 := by intro j hj; omega
noncomputable def s10_stT4 : BTree (Nat × Nat) := 
  TL [(0x5003002001,0)]
noncomputable def s10_st4 (i : Nat) : List Nat := getW swAt (s10_stT4.get (0,0) i)
noncomputable def s10_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s10_h4 (i : Nat) : List Nat := s10_hT4.get [] i
noncomputable def s10_chk4 (j : Nat) : Bool := stOKF true s10_T s10_t 3 0 s10_st3 (s10_st4 j) (s10_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s10_C4 : sp s10_chk4 1 0 := span_ok (by decide +kernel)
theorem s10_I4 : LevelNF true s10_T 4 1 s10_st4 := levelStepF s10_B s10_W s10_I3 s10_C4
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchF s10_B s10_I4 (by omega) (by decide +kernel)

def s1_T : Nat := 0xe8a8c800e8a8c800
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,3,19)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xff00ff00ff00ff00,5,[1, 0, 2, 4]) := mkSlice (w:=8) s1_B s10_B s10_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,5,[1,0,2,4])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 1, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s1_permAt (_ : Nat) : List Nat := []
noncomputable def s1_t : FTabs := ⟨1, s1_cutAt, [(11,2048),(14,16384),(19,524288),(21,2097152),(29,0x20000000),(30,0x40000000)], 0, s1_kwAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st4 (_ : Nat) : List Nat := []
theorem s1_I4 : LevelNF true s1_T 4 0 s1_st4 := by intro j hj; omega
noncomputable def s1_stT5 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s1_st5 (i : Nat) : List Nat := getW swAt (s1_stT5.get (0,0) i)
noncomputable def s1_hT5 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s1_h5 (i : Nat) : List Nat := s1_hT5.get [] i
noncomputable def s1_chk5 (j : Nat) : Bool := stOKF true s1_T s1_t 4 0 s1_st4 (s1_st5 j) (s1_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s1_C5 : sp s1_chk5 1 0 := span_ok (by decide +kernel)
theorem s1_I5 : LevelNF true s1_T 5 1 s1_st5 := levelStepF s1_B s1_W s1_I4 s1_C5
theorem s1_L : LowN true s1_R s1_T 6 := lowSearchF s1_B s1_I5 (by omega) (by decide +kernel)

def s27_T : Nat := 0xfeeafeeafeeafeea
def s27_R : List Nat := [0, 1, 2, 3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN true s27_R s27_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s27_B s11_B s11_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 1, SliceN true s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
noncomputable def s27_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s27_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s27_cT.get (0,[]) i
noncomputable def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
noncomputable def s27_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s27_permAt (_ : Nat) : List Nat := []
noncomputable def s27_t : FTabs := ⟨1, s27_cutAt, [(6,64),(1,2),(10,1024),(12,4096),(3,8),(5,32),(9,512)], 0, s27_kwAt, 0, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s27_st3 (_ : Nat) : List Nat := []
theorem s27_I3 : LevelNF true s27_T 3 0 s27_st3 := by intro j hj; omega
noncomputable def s27_stT4 : BTree (Nat × Nat) := 
  TL [(0x5003002001,0)]
noncomputable def s27_st4 (i : Nat) : List Nat := getW swAt (s27_stT4.get (0,0) i)
noncomputable def s27_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s27_h4 (i : Nat) : List Nat := s27_hT4.get [] i
noncomputable def s27_chk4 (j : Nat) : Bool := stOKF true s27_T s27_t 3 0 s27_st3 (s27_st4 j) (s27_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s27_C4 : sp s27_chk4 1 0 := span_ok (by decide +kernel)
theorem s27_I4 : LevelNF true s27_T 4 1 s27_st4 := levelStepF s27_B s27_W s27_I3 s27_C4
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchF s27_B s27_I4 (by omega) (by decide +kernel)

def s26_T : Nat := 0xfeeafcc8feeafcc8
def s26_R : List Nat := [0, 1, 2, 3, 4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
theorem s26_S0 : SliceN true s26_R s26_T (0x555500005555,4,[1, 2, 3]) := mkSlice (w:=0) s26_B s11_B s11_L (by decide +kernel)
theorem s26_S1 : SliceN true s26_R s26_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) s26_B s2_B s2_L (by decide +kernel)
theorem s26_S2 : SliceN true s26_R s26_T (0xff00ff00ff00ff,4,[0, 1, 2, 4]) := mkSlice (w:=0) s26_B s2_B s2_L (by decide +kernel)
theorem s26_S3 : SliceN true s26_R s26_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s26_B s27_B s27_L (by decide +kernel)
def s26_zAt : Nat → SliceD
  | 0 => (0x555500005555,4,[1,2,3])
  | 1 => (0xf0f0f0f0f0f0f0f,4,[0,1,3,4])
  | 2 => (0xff00ff00ff00ff,4,[0,1,2,4])
  | 3 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s26_Y : ∀ i < 4, SliceN true s26_R s26_T (s26_zAt i) := by
  intro i hi; interval_cases i
  · exact s26_S0
  · exact s26_S1
  · exact s26_S2
  · exact s26_S3
noncomputable def s26_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s26_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s26_cT.get (0,[]) i
noncomputable def s26_cutAt (i : Nat) : CutV := mkCutF true s26_zAt (s26_cAt i)
noncomputable def s26_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s26_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
noncomputable def s26_t : FTabs := ⟨4, s26_cutAt, [(3,8),(6,64),(12,4096),(10,1024),(17,131072),(21,2097152),(13,8192),(22,4194304),(25,33554432),(7,128),(26,67108864),(11,2048)], 0, s26_kwAt, 2, s26_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s26_W : FTabsP true s26_R s26_T s26_t :=
  ⟨cutsGoodF s26_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s26_T (s26_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s26_T (s26_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s26_st3 (_ : Nat) : List Nat := []
theorem s26_I3 : LevelNF true s26_T 3 0 s26_st3 := by intro j hj; omega
noncomputable def s26_stT4 : BTree (Nat × Nat) := 
  TL [(0xb0030020010dc,0)]
noncomputable def s26_st4 (i : Nat) : List Nat := getW swAt (s26_stT4.get (0,0) i)
noncomputable def s26_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s26_h4 (i : Nat) : List Nat := s26_hT4.get [] i
noncomputable def s26_chk4 (j : Nat) : Bool := stOKF true s26_T s26_t 3 0 s26_st3 (s26_st4 j) (s26_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C4 : sp s26_chk4 1 0 := span_ok (by decide +kernel)
theorem s26_I4 : LevelNF true s26_T 4 1 s26_st4 := levelStepF s26_B s26_W s26_I3 s26_C4
noncomputable def s26_stT5 : BTree (Nat × Nat) := 
  TL [(0x500c003002001,11),(0x50030020010ac,11),(0xe005003002001,11)]
noncomputable def s26_st5 (i : Nat) : List Nat := getW swAt (s26_stT5.get (0,0) i)
noncomputable def s26_hT5 : BTree (List Nat) := 
  TL [[3,10242828],[4100],[2]]
noncomputable def s26_h5 (i : Nat) : List Nat := s26_hT5.get [] i
noncomputable def s26_chk5 (j : Nat) : Bool := stOKF true s26_T s26_t 4 1 s26_st4 (s26_st5 j) (s26_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C5 : sp s26_chk5 3 0 := span_ok (by decide +kernel)
theorem s26_I5 : LevelNF true s26_T 5 3 s26_st5 := levelStepF s26_B s26_W s26_I4 s26_C5
noncomputable def s26_stT6 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s26_st6 (i : Nat) : List Nat := getW swAt (s26_stT6.get (0,0) i)
noncomputable def s26_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0x271891009c4944,0x271691409c5145,10250567]]
noncomputable def s26_h6 (i : Nat) : List Nat := s26_hT6.get [] i
noncomputable def s26_chk6 (j : Nat) : Bool := stOKF true s26_T s26_t 5 3 s26_st5 (s26_st6 j) (s26_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s26_C6 : sp s26_chk6 1 0 := span_ok (by decide +kernel)
theorem s26_I6 : LevelNF true s26_T 6 1 s26_st6 := levelStepF s26_B s26_W s26_I5 s26_C6
theorem s26_L : LowN true s26_R s26_T 7 := lowSearchF s26_B s26_I6 (by omega) (by decide +kernel)

def s28_T : Nat := 0xeac8e880eac8e880
def s28_R : List Nat := [0, 1, 2, 3, 4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
theorem s28_S0 : SliceN true s28_R s28_T (0xcccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s28_B s13_B s13_L (by decide +kernel)
theorem s28_S1 : SliceN true s28_R s28_T (0xaaaaaaaaaaaaaaaa,5,[1, 3, 2, 4]) := mkSlice (w:=1) s28_B s13_B s13_L (by decide +kernel)
theorem s28_S2 : SliceN true s28_R s28_T (0xa0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s28_B s11_B s11_L (by decide +kernel)
theorem s28_S3 : SliceN true s28_R s28_T (0xf0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s28_B s18_B s18_L (by decide +kernel)
theorem s28_S4 : SliceN true s28_R s28_T (0xff00ff00ff00ff,5,[1, 0, 2, 4]) := mkSlice (w:=0) s28_B s19_B s19_L (by decide +kernel)
theorem s28_S5 : SliceN true s28_R s28_T (0xcc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s28_B s11_B s11_L (by decide +kernel)
theorem s28_S6 : SliceN true s28_R s28_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s28_B s18_B s18_L (by decide +kernel)
theorem s28_S7 : SliceN true s28_R s28_T (0xaaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s28_B s11_B s11_L (by decide +kernel)
theorem s28_S8 : SliceN true s28_R s28_T (0xffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s28_B s20_B s20_L (by decide +kernel)
theorem s28_S9 : SliceN true s28_R s28_T (0xffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) s28_B s2_B s2_L (by decide +kernel)
theorem s28_S10 : SliceN true s28_R s28_T (0xcccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s28_B s11_B s11_L (by decide +kernel)
theorem s28_S11 : SliceN true s28_R s28_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s28_B s11_B s11_L (by decide +kernel)
theorem s28_S12 : SliceN true s28_R s28_T (0xf0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s28_B s11_B s11_L (by decide +kernel)
def s28_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[0,2,3,4])
  | 1 => (0xaaaaaaaaaaaaaaaa,5,[1,3,2,4])
  | 2 => (0xa0a0a0a0a0a0a0a,4,[1,3,4])
  | 3 => (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4])
  | 4 => (0xff00ff00ff00ff,5,[1,0,2,4])
  | 5 => (0xcc00cc00cc00cc,4,[0,2,4])
  | 6 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 7 => (0xaaaa0000aaaa,4,[1,2,3])
  | 8 => (0xffff0000ffff,7,[0,1,2,3])
  | 9 => (0xffff0000ffff0000,4,[0,1,2,3])
  | 10 => (0xcccc0000cccc,4,[0,2,3])
  | 11 => (0xff000000ff00,4,[0,1,2])
  | 12 => (0xf0f00000f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s28_Y : ∀ i < 13, SliceN true s28_R s28_T (s28_zAt i) := by
  intro i hi; interval_cases i
  · exact s28_S0
  · exact s28_S1
  · exact s28_S2
  · exact s28_S3
  · exact s28_S4
  · exact s28_S5
  · exact s28_S6
  · exact s28_S7
  · exact s28_S8
  · exact s28_S9
  · exact s28_S10
  · exact s28_S11
  · exact s28_S12
noncomputable def s28_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]) (
  TL [(8,[(0,2,3)])])) (
  TL [(8,[(0,0,1)]),(9,[]),(10,[]),(8,[(0,0,2)]),(11,[]),(12,[]),(8,[(0,0,3)]),(8,[])])
noncomputable def s28_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s28_cT.get (0,[]) i
noncomputable def s28_cutAt (i : Nat) : CutV := mkCutF true s28_zAt (s28_cAt i)
noncomputable def s28_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s28_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,2]
  | _ => []
noncomputable def s28_t : FTabs := ⟨17, s28_cutAt, [(7,128),(11,2048),(13,8192),(19,524288),(14,16384),(22,4194304),(25,33554432),(29,0x20000000),(30,0x40000000),(27,0x8000000),(23,8388608)], 0, s28_kwAt, 2, s28_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s28_W : FTabsP true s28_R s28_T s28_t :=
  ⟨cutsGoodF s28_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s28_T (s28_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s28_T (s28_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s28_st3 (_ : Nat) : List Nat := []
theorem s28_I3 : LevelNF true s28_T 3 0 s28_st3 := by intro j hj; omega
noncomputable def s28_stT4 : BTree (Nat × Nat) := TN (
  TL [(0xb0050030b8120,0),(0x5003002001121,0),(0x3c00500300201d,0),(0x5122003002001,0),(0x3c123003002001,0),(0x3c003002001124,0),(0xb0050030b801d,0),(0x500300201d125,0)]) (
  TL [(0x2c00500300201d,0),(0x500300201d126,0)])
noncomputable def s28_st4 (i : Nat) : List Nat := getW swAt (s28_stT4.get (0,0) i)
noncomputable def s28_hT4 : BTree (List Nat) := TN (
  TL [[],[],[],[],[],[],[],[]]) (
  TL [[],[]])
noncomputable def s28_h4 (i : Nat) : List Nat := s28_hT4.get [] i
noncomputable def s28_chk4 (j : Nat) : Bool := stOKF true s28_T s28_t 3 0 s28_st3 (s28_st4 j) (s28_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C4 : sp s28_chk4 10 0 := span_ok (by decide +kernel)
theorem s28_I4 : LevelNF true s28_T 4 10 s28_st4 := levelStepF s28_B s28_W s28_I3 s28_C4
noncomputable def s28_stT5 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x50030020d3006,11),(0x5003002001076,11),(0x50030020010bd,11),(0x500300203a006,11),(0x510c003002120,11),(0x50030010160ac,11),(0x1270030020010ba,0),(0x5003002001007,295)]) (
  TL [(0x5003002001135,11),(0x5003002001136,11),(0x5003002001103,11)])) (
  TL [(0x500300200112e,11),(0x500300201d007,11),(0x30020f5001125,5),(0x500300212f001,11),(0x510c00300201d,11),(0x50030b80010ac,11),(0x50030b8001128,11),(0x500300201d130,11)])) (TN (
  TL [(0x510c003002001,295),(0x50030020010ac,60),(0x5003002001128,60),(0x5003002001129,295),(0x500300200112a,60),(0x500312b002001,295),(0x500300200112c,60),(0x500312d002001,11)]) (
  TL [(0x502b00300201d,11),(0x50030b8001131,11),(0x50030b8001132,11),(0x5133003002001,11),(0x5003002001125,13),(0x30020010ac125,5),(0x5003002134001,11),(0x3002001128125,5)]))
noncomputable def s28_st5 (i : Nat) : List Nat := getW swAt (s28_stT5.get (0,0) i)
noncomputable def s28_hT5 : BTree (List Nat) := TN (TN (TN (
  TL [[16385],[0x800a003004],[],[16385],[5,10242310],[3],[24581],[10,10249220]]) (
  TL [[],[],[]])) (
  TL [[0xa008002001],[0xb006007001,0x271a81009c5401],[40968],[],[0xb007006001,0x272ec3409ca906],[2],[],[0xb006007001,0x273281009c5401]])) (TN (
  TL [[0xa00d005006,0x271e43409c7106],[],[12302],[0,0x272900809c9202],[12296],[10],[],[32778]]) (
  TL [[0xb007006001,0x2736c3409ca906],[],[],[0xa008002001],[0x400300200800a,10270984],[],[1],[]]))
noncomputable def s28_h5 (i : Nat) : List Nat := s28_hT5.get [] i
noncomputable def s28_chk5 (j : Nat) : Bool := stOKF true s28_T s28_t 4 10 s28_st4 (s28_st5 j) (s28_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C5_0 : sp s28_chk5 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C5_1 : sp s28_chk5 3 32 := span_ok (by decide +kernel)
private theorem s28_C5 : sp s28_chk5 35 0 := (range_split s28_C5_0 s28_C5_1)
theorem s28_I5 : LevelNF true s28_T 5 35 s28_st5 := levelStepF s28_B s28_W s28_I4 s28_C5
noncomputable def s28_stT6 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x38003002001006,45061),(0x30020010060d4,45061),(0x30020010060ba,45061),(0x5003002001006,45070),(0xb005106002001,0),(0xb003002001012,0),(0x5003002001137,0),(0x5003002001120,11)]) (
  TL [(0x500300200103a,11),(0x500300200113b,11)])) (
  TL [(0xb00500300110b,0),(0x510c003002001,45069),(0x10c0030020010ac,45061),(0x10c003002001128,45061),(0xb005098002001,0),(0xb0030020010e9,0),(0x5003002001125,0),(0x30020010550ac,45061)])) (TN (
  TL [(0x3c005003002001,0),(0x30020f50010ba,11),(0x30020f5001007,45061),(0x5003002001007,45069),(0x30020010070ac,45061),(0x3002001007128,45061),(0x500300200101d,11),(0xb00500300201d,0)]) (
  TL [(0x30020010ed0ac,45061),(0x5003002001138,11),(0x30020010ed128,45061),(0x5003002001027,11),(0x50030020010d3,11),(0x30020010470ba,45061),(0x139005003002001,0),(0x13a005003002001,0)]))
noncomputable def s28_st6 (i : Nat) : List Nat := getW swAt (s28_stT6.get (0,0) i)
noncomputable def s28_hT6 : BTree (List Nat) := TN (TN (TN (
  TL [[0x1002004003],[0x7005006,10245122],[0x5007001006,10245122],[0x1002005007003004,1,0x271b01009c5904,0x272043409c7909],[0x6003002001],[0x6003002001],[0x6003002001],[0x1001004003006005,0xa008002,0x2728b1809c89c6]]) (
  TL [[0x1008001004002003,0xd00700a,0x279cf0409c58c1,10254533],[0x1008002006004003,20490]])) (
  TL [[0x6003002001],[0x1005004003001002,0x800b007,0x276441c09d8904,0x2782c4409df910,10359572],[0x1005001006002007,11,0x2786c4c09d990c],[0xb007005002001,0x276a43009e3403,10369811],[0x6001003],[0x8007003002],[0x8003002,0x278252009d6848,0x278ed2009e1a48],[12292]])) (TN (
  TL [[40963,0x273011409cb284,0x273691409cd145,0x274011809ceb45,0x274812409d0b46,10300233],[0x1006002001007005,53251,10267147],[0x800b005003,0x273081409d3a01,10271246],[0x100b005007003001,0x8004002,0x275501009c9401,0x275642409cd205,10318612],[0xb001007006003,0x273682809c9c07],[0x1005007004001003,11,0x273a82809d7a00],[0x1002004003006001,0x700b00a008,0x276271809d58c6,0x276cf1809da2c6],[0x700b006001,0x277250409db841,0x277cd0409de241]]) (
  TL [[0x5006002007],[0x1008004003005001,45066],[8193,10373632],[0x1005002006003001,0xb00a008],[0x1005001002004003,0xa008007,10242245],[0x5003007004,10377728],[0x6001003],[83910659]]))
noncomputable def s28_h6 (i : Nat) : List Nat := s28_hT6.get [] i
noncomputable def s28_chk6 (j : Nat) : Bool := stOKF true s28_T s28_t 5 35 s28_st5 (s28_st6 j) (s28_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C6_0 : sp s28_chk6 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C6_1 : sp s28_chk6 2 32 := span_ok (by decide +kernel)
private theorem s28_C6 : sp s28_chk6 34 0 := (range_split s28_C6_0 s28_C6_1)
theorem s28_I6 : LevelNF true s28_T 6 34 s28_st6 := levelStepF s28_B s28_W s28_I5 s28_C6
noncomputable def s28_stT7 : BTree (Nat × Nat) := TN (
  TL [(0x5003002001006,11),(0x5003013002001,11),(0x50030020010d5,11),(0x5003002001007,11),(0x510c003002001,11),(0x50030020010ac,11),(0x5003002001128,11),(0x50030020010dd,11)]) (
  TL [(0x500c003002001,11),(0x50030020010ba,11),(0x50030020010b2,11),(0x50030ca002001,11),(0xe005003002001,11),(0x50030020010b6,11)])
noncomputable def s28_st7 (i : Nat) : List Nat := getW swAt (s28_stT7.get (0,0) i)
noncomputable def s28_hT7 : BTree (List Nat) := TN (
  TL [[0x1002009001006003,0x7004008,0x271890809c4942,0x271690c09c5143,0x271c92409c6a47,10254668],[0x1005006003002001,36872,0x2728c2409c8909,0x2726c2809c910a,10267403],[0x100900b006003001,0x8002004],[0x100100800200c003,20487,0x273281009cc3c1,0x273a12809ce289,0x274292809cf94a,10296138],[0x1004001008003002,0x9007005,0x275041809d3086,0x274011c09d4c06,0x275a91c09d5947,0x276443009d7b47,0x276ac3409d9b0c],[0x100b001007005006,67121165,0x275a51809d0846,0x2772d1809dba46],[0x100400200b005001,3,0x274611809ddbc0,0x277491809d7946,10349382],[0x100200f003006005,0x8004001007]]) (
  TL [[0x100b004006003001,0x8005002,10352770],[0x100600d005003007,0x4001008002,0x271a11409e13c1,0x273622809e1a49],[0x100b002006003001,9,10365444],[0x1004001005006003,17,10369547],[0x100600d005004003,0x8001002007,0x279220c09c7840,10375303],[0x100400100d005003,28678,10380225]])
noncomputable def s28_h7 (i : Nat) : List Nat := s28_hT7.get [] i
noncomputable def s28_chk7 (j : Nat) : Bool := stOKF true s28_T s28_t 6 34 s28_st6 (s28_st7 j) (s28_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C7 : sp s28_chk7 14 0 := span_ok (by decide +kernel)
theorem s28_I7 : LevelNF true s28_T 7 14 s28_st7 := levelStepF s28_B s28_W s28_I6 s28_C7
noncomputable def s28_stT8 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s28_st8 (i : Nat) : List Nat := getW swAt (s28_stT8.get (0,0) i)
noncomputable def s28_hT8 : BTree (List Nat) := 
  TL [[65545,0x271650009c4840,0x271cd0009c6a40,0x272250409c7841,0x272cd0409ca241,0x273450809cb842,0x273cd0809cda42,0x273251009cc044,0x273ad1009ce244,0x272451409c8045,0x272ad1409c9a45,0x274251c09cf847,0x2748d1c09d1a47]]
noncomputable def s28_h8 (i : Nat) : List Nat := s28_hT8.get [] i
noncomputable def s28_chk8 (j : Nat) : Bool := stOKF true s28_T s28_t 7 14 s28_st7 (s28_st8 j) (s28_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s28_C8 : sp s28_chk8 1 0 := span_ok (by decide +kernel)
theorem s28_I8 : LevelNF true s28_T 8 1 s28_st8 := levelStepF s28_B s28_W s28_I7 s28_C8
theorem s28_L : LowN true s28_R s28_T 9 := lowSearchF s28_B s28_I8 (by omega) (by decide +kernel)

def s29_T : Nat := 0xfeeaeee8feeaeee8
def s29_R : List Nat := [0, 1, 2, 3, 4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN true s29_R s29_T (0x3333333333333333,6,[0, 2, 3, 4]) := mkSlice (w:=0) s29_B s24_B s24_L (by decide +kernel)
theorem s29_S1 : SliceN true s29_R s29_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s29_B s10_B s10_L (by decide +kernel)
theorem s29_S2 : SliceN true s29_R s29_T (0xf0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s29_B s18_B s18_L (by decide +kernel)
theorem s29_S3 : SliceN true s29_R s29_T (0xf0f00000f0f,4,[0, 1, 3]) := mkSlice (w:=0) s29_B s11_B s11_L (by decide +kernel)
theorem s29_S4 : SliceN true s29_R s29_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s29_B s18_B s18_L (by decide +kernel)
theorem s29_S5 : SliceN true s29_R s29_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s29_B s27_B s27_L (by decide +kernel)
theorem s29_S6 : SliceN true s29_R s29_T (0x5555000055550000,4,[1, 2, 3]) := mkSlice (w:=16) s29_B s11_B s11_L (by decide +kernel)
def s29_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,6,[0,2,3,4])
  | 1 => (0x5555555555555555,5,[1,2,3,4])
  | 2 => (0xf0f0f0f0f0f0f0f,5,[0,1,3,4])
  | 3 => (0xf0f00000f0f,4,[0,1,3])
  | 4 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 5 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 6 => (0x5555000055550000,4,[1,2,3])
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 7, SliceN true s29_R s29_T (s29_zAt i) := by
  intro i hi; interval_cases i
  · exact s29_S0
  · exact s29_S1
  · exact s29_S2
  · exact s29_S3
  · exact s29_S4
  · exact s29_S5
  · exact s29_S6
noncomputable def s29_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (
  TL [(0,[]),(1,[]),(0,[(1,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]) (
  TL [(0,[(1,1,2)])])
noncomputable def s29_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s29_cT.get (0,[]) i
noncomputable def s29_cutAt (i : Nat) : CutV := mkCutF true s29_zAt (s29_cAt i)
noncomputable def s29_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s29_permAt : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | _ => []
noncomputable def s29_t : FTabs := ⟨9, s29_cutAt, [(3,8),(5,32),(17,131072),(28,0x10000000),(9,512),(6,64),(10,1024),(22,4194304),(21,2097152),(26,67108864),(13,8192),(19,524288)], 0, s29_kwAt, 2, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP true s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s29_st3 (_ : Nat) : List Nat := []
theorem s29_I3 : LevelNF true s29_T 3 0 s29_st3 := by intro j hj; omega
noncomputable def s29_stT4 : BTree (Nat × Nat) := 
  TL [(0xb00500300113c,0)]
noncomputable def s29_st4 (i : Nat) : List Nat := getW swAt (s29_stT4.get (0,0) i)
noncomputable def s29_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s29_h4 (i : Nat) : List Nat := s29_hT4.get [] i
noncomputable def s29_chk4 (j : Nat) : Bool := stOKF true s29_T s29_t 3 0 s29_st3 (s29_st4 j) (s29_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C4 : sp s29_chk4 1 0 := span_ok (by decide +kernel)
theorem s29_I4 : LevelNF true s29_T 4 1 s29_st4 := levelStepF s29_B s29_W s29_I3 s29_C4
noncomputable def s29_stT5 : BTree (Nat × Nat) := 
  TL [(0xe010003002001,11),(0x13d005003002001,11),(0x50030020010e9,11),(0x500300200113e,11)]
noncomputable def s29_st5 (i : Nat) : List Nat := getW swAt (s29_stT5.get (0,0) i)
noncomputable def s29_hT5 : BTree (List Nat) := 
  TL [[83894276],[0x7005001,10243079],[],[]]
noncomputable def s29_h5 (i : Nat) : List Nat := s29_hT5.get [] i
noncomputable def s29_chk5 (j : Nat) : Bool := stOKF true s29_T s29_t 4 1 s29_st4 (s29_st5 j) (s29_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C5 : sp s29_chk5 4 0 := span_ok (by decide +kernel)
theorem s29_I5 : LevelNF true s29_T 5 4 s29_st5 := levelStepF s29_B s29_W s29_I4 s29_C5
noncomputable def s29_stT6 : BTree (Nat × Nat) := 
  TL [(0x510c003002001,11),(0xe005003002001,11)]
noncomputable def s29_st6 (i : Nat) : List Nat := getW swAt (s29_stT6.get (0,0) i)
noncomputable def s29_hT6 : BTree (List Nat) := 
  TL [[0x1001005004002003,32774,0x271673009c51ca,10250956],[0x1002005006009004,1,0x271260809c5181,0x271ee0c09c5983]]
noncomputable def s29_h6 (i : Nat) : List Nat := s29_hT6.get [] i
noncomputable def s29_chk6 (j : Nat) : Bool := stOKF true s29_T s29_t 5 4 s29_st5 (s29_st6 j) (s29_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C6 : sp s29_chk6 2 0 := span_ok (by decide +kernel)
theorem s29_I6 : LevelNF true s29_T 6 2 s29_st6 := levelStepF s29_B s29_W s29_I5 s29_C6
noncomputable def s29_stT7 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s29_st7 (i : Nat) : List Nat := getW swAt (s29_stT7.get (0,0) i)
noncomputable def s29_hT7 : BTree (List Nat) := 
  TL [[0x1006005004002001,7,0x271450809c4941,10246471]]
noncomputable def s29_h7 (i : Nat) : List Nat := s29_hT7.get [] i
noncomputable def s29_chk7 (j : Nat) : Bool := stOKF true s29_T s29_t 6 2 s29_st6 (s29_st7 j) (s29_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s29_C7 : sp s29_chk7 1 0 := span_ok (by decide +kernel)
theorem s29_I7 : LevelNF true s29_T 7 1 s29_st7 := levelStepF s29_B s29_W s29_I6 s29_C7
theorem s29_L : LowN true s29_R s29_T 8 := lowSearchF s29_B s29_I7 (by omega) (by decide +kernel)

def s30_T : Nat := 0xfeeaece8feeaece8
def s30_R : List Nat := [0, 1, 2, 3, 4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_S0 : SliceN true s30_R s30_T (0x5555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s30_B s10_B s10_L (by decide +kernel)
theorem s30_S1 : SliceN true s30_R s30_T (0x3333333333333333,5,[0, 2, 4, 3]) := mkSlice (w:=0) s30_B s10_B s10_L (by decide +kernel)
theorem s30_S2 : SliceN true s30_R s30_T (0x3300330033003300,4,[0, 2, 4]) := mkSlice (w:=8) s30_B s11_B s11_L (by decide +kernel)
theorem s30_S3 : SliceN true s30_R s30_T (0x5555000055550000,4,[1, 2, 3]) := mkSlice (w:=16) s30_B s11_B s11_L (by decide +kernel)
theorem s30_S4 : SliceN true s30_R s30_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3, 4]) := mkSlice (w:=0) s30_B s2_B s2_L (by decide +kernel)
theorem s30_S5 : SliceN true s30_R s30_T (0xff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s30_B s18_B s18_L (by decide +kernel)
theorem s30_S6 : SliceN true s30_R s30_T (0xffff0000ffff,5,[1, 0, 2, 3]) := mkSlice (w:=0) s30_B s18_B s18_L (by decide +kernel)
theorem s30_S7 : SliceN true s30_R s30_T (0xff000000ff,4,[0, 1, 2]) := mkSlice (w:=0) s30_B s11_B s11_L (by decide +kernel)
def s30_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,5,[1,2,3,4])
  | 1 => (0x3333333333333333,5,[0,2,4,3])
  | 2 => (0x3300330033003300,4,[0,2,4])
  | 3 => (0x5555000055550000,4,[1,2,3])
  | 4 => (0xf0f0f0f0f0f0f0f,4,[0,1,3,4])
  | 5 => (0xff00ff00ff00ff,5,[0,1,2,4])
  | 6 => (0xffff0000ffff,5,[1,0,2,3])
  | 7 => (0xff000000ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s30_Y : ∀ i < 8, SliceN true s30_R s30_T (s30_zAt i) := by
  intro i hi; interval_cases i
  · exact s30_S0
  · exact s30_S1
  · exact s30_S2
  · exact s30_S3
  · exact s30_S4
  · exact s30_S5
  · exact s30_S6
  · exact s30_S7
noncomputable def s30_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
noncomputable def s30_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s30_cT.get (0,[]) i
noncomputable def s30_cutAt (i : Nat) : CutV := mkCutF true s30_zAt (s30_cAt i)
noncomputable def s30_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s30_permAt : Nat → List Nat
  | 0 => []
  | 1 => [0,3]
  | _ => []
noncomputable def s30_t : FTabs := ⟨8, s30_cutAt, [(3,8),(5,32),(10,1024),(6,64),(17,131072),(28,0x10000000),(13,8192),(22,4194304),(25,33554432),(26,67108864),(19,524288),(11,2048),(21,2097152),(14,16384),(7,128)], 0, s30_kwAt, 2, s30_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s30_W : FTabsP true s30_R s30_T s30_t :=
  ⟨cutsGoodF s30_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s30_T (s30_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s30_T (s30_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s30_st3 (_ : Nat) : List Nat := []
theorem s30_I3 : LevelNF true s30_T 3 0 s30_st3 := by intro j hj; omega
noncomputable def s30_stT4 : BTree (Nat × Nat) := 
  TL [(0xb00500c10c013,0),(0xb00300200113f,0)]
noncomputable def s30_st4 (i : Nat) : List Nat := getW swAt (s30_stT4.get (0,0) i)
noncomputable def s30_hT4 : BTree (List Nat) := 
  TL [[],[]]
noncomputable def s30_h4 (i : Nat) : List Nat := s30_hT4.get [] i
noncomputable def s30_chk4 (j : Nat) : Bool := stOKF true s30_T s30_t 3 0 s30_st3 (s30_st4 j) (s30_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C4 : sp s30_chk4 2 0 := span_ok (by decide +kernel)
theorem s30_I4 : LevelNF true s30_T 4 2 s30_st4 := levelStepF s30_B s30_W s30_I3 s30_C4
noncomputable def s30_stT5 : BTree (Nat × Nat) := TN (
  TL [(0x500c003013001,11),(0x5011003002001,11),(0x5003002001140,11),(0x500c10c002001,11),(0x510c0020010b2,11),(0x500300200110b,11),(0x10c0030020010d7,5),(0x10c10d003002001,5)]) (
  TL [(0x5003002141001,11),(0x30020011420b2,11)])
noncomputable def s30_st5 (i : Nat) : List Nat := getW swAt (s30_stT5.get (0,0) i)
noncomputable def s30_hT5 : BTree (List Nat) := TN (
  TL [[4099,10242561],[0x4007003006],[],[1,10242560],[],[16391],[7,10249219],[4]]) (
  TL [[16391],[]])
noncomputable def s30_h5 (i : Nat) : List Nat := s30_hT5.get [] i
noncomputable def s30_chk5 (j : Nat) : Bool := stOKF true s30_T s30_t 4 2 s30_st4 (s30_st5 j) (s30_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C5 : sp s30_chk5 10 0 := span_ok (by decide +kernel)
theorem s30_I5 : LevelNF true s30_T 5 10 s30_st5 := levelStepF s30_B s30_W s30_I4 s30_C5
noncomputable def s30_stT6 : BTree (Nat × Nat) := 
  TL [(0x5003013002001,11),(0x510c003002001,11),(0x50030020010b2,11),(0x3d005003002001,0),(0x50030020010d7,0)]
noncomputable def s30_st6 (i : Nat) : List Nat := getW swAt (s30_stT6.get (0,0) i)
noncomputable def s30_hT6 : BTree (List Nat) := 
  TL [[0x5004003002001,0x271271809c51c2,0x271ab2409c59c9],[0x1006002005004001,28675,0x271e61409c51c0,0x271661809c8b85,0x272ae2009c9b86,10270861],[0x1004001003002005,7,0x272261809cc9c0,10279815],[50339844],[0x8007003004002,0x2738d1409ca945]]
noncomputable def s30_h6 (i : Nat) : List Nat := s30_hT6.get [] i
noncomputable def s30_chk6 (j : Nat) : Bool := stOKF true s30_T s30_t 5 10 s30_st5 (s30_st6 j) (s30_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C6 : sp s30_chk6 5 0 := span_ok (by decide +kernel)
theorem s30_I6 : LevelNF true s30_T 6 5 s30_st6 := levelStepF s30_B s30_W s30_I5 s30_C6
noncomputable def s30_stT7 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,0)]
noncomputable def s30_st7 (i : Nat) : List Nat := getW swAt (s30_stT7.get (0,0) i)
noncomputable def s30_hT7 : BTree (List Nat) := 
  TL [[0x1004006003002001,7,0x271650409c4940,0x272060809c7341,0x271851009c9382,0x271e61809c6b44,10259334]]
noncomputable def s30_h7 (i : Nat) : List Nat := s30_hT7.get [] i
noncomputable def s30_chk7 (j : Nat) : Bool := stOKF true s30_T s30_t 6 5 s30_st6 (s30_st7 j) (s30_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s30_C7 : sp s30_chk7 1 0 := span_ok (by decide +kernel)
theorem s30_I7 : LevelNF true s30_T 7 1 s30_st7 := levelStepF s30_B s30_W s30_I6 s30_C7
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchF s30_B s30_I7 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfeeaece8fae8a880
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,3,35)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x3333333333333333,8,[0, 2, 4, 3, 5]) := mkSlice (w:=0) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0xff00ff00ff00ff,10,[0, 1, 2, 4, 5]) := mkSlice (w:=0) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,7,[0, 1, 4, 3, 5]) := mkSlice (w:=4) s0_B s21_B s21_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,9,[0, 1, 3, 5, 4]) := mkSlice (w:=0) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0xf000f000f000f0,5,[0, 1, 4, 5]) := mkSlice (w:=4) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xaaaaaaaaaaaaaaaa,8,[1, 2, 4, 3, 5]) := mkSlice (w:=1) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0xaa00aa00aa00aa,7,[1, 2, 4, 5]) := mkSlice (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xf0f00000f0f0,5,[0, 1, 5, 3]) := mkSlice (w:=4) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0xc0c0c0c0c0c0c0c,5,[0, 3, 5, 4]) := mkSlice (w:=2) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0x5555555555555555,6,[1, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0xaaaa0000aaaa,5,[1, 2, 3, 5]) := mkSlice (w:=1) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0x2222222222222222,5,[2, 4, 3, 5]) := mkSlice (w:=1) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0xf0f00000f0f0000,6,[0, 1, 3, 5]) := mkSlice (w:=16) s0_B s24_B s24_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0x5555000055550000,5,[2, 1, 3, 5]) := mkSlice (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0x33333333,7,[0, 2, 3, 4]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,7,[1, 0, 2, 4, 5]) := mkSlice (w:=8) s0_B s26_B s26_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xffff0000ffff,9,[0, 1, 5, 2, 3]) := mkSlice (w:=0) s0_B s28_B s28_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xffff0000ffff0000,8,[0, 2, 1, 3, 5]) := mkSlice (w:=16) s0_B s29_B s29_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0xcccccccccccccccc,7,[0, 2, 5, 3, 4]) := mkSlice (w:=2) s0_B s21_B s21_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (0xa0a0a0a0a0a0a0a,5,[1, 4, 3, 5]) := mkSlice (w:=1) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (0xaa000000aa,4,[1, 2, 5]) := mkSlice (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0x3030303030303030,5,[0, 3, 4, 5]) := mkSlice (w:=4) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (0x3333000033330000,5,[0, 2, 3, 5]) := mkSlice (w:=16) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (0x30303030,4,[0, 3, 4]) := mkSlice (w:=4) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s30_B s30_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (0xaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) s0_B s16_B s16_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (0xffffffff,10,[0, 2, 4, 1, 3]) := mkSlice (w:=0) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (0xffff00000000,5,[1, 0, 2, 3]) := mkSlice (w:=32) s0_B s18_B s18_L (by decide +kernel)
theorem s0_S30 : SliceN true s0_R s0_T (0xffff000000000000,5,[0, 1, 2, 3]) := mkSlice (w:=48) s0_B s27_B s27_L (by decide +kernel)
theorem s0_S31 : SliceN true s0_R s0_T (0xff00ff0000000000,5,[1, 0, 2, 4]) := mkSlice (w:=40) s0_B s27_B s27_L (by decide +kernel)
theorem s0_S32 : SliceN true s0_R s0_T (0xc0c00000c0c,4,[0, 3, 5]) := mkSlice (w:=2) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S33 : SliceN true s0_R s0_T (0x22002200220022,4,[2, 4, 5]) := mkSlice (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S34 : SliceN true s0_R s0_T (0x22222222,4,[2, 3, 4]) := mkSlice (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S35 : SliceN true s0_R s0_T (0xf000f0,4,[0, 1, 4]) := mkSlice (w:=4) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S36 : SliceN true s0_R s0_T (0xff000000ff,7,[0, 1, 2, 5]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S37 : SliceN true s0_R s0_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S38 : SliceN true s0_R s0_T (0xcc00cc00cc00cc,5,[0, 2, 4, 5]) := mkSlice (w:=2) s0_B s13_B s13_L (by decide +kernel)
theorem s0_S39 : SliceN true s0_R s0_T (0xa000a000a000a,4,[1, 4, 5]) := mkSlice (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S40 : SliceN true s0_R s0_T (0xa0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S41 : SliceN true s0_R s0_T (0xcc000000cc,4,[0, 2, 5]) := mkSlice (w:=2) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S42 : SliceN true s0_R s0_T (0xcc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S43 : SliceN true s0_R s0_T (0x3333333300000000,5,[0, 2, 4, 3]) := mkSlice (w:=32) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S44 : SliceN true s0_R s0_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S45 : SliceN true s0_R s0_T (0x4444444444444444,4,[2, 5, 3, 4]) := mkSlice (w:=2) s0_B s2_B s2_L (by decide +kernel)
theorem s0_S46 : SliceN true s0_R s0_T (0x33003300,4,[0, 2, 4]) := mkSlice (w:=8) s0_B s11_B s11_L (by decide +kernel)
theorem s0_S47 : SliceN true s0_R s0_T (0x5050505050505050,4,[1, 4, 3, 5]) := mkSlice (w:=4) s0_B s2_B s2_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,8,[0,2,4,3,5])
  | 1 => (0xff00ff00ff00ff,10,[0,1,2,4,5])
  | 2 => (0xf0f0f0f0f0f0f0f0,7,[0,1,4,3,5])
  | 3 => (0xf0f0f0f0f0f0f0f,9,[0,1,3,5,4])
  | 4 => (0xf000f000f000f0,5,[0,1,4,5])
  | 5 => (0xaaaaaaaaaaaaaaaa,8,[1,2,4,3,5])
  | 6 => (0xaa00aa00aa00aa,7,[1,2,4,5])
  | 7 => (0xf0f00000f0f0,5,[0,1,5,3])
  | 8 => (0xc0c0c0c0c0c0c0c,5,[0,3,5,4])
  | 9 => (0x5555555555555555,6,[1,2,3,4,5])
  | 10 => (0xaaaa0000aaaa,5,[1,2,3,5])
  | 11 => (0x5555555500000000,5,[1,2,3,4])
  | 12 => (0x2222222222222222,5,[2,4,3,5])
  | 13 => (0xf0f00000f0f0000,6,[0,1,3,5])
  | 14 => (0x5555000055550000,5,[2,1,3,5])
  | 15 => (0x33333333,7,[0,2,3,4])
  | 16 => (0xff00ff00ff00ff00,7,[1,0,2,4,5])
  | 17 => (0xffff0000ffff,9,[0,1,5,2,3])
  | 18 => (0xf0000000f0,4,[0,1,5])
  | 19 => (0xffff0000ffff0000,8,[0,2,1,3,5])
  | 20 => (0xcccccccccccccccc,7,[0,2,5,3,4])
  | 21 => (0xa0a0a0a0a0a0a0a,5,[1,4,3,5])
  | 22 => (0xaa000000aa,4,[1,2,5])
  | 23 => (0x3030303030303030,5,[0,3,4,5])
  | 24 => (0x3333000033330000,5,[0,2,3,5])
  | 25 => (0x30303030,4,[0,3,4])
  | 26 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 27 => (0xaaaaaaaa,7,[1,2,3,4])
  | 28 => (0xffffffff,10,[0,2,4,1,3])
  | 29 => (0xffff00000000,5,[1,0,2,3])
  | 30 => (0xffff000000000000,5,[0,1,2,3])
  | 31 => (0xff00ff0000000000,5,[1,0,2,4])
  | 32 => (0xc0c00000c0c,4,[0,3,5])
  | 33 => (0x22002200220022,4,[2,4,5])
  | 34 => (0x22222222,4,[2,3,4])
  | 35 => (0xf000f0,4,[0,1,4])
  | 36 => (0xff000000ff,7,[0,1,2,5])
  | 37 => (0x5555000000000000,4,[1,2,3])
  | 38 => (0xcc00cc00cc00cc,5,[0,2,4,5])
  | 39 => (0xa000a000a000a,4,[1,4,5])
  | 40 => (0xa0a0a0a,4,[1,3,4])
  | 41 => (0xcc000000cc,4,[0,2,5])
  | 42 => (0xcc00cc,4,[0,2,4])
  | 43 => (0x3333333300000000,5,[0,2,4,3])
  | 44 => (0xaaaa,4,[1,2,3])
  | 45 => (0x4444444444444444,4,[2,5,3,4])
  | 46 => (0x33003300,4,[0,2,4])
  | 47 => (0x5050505050505050,4,[1,4,3,5])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 48, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
  · exact s0_S1
  · exact s0_S2
  · exact s0_S3
  · exact s0_S4
  · exact s0_S5
  · exact s0_S6
  · exact s0_S7
  · exact s0_S8
  · exact s0_S9
  · exact s0_S10
  · exact s0_S11
  · exact s0_S12
  · exact s0_S13
  · exact s0_S14
  · exact s0_S15
  · exact s0_S16
  · exact s0_S17
  · exact s0_S18
  · exact s0_S19
  · exact s0_S20
  · exact s0_S21
  · exact s0_S22
  · exact s0_S23
  · exact s0_S24
  · exact s0_S25
  · exact s0_S26
  · exact s0_S27
  · exact s0_S28
  · exact s0_S29
  · exact s0_S30
  · exact s0_S31
  · exact s0_S32
  · exact s0_S33
  · exact s0_S34
  · exact s0_S35
  · exact s0_S36
  · exact s0_S37
  · exact s0_S38
  · exact s0_S39
  · exact s0_S40
  · exact s0_S41
  · exact s0_S42
  · exact s0_S43
  · exact s0_S44
  · exact s0_S45
  · exact s0_S46
  · exact s0_S47
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[(2,0,1)]),(2,[]),(3,[(0,0,1)]),(4,[]),(5,[(1,0,1)]),(6,[(1,0,1)]),(7,[])]) (
  TL [(39,[]),(40,[]),(41,[]),(42,[]),(28,[(2,0,1),(1,5,3)]),(1,[(2,0,2)]),(17,[(2,0,3)]),(28,[(2,0,1)])])) (TN (
  TL [(3,[(1,0,1)]),(27,[]),(28,[]),(3,[(1,0,1),(2,5,3)]),(29,[]),(30,[]),(31,[]),(17,[(1,0,1),(2,5,2)])]) (
  TL [(28,[(1,1,3)]),(28,[(1,1,3),(3,2,5)]),(1,[(2,1,2)]),(17,[(2,1,3)]),(1,[(1,1,3)]),(1,[(1,1,3),(0,0,5),(1,6,2)]),(47,[]),(1,[(1,1,3),(0,5,0)])]))) (TN (TN (
  TL [(16,[]),(17,[]),(18,[]),(1,[(0,0,1)]),(19,[]),(5,[]),(20,[]),(21,[])]) (
  TL [(1,[(2,0,3),(1,5,2)]),(1,[(2,0,3)]),(45,[]),(28,[(1,1,3),(2,0,2),(3,6,5)]),(1,[(1,1,2),(2,0,3)]),(26,[(1,1,2)]),(17,[(1,1,3)]),(28,[(2,0,2),(1,1,3)])])) (TN (
  TL [(34,[]),(35,[]),(28,[(2,0,3),(1,5,1)]),(17,[(2,0,1)]),(28,[(2,0,3)]),(1,[(1,2,3),(2,0,1)]),(3,[(3,0,1)]),(17,[(3,0,1)])]) (
  TL [(1,[(1,2,3),(0,5,0)]),(27,[(1,1,3)]),(3,[(0,0,4)]),(1,[(1,2,3),(2,5,1)]),(28,[(1,1,2),(2,5,3)])])))) (TN (TN (TN (
  TL [(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[])]) (
  TL [(1,[(1,1,3),(2,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[]),(43,[]),(27,[(1,0,1)]),(44,[]),(1,[(2,0,3),(1,5,1)]),(28,[(2,0,2),(1,5,3)])])) (TN (
  TL [(32,[]),(5,[(1,1,2)]),(6,[(1,1,2)]),(28,[(1,1,2)]),(19,[(1,0,2)]),(17,[(1,0,1)]),(3,[(2,0,1)]),(33,[])]) (
  TL [(0,[(0,0,2)]),(28,[(1,2,3)]),(1,[(1,1,3),(2,5,2)]),(28,[(1,2,3),(2,5,1)]),(1,[(2,1,3),(3,5,0)]),(1,[(2,1,3),(1,5,2)]),(1,[(2,1,3)]),(1,[(1,2,3)])]))) (TN (TN (
  TL [(6,[]),(17,[(0,0,1)]),(22,[]),(23,[]),(24,[]),(1,[(1,2,3),(0,0,1)]),(25,[]),(26,[])]) (
  TL [(46,[]),(1,[(2,0,3),(2,1,2)]),(28,[(2,0,2)]),(1,[(1,1,2),(0,0,5)]),(13,[(3,0,1)]),(17,[(1,1,3),(0,5,0)]),(28,[(1,1,3),(0,0,5)]),(1,[(1,1,2)])])) (
  TL [(3,[]),(17,[(1,0,3)]),(5,[(1,0,2)]),(36,[]),(6,[(1,0,2)]),(37,[]),(27,[(1,0,3)]),(38,[])])))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
def s0_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s0_t : FTabs := ⟨117, s0_cutAt, [(7,128),(11,2048),(19,524288),(35,0x800000000),(13,8192),(22,4194304),(21,2097152),(37,0x2000000000),(25,33554432),(28,0x10000000),(38,0x4000000000),(42,0x40000000000),(49,0x2000000000000),(60,0x1000000000000000),(30,0x40000000),(46,0x400000000000),(54,0x40000000000000),(58,0x400000000000000),(15,32768),(27,0x8000000),(51,0x8000000000000),(53,0x20000000000000)], 0, s0_kwAt, 1, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s0_st7 (_ : Nat) : List Nat := []
theorem s0_I7 : LevelNF true s0_T 7 0 s0_st7 := by intro j hj; omega
noncomputable def s0_stT8 : BTree (Nat × Nat) := TN (TN (
  TL [(0x38003002001020,0x14300b005),(0x50030a8001006,1323019),(0x50030ab001006,1323019),(0x5003002001144,1323019),(0x5003002030006,1323019),(0x5003002001145,233483),(0x5003146002001,1323019),(0x108003002001020,0x14300b005)]) (
  TL [(0x514c003002001,1323019),(0x500300200114d,1323019),(0xc14e003002001,0x14300b005),(0x514e003002001,1323019),(0x514f003002001,1323019),(0xc150003002001,0x14300b005),(0x5150003002001,1323019),(0x5003002001151,1323019)])) (TN (
  TL [(0x1470030020010d5,0x14300b005),(0x5003148002001,1323019),(0x5003002149001,1323019),(0x50030020300bb,1323019),(0x514a003002001,1323019),(0x514b003002001,1323019),(0x30a8002001020,0x14300b005),(0x30ab002001055,0x14300b005)]) (
  TL [(0xc003002001027,0x14315200b005),(0x30020011530af,0x14300b005),(0x154003002001074,0x14300b005),(0x5003002001075,1323019)]))
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
noncomputable def s0_hT8 : BTree (List Nat) := TN (TN (
  TL [[0x100c00700a006008,0x100900100e00b003,0xf00d005004],[0x101700f00c00900a,98307],[0x1b00c00900b00a],[0x100200300101c00f,0x1f00c010011],[0x100300f00c01c00a,36878],[0x102601b00b01f009,0x100600c018022025,159757],[0x101b01c00b00f009,0x2b00c01f011029],[0x101300900d00a008,0x100700600500300c,57355]]) (
  TL [[0x101300e00f009008,0x101001100200101c,253964],[0x101c00f00d00800e,0x101000c002011003,126995],[0x100100d003006008,0x101000500e007004,0x4d03104c],[0x100d00700e008006,0x4d031029],[0x100600e00800d009,0x3001300c001],[0x101300400100e008,0x1010006003005053,0x5404e04c],[0x100100400e00800b,0x101102901d01b013,0x1000c002],[0x100100a00b008009,0x100c010006011002,110611]])) (TN (
  TL [[0x101b00900300b00a,0x100800500d00e00c,0x600200f001],[0x100301c00f00900d,0x3001f00c008004],[0x101b01801c00b00f,0x1f00c010011],[0x100c01800a00b01c,0x100e00302901b00f,31],[0x100f00e00d008009,0x101f03b03d01300b,258110],[0x100b00300e00800d,0x1010009011002001,0x1f01300c],[0x101800d00900800a,0x100b00e00600c041,0x7005003],[0x100b01b00300a009,0x100401800600800c,5]]) (
  TL [[0x100e05d006003008,61534],[0x1006009053003008,0x100b00a01f013005,0x2600e00f05d],[0x100c00e06600a009,0x101b00d00501c008,0x1a00b067],[0x100300f00c00900a,0x101700e002011001,28]]))
noncomputable def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 0 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C8 : sp s0_chk8 28 0 := span_ok (by decide +kernel)
theorem s0_I8 : LevelNF true s0_T 8 28 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stT9 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x5038003002001,1323019),(0x3002001006055,0x14300b005),(0x3002001006020,0x14300b005),(0x5003002001006,0x14303900b),(0x5003002001140,1323019),(0x5003002001145,11),(0x5003013002001,0x14303900b),(0x1080030020010d5,0x14300b005)]) (
  TL [(0x5147003002001,1323019),(0xc003002001020,0x14300b005),(0x3002001047020,0x14300b005),(0xc003002001027,0x14300b005),(0x5003002001027,1323019),(0xc003002001153,0x14300b005),(0xc0030020010af,0x14300b005),(0x50030020010d3,1323019)])) (
  TL [(0x500300200110b,1323019),(0x510c003002001,0x14303d00b),(0x10c00300200108c,0x14300b005),(0x5003002001125,323),(0x30a8002001055,0x14300b005),(0x50030a8002001,1323019),(0x3002096001055,0x14300b005),(0x5003002001055,0x14315700b)])) (TN (TN (
  TL [(0x5108003002001,1323019),(0x5003002001095,1323019),(0x50030020010d5,0x14315500b),(0x30020010d5055,0x14300b005),(0x30020010d5020,0x14300b005),(0x50030020010d5,0x14303900b),(0x5156003002001,1323019),(0x50030020010bb,0x14303900b)]) (
  TL [(0x5003002001074,1323019),(0x500300200115b,1323019),(0x500300200115c,1323019),(0x515d003002001,1323019),(0x5003002001030,1323019),(0x500300200115e,1323019)])) (
  TL [(0x3002001055020,0x14300b005),(0x5003002001055,0x14303d00b),(0x300200105508c,0x14300b005),(0x500c003002001,0x14315800b),(0x5003002001047,0x14315800b),(0x5003002001159,1323019),(0x500300200115a,1323019),(0x50030ab002001,1323019)]))
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := TN (TN (TN (
  TL [[0x1005010004001003,0x1011002007008006,0x1300e012,10242628],[0x100600c00700400a,0x100101700300f019,0xd01600800e,10244610],[0x100b01900c00700a,0x101200100600e00f,0xd01600401c017,0x271272409c5a02,0x3405c000e812],[0x100301e01c00400f,0x101601f01200e001,0xc010007017,0x271a42c09c6405],[0x1008006016005003,0x1019007017001009,0xe00201100401c,0x4071400093c4,0x4234000083c5,0x440500009812],[0x1019017016007010,0x28024006020,10252621],[0x102901c00f00b009,0x101f00300602b01b,0x800500400102a,0x271e440000700f,0x4cb440016111,0x2006c09c7311,92635],[0x101f00c00a00d009,0x29001006004017]]) (
  TL [[0x100800500b00e003,0x100104e01b01f01c,0x32015004002051,10259008],[0x100601d00700800e,0x100100904d029055,0xa053010056003,0x273f00c09cf3c3,0x18060002b817,180824],[0x101301d00d00800e,0x105900105a00900a,0x700601004c005,0x1602c09d0200,0x18730000940b,0x6093c00113cc,100369],[0x1008004005006003,0x101f05305c017009,0x5e00e04d00705f,0x1eb5c09d0945,0x2606400062d8,102426],[0x105c00a006007004,0x104d05e01700c00f,0x2001000e012003,126996],[0x1008007005006003,0x100e00400d00904d,0x2200b017,10293975],[0x101300500e008003,0x1004001009062017,0x1f00f012,10294153],[0x101000d003001009,0x101201100200400a,0xf02900c00e]])) (
  TL [[0x100100700300d009,0x1011019022016006,0x1f02001000e012],[0x100f00d00e009008,0x103a01303d03b00b,0x3c00300400101f,0x2005409ca914,0xa25c0013015,129755],[0x100301f00e00800d,0x101200100400b030,77840,10269699],[0x101600301500700e,0x22006019],[0x1008005009018003,0x100100c00a01c00f,0x1f00e006],[0x101f018009003017,0x1041040004029001,0xe012011002042,0x272e91009c5080,0x40b3800080ce,0x8804c0021812,141332],[0x100500a00d018003,0x101c01f00f00c008,0x41006017],[0x100c00500e008003,0x101200f01800a013,0x1f01c004006]])) (TN (TN (
  TL [[0x100900800500d003,0x101f03000402f001,0x11002016017031,0x2434009c8244,0x2034400072d0,0x2604800102d1,0x660500019013],[0x1017008005006003,0x100400c00900f00a,0x2001200e002011,0xe92000083c5,64339],[0x102900a00f00900d,0x100201201700e00c,65584],[0x100f00c00700900a,0x1004001003019006,0x1600e00801700d],[0x100b01900c00700a,0x100901200100e00f,0x2900d017016006,0x272072409c89c3,106519],[0x103600301c00900f,0x100500402102901f,0x2001026017008,0x2036c09c9405,25307],[0x1005010006001003,0x1002016007004008,0x1300e012011],[0x101b01800f01c00b,0x100402102b00301f,0x2a00100e008005,0x272842c09c9c05,32987]]) (
  TL [[0x103b01700c00e00a,0x103d00f03f015068,0x12002003004001,0x2001409d1942,0xd292c0010005],[0x101c00500900e003,0x106b004001006008,0x3206c01f],[0x101000e00d00100a,0x101100200300400c,0x1506d012],[0x100800500100300e,0x400206e010],[0x102900c00300e00a,0x102b02a00f015071,0x12002004017001,0x400140008005,0x2728f1809c68c6,0xe6040003900e],[0x1001015017003009,0x100e01100200601f,0x75074040020010,0x8804c09d23c0]])) (
  TL [[0x100c00e00700800a,0x1016004003006019,0x1201d01c,0x272e72009cc1c2],[0x101c00f00900e008,0x100103e013003049,0x400600a010026,0xa25c09ccc05,0x18b6c000f8db],[0x101f00f00d00800e,0x100a00304a00101c,0x1700c005004006,0x2606809cd200],[0x100d00700e008006,0x102900900104d003,0x502603100b004,0x273845009cd894,32987],[0x100603000e00800d,0x102202600100b007,0x10013005003004,0x62b6c09cec05],[0x100e00600700d009,0x1019022016001015,0x20010011003004],[0x100800500600300e,0x101c007004019016,31],[0x100101700e00900b,0x100404e01204401b,0x10006011002003,0x273090809c5880,0x9e03c00102ce,163857]]))
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 28 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_0 : sp s0_chk9 32 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C9_1 : sp s0_chk9 14 32 := span_ok (by decide +kernel)
private theorem s0_C9 : sp s0_chk9 46 0 := (range_split s0_C9_0 s0_C9_1)
theorem s0_I9 : LevelNF true s0_T 9 46 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stT10 : BTree (Nat × Nat) := TN (
  TL [(0x5003002001006,1323019),(0x5003013002001,1323019),(0x50030020010d5,1323019),(0x50030020010bb,1323019),(0x510c003002001,1323019),(0x5003002001055,1323019),(0xb005003002001,1323352),(0x5003002001020,1323019)]) (
  TL [(0x500c003002001,1323019),(0x5003002001047,1323019),(0xb005003002001,1323069),(0x500300200108c,1323019),(0xb005003002001,1323065)])
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := TN (
  TL [[0x1016014010004001,0x1201500201a,0x271491c09c49c2,0x271854009c5a49],[0x1019010007001016,0x1004006022002017,0x21020023015012,0x271cc3809c6acb,0x5cd4009c7950],[0x1017010016002001,0x101200403503402f,139285,0x272270809c8142,0x272651009c92c2,0x272a92409ca247,10269008],[0x1019007016010001,0x38037012015004,0x273054009cb9c2],[0x1019003007004016,0x100203903a001022,0x20010015012,0x273452409ccb87,0x2738c4009cda49],[0x1019046016004003,0x1002001022048047,0x10015012,0x273c70409ce941,0x273ed0409c92c1,0x271411809d0144,0x274292409ca246,0x274693409d114d],[0x101901501200700e,0x1004001022006016,0x20010002,0x274a91809d2146,0x274ee3409d3389],[0x101905201201500e,0x100400105b022016,0x20010002,0x275270809d41c1,0x272a91809c5846,0x275452c09d0a47,10312267]]) (
  TL [[0x1060010004001003,0x1016057061055017,131093,0x275a20809d6042,0x275cd0809c9282,0x275491009d2144,10320464],[0x1063003010004001,0x101201503901605a,100,0x274a52409d83c0,10312265],[0x101001501200100e,0x101603c06a017065,0x20002004,0x274490409cd141,0x2764e3409d8884],[0x106f00e012010001,0x3c004016,0x276870809d9bc0,0x274691c09cd947],[0x101e015003012004,0x100200101602c070,131088,0x271e50009c6040,0x2730d0009cb240,0x276ce2409da884]])
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 46 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C10 : sp s0_chk10 13 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 13 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
noncomputable def s0_stT11 : BTree (Nat × Nat) := 
  TL [(0xb005003002001,323)]
noncomputable def s0_st11 (i : Nat) : List Nat := getW swAt (s0_stT11.get (0,0) i)
noncomputable def s0_hT11 : BTree (List Nat) := 
  TL [[0x3901204b023002,0x271450009c4840,0x2718d0009c5a40,0x271c90409c6941,0x272090c09c7943,0x272491409c8945,0x272891c09c9947,10266954]]
noncomputable def s0_h11 (i : Nat) : List Nat := s0_hT11.get [] i
noncomputable def s0_chk11 (j : Nat) : Bool := stOKF true s0_T s0_t 10 13 s0_st10 (s0_st11 j) (s0_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem s0_C11 : sp s0_chk11 1 0 := span_ok (by decide +kernel)
theorem s0_I11 : LevelNF true s0_T 11 1 s0_st11 := levelStepF s0_B s0_W s0_I10 s0_C11
theorem s0_L : LowN true s0_R s0_T 12 := lowSearchF s0_B s0_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 12 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => Nat.testBit (4276808936 * 2 ^ 32 + 4209551488) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem no_not_below (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (hs : C.gates.length ≤ 12) (hasNot : ¬(∀ g ∈ C.gates, isNot g = false))
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) : False := by
  push Not at hasNot
  obtain ⟨g, hg, hop⟩ := hasNot
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
  obtain ⟨k, hk, run⟩ := physical true C legal (by simp) correct
  exact excludes (u:=true) (L:=12) stopL k (by omega) run

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 14]⟩], 18⟩

theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by
  simp [PEqualNP.MetaComplexity.Monotone2, wit]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem wit_eval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = target x := by
  unfold target; decide +kernel

theorem t2_main (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target s) :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  by_cases enough : 13 ≤ s
  · exact ⟨wit, wit_mono, enough, wit_eval⟩
  · obtain ⟨C, legal, size, computes⟩ := h
    by_cases hmono : ∀ g ∈ C.gates, isNot g = false
    · refine ⟨C, ?_, size, computes⟩
      intro g hg
      have hleg := legal g hg
      have hnm := hmono g hg
      refine ⟨?_, hleg.2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hleg ⊢
      rcases hleg.1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · simp [isNot, h1] at hnm
    · exact False.elim (no_not_below C legal (by have : C.gates.length ≤ s := size; omega) hmono computes)

end PEqualNP.Outside.L_meta_92435_aux

theorem PEqualNP.Outside.L_meta_92435 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808936 * 2 ^ 32 + 4209551488) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808936 * 2 ^ 32 + 4209551488) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92435_aux.t2_main
