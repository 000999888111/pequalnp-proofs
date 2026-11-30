import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79314__k11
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
def symOK (T : Nat) (l : List Nat) : Bool := l.all fun i => Nat.blt i 5 && Nat.beq (swapN i T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  induction l generalizing s with
  | nil =>
    simpa [show (permN [] : Nat → Nat) = id from rfl] using h
  | cons i l ih =>
    simp only [symOK,List.all_cons,Bool.and_eq_true,Nat.blt_eq] at hT
    obtain ⟨⟨hi,hs⟩,hl⟩ := hT
    have h' : Impossible u (W T) k ((s.map (swapN i)).map W).toFinset := by
      apply ih hl
      have : (s.map (swapN i)).map (permN l) = s.map (permN (i::l)) := by
        rw [List.map_map]
        rfl
      rw [this]
      exact h
    intro k' hk run
    have onto : Function.Surjective (sig i) := fun r => ⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
    have r2 := live_rename run (sig i) onto
    rw [←swap_ok i hi T,Nat.eq_of_beq_eq_true hs] at r2
    apply h' k' hk
    have : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
      ext v
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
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
  bif Nat.blt i 10000 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 20000 then (match t.seps[i-10000]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 30000 then (match t.kws[i-20000]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-30000]? with
    | some l => next.any (beqL (sortN ((kidN rest a b z ka kb).map (permN l))))
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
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
    rcases hk with hk | hk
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
      cases h1 : Nat.blt i 10000
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 20000
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-30000]? with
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
            cases hg : t.kws[i-20000]? with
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
          cases hg : t.seps[i-10000]? with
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

def sw0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def sw1 : Nat := 0xcccccccccccccccccccccccccccccccc
def sw2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def sw3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def sw4 : Nat := 0x7f007f007f007f007f007f007f007f00
def sw5 : Nat := 0x88888888888888888888888888888888
def sw6 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def sw7 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def sw8 : Nat := 0x80808080808080808080808080808080
def sw9 : Nat := 0x70707070707070707070707070707070
def sw10 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def sw11 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def sw12 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def sw13 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def sw14 : Nat := 0xff0cff0cff0cff0cff0cff0cff0cff0c
def sw15 : Nat := 0xf300f300f300f300f300f300f300f300
def sw16 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def sw17 : Nat := 0x22222222222222222222222222222222
def sw18 : Nat := 0x44444444444444444444444444444444
def sw19 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def sw20 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def sw21 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def sw22 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def sw23 : Nat := 0x33ff20a033ff20a033ff20a033ff20a0
def sw24 : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def sw25 : Nat := 0xffcca080ffcca080ffcca080ffcca080
def sw26 : Nat := 0xffccff80ffccff80ffccff80ffccff80
def sw27 : Nat := 0x33007f0033007f0033007f0033007f00
def sw28 : Nat := 0x5f5f4c005f5f4c005f5f4c005f5f4c00
def sw29 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def sw30 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def sw31 : Nat := 0xffffcc00ffffcc00ffffcc00ffffcc00
def sw32 : Nat := 0xffcc0000ffcc0000ffcc0000ffcc
def sw33 : Nat := 0xffffc800ffffc800ffffc800ffffc800
def sw34 : Nat := 0xffc80000ffc80000ffc80000ffc8
def sw35 : Nat := 0xfafac800fafac800fafac800fafac800
def sw36 : Nat := 0xfafa0000fafa0000fafa0000fafa
def sw37 : Nat := 0xfafaf8f0fafaf8f0fafaf8f0fafaf8f0
def sw38 : Nat := 0x505070f0505070f0505070f0505070f0
def sw39 : Nat := 0xffffa080ffffa080ffffa080ffffa080
def sw40 : Nat := 0xfaf80000faf80000faf80000faf8
def sw41 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def sw42 : Nat := 0xcc44cc44cc44cc44cc44cc44cc44cc44
def sw43 : Nat := 0x88808880888088808880888088808880
def sw44 : Nat := 0x77707770777077707770777077707770
def sw45 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def sw46 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def sw47 : Nat := 0xffccffccffccffccffccffccffccffcc
def sw48 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def sw49 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def sw50 : Nat := 0x33003300330033003300330033003300
def sw51 : Nat := 0xcccc8080cccc8080cccc8080cccc8080
def sw52 : Nat := 0x33332020333320203333202033332020
def sw53 : Nat := 0xff00a000ff00a000ff00a000ff00a000
def sw54 : Nat := 0xff00a000ff00a000ff00a000ff00a0
def sw55 : Nat := 0xeca0eca0eca0eca0eca0eca0eca0eca0
def sw56 : Nat := 0x5f4c5f4c5f4c5f4c5f4c5f4c5f4c5f4c
def sw57 : Nat := 0xb3a0b3a0b3a0b3a0b3a0b3a0b3a0b3a0
def sw58 : Nat := 0xc800c800c800c800c800c800c800c800
def sw59 : Nat := 0xffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8
def sw60 : Nat := 0xc800c800c800c800c800c800c800c8
def sw61 : Nat := 0x37003700370037003700370037003700
def sw62 : Nat := 0xfafafafafafafafafafafafafafafafa
def sw63 : Nat := 0x32fa32fa32fa32fa32fa32fa32fa32fa
def sw64 : Nat := 0xfac8fac8fac8fac8fac8fac8fac8fac8
def sw65 : Nat := 0xc8fac8fac8fac8fac8fac8fac8fac8fa
def sw66 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def sw67 : Nat := 0xdc50dc50dc50dc50dc50dc50dc50dc50
def sw68 : Nat := 0x50505050505050505050505050505050
def sw69 : Nat := 0xaf8caf8caf8caf8caf8caf8caf8caf8c
def sw70 : Nat := 0x73507350735073507350735073507350
def sw71 : Nat := 0xcae0cae0cae0cae0cae0cae0cae0cae
def sw72 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def sw73 : Nat := 0xaaaa8800aaaa8800aaaa8800aaaa8800
def sw74 : Nat := 0x55554400555544005555440055554400
def sw75 : Nat := 0xf0f0c000f0f0c000f0f0c000f0f0c000
def sw76 : Nat := 0xf0f0c000f0f0c000f0f0c000f0f0c00
def sw77 : Nat := 0xa080a080a080a080a080a080a080a080
def sw78 : Nat := 0xfaf8faf8faf8faf8faf8faf8faf8faf8
def sw79 : Nat := 0xa080a080a080a080a080a080a080a08
def sw80 : Nat := 0x50705070507050705070507050705070
def sw81 : Nat := 0x444c444c444c444c444c444c444c444c
def sw82 : Nat := 0x222a222a222a222a222a222a222a222a
def sw83 : Nat := 0x8080808080808080808080808080808
def sw84 : Nat := 0xff88ff88ff88ff88ff88ff88ff88ff88
def sw85 : Nat := 0x880088008800880088008800880088
def sw86 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def sw87 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def sw88 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def sw89 : Nat := 0xeeee0000eeee0000eeee0000eeee
def sw90 : Nat := 0x32323232323232323232323232323232
def sw91 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def sw92 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa
def sw93 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def sw94 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def sw95 : Nat := 0xffff5500ffff5500ffff5500ffff5500
def sw96 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def sw97 : Nat := 0xffff3030ffff3030ffff3030ffff3030
def sw98 : Nat := 0x55445544554455445544554455445544
def sw99 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def sw100 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def sw101 : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def sw102 : Nat := 0xfffff000fffff000fffff000fffff000
def sw103 : Nat := 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def sw104 : Nat := 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def sw105 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def sw106 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def sw107 : Nat := 0x55005500550055005500550055005500
def sw108 : Nat := 0x30303030303030303030303030303030
def sw109 : Nat := 0xf000f000f000f000f000f000f000f000
def sw110 : Nat := 0xf000f000f000f000f000f000f000f0
def sw111 : Nat := 0xf000f000f000f000f000f000f000f00
def sw112 : Nat := 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
def sw113 : Nat := 0xfffafffafffafffafffafffafffafffa
def sw114 : Nat := 0xc000c000c000c000c000c000c000c
def sw115 : Nat := 0x55505550555055505550555055505550
def sw116 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def sw117 : Nat := 0xcccc0000cccc0000cccc0000cccc
def sw118 : Nat := 0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def sw119 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def sw120 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def sw121 : Nat := 0xffffffff00000000ffffffff00000000
def sw122 : Nat := 0xf0f0fffcf0f0fffcf0f0fffcf0f0fffc
def sw123 : Nat := 0xffccffcc00000000ffccffcc
def sw124 : Nat := 0xffff0f0cffff0f0cffff0f0cffff0f0c
def sw125 : Nat := 0xf0c00000f0c00000f0c00000f0c
def sw126 : Nat := 0xff00f000ff00f000ff00f000ff00f0
def sw127 : Nat := 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def sw128 : Nat := 0x33333030333330303333303033333030
def sw129 : Nat := 0xfffff0f000000000fffff0f0
def sw130 : Nat := 0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def sw131 : Nat := 0xffccffcc00000000ffccffcc00000000
def sw132 : Nat := 0xfffff0f000000000fffff0f000000000
def sw133 : Nat := 0xffeefaeaffeefaeaffeefaeaffeefaea
def sw134 : Nat := 0x55445040554450405544504055445040
def sw135 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def sw136 : Nat := 0x55555555000000005555555500000000
def sw137 : Nat := 0xffccf0c000000000ffccf0c000000000
def sw138 : Nat := 0xffccf0c000000000ffccf0c0
def sw139 : Nat := 0x330030003300300033003000330030
def sw140 : Nat := 0xaaaaaaaaffeeffeeaaaaaaaaffeeffee
def sw141 : Nat := 0xfffff0f000330030fffff0f000330030
def sw142 : Nat := 0xfffffafafffffafafffffafafffffafa
def sw143 : Nat := 0x55555050555550505555505055555050
def sw144 : Nat := 0xaaaaaaaafffffafaaaaaaaaafffffafa
def sw145 : Nat := 0xffccffcc00000f0cffccffcc00000f0c
def sw146 : Nat := 0xffeeffeeffeeffeeffeeffeeffeeffee
def sw147 : Nat := 0xaafaeefeaafaeefeaafaeefeaafaeefe
def sw148 : Nat := 0x504454005044540050445400504454
def sw149 : Nat := 0xf0ccfc00f0ccfc00f0ccfc00f0ccfc
def sw150 : Nat := 0xccffccfcccffccfcccffccfcccffccfc
def sw151 : Nat := 0xff33ff30ff33ff30ff33ff30ff33ff30
def sw152 : Nat := 0xfffff0c0fffff0c0fffff0c0fffff0c0
def sw153 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def sw154 : Nat := 0xffcc0f0cffcc0f0cffcc0f0cffcc0f0c
def sw155 : Nat := 0xff33f030ff33f030ff33f030ff33f030
def sw156 : Nat := 0xffccffc0ffccffc0ffccffc0ffccffc0
def sw157 : Nat := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def sw158 : Nat := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def sw159 : Nat := 0xfffcfffcfffcfffcfffcfffcfffcfffc
def sw160 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc
def sw161 : Nat := 0xfffffcfcfffffcfcfffffcfcfffffcfc
def sw162 : Nat := 0xfcfc0000fcfc0000fcfc0000fcfc
def sw163 : Nat := 0xfcfcfcfc00000000fcfcfcfc
def sw164 : Nat := 0xffff0c0cffff0c0cffff0c0cffff0c0c
def sw165 : Nat := 0xff30ff30ff30ff30ff30ff30ff30ff30
def sw166 : Nat := 0xffffffccffffffccffffffccffffffcc
def sw167 : Nat := 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def sw168 : Nat := 0xffff00ccffff00ccffff00ccffff00cc
def sw169 : Nat := 0xffffccccffffccccffffccccffffcccc
def sw170 : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def sw171 : Nat := 0xff00cc00ff00cc00ff00cc00ff00cc
def sw172 : Nat := 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def sw173 : Nat := 0xff00ffccff00ffccff00ffccff00ffcc
def sw174 : Nat := 0x33303330333033303330333033303330
def sw175 : Nat := 0xfffffff0fffffff0fffffff0fffffff0
def sw176 : Nat := 0xfff00000fff00000fff00000fff0
def sw177 : Nat := 0xccfcccfcccfcccfcccfcccfcccfcccfc
def sw178 : Nat := 0xffff00f0ffff00f0ffff00f0ffff00f0
def sw179 : Nat := 0xccccfcfcccccfcfcccccfcfcccccfcfc
def sw180 : Nat := 0xff00fff0ff00fff0ff00fff0ff00fff0
def sw181 : Nat := 0x33333300333333003333330033333300
def sw182 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def s0_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s0_R : List Nat := [0, 1, 2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Y : ∀ s ∈ s0_Z, SliceN true s0_R s0_T s := by simp [s0_Z]
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[(6,4),(5,4),(3,1),(3,2),(3,0),(6,2),(5,1),(5,0),(6,0)],[],[])
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGood s0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s0_D2 : List StD := []
theorem s0_I2 : LevelN true s0_T 2 s0_D2 := by intro s h; cases h
noncomputable def s0_D3 : List StD := [
([sw0,sw1,sw2],[[10000,10001,10002,10003,10004],[10005,10003,10006,10001,10007],[10006,10002,10005,10000,10008]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s0_C3x0 : levelOK true s0_T s0_t 2 (s0_D2.map Prod.fst) ((s0_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem s0_I3 : LevelN true s0_T 3 s0_D3 := levelStep s0_B s0_W s0_I2 (chunks 16 s0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s0_C3x0
  ))
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_I3 (by decide +kernel)
def s1_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def s1_R : List Nat := [0, 1, 2, 3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0, 1, 3])]
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_S0,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[(6,4),(5,4),(3,1),(3,2),(3,0),(6,2),(5,1),(5,0),(10,2),(9,1),(9,8),(9,0),(6,0),(10,8),(10,0)],[],[])
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGood s1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s1_D3 : List StD := []
theorem s1_I3 : LevelN true s1_T 3 s1_D3 := by intro s h; cases h
noncomputable def s1_D4 : List StD := [
([sw0,sw1,sw2,sw3],[[10000,10001,10002,10003,10004],[10005,10003,10006,10001,10007],[10008,10003,10009,10010,10011],[10006,10002,10005,10000,10012],[10009,10002,10008,10013,10014],[10009,10006,0]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s1_C4x0 : levelOK true s1_T s1_t 3 (s1_D3.map Prod.fst) ((s1_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s1_I4 : LevelN true s1_T 4 s1_D4 := levelStep s1_B s1_W s1_I3 (chunks 16 s1_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C4x0
  ))
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_I4 (by decide +kernel)
def s2_T : Nat := 0xa880a880a880a880a880a880a880a880
def s2_R : List Nat := [0, 1, 2, 3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
theorem s2_S0 : SliceN true s2_R s2_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_S0,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[(13,12),(7,5),(7,6),(7,4),(11,10),(7,3),(7,2),(11,3),(11,2),(13,9),(11,9),(7,1),(13,5),(11,1),(13,1)],[],[])
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGood s2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s2_D3 : List StD := []
theorem s2_I3 : LevelN true s2_T 3 s2_D3 := by intro s h; cases h
noncomputable def s2_D4 : List StD := [
([sw0,sw1,sw2,sw3],[[0,10000,10001,10002,10003],[0,10004,10005,10002,10006],[0,10002,10007,10004,10008],[10009,10010,10005,10001,10011],[10012,10001,10007,10010,10013],[10007,10005,10012,10009,10014]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s2_C4x0 : levelOK true s2_T s2_t 3 (s2_D3.map Prod.fst) ((s2_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s2_I4 : LevelN true s2_T 4 s2_D4 := levelStep s2_B s2_W s2_I3 (chunks 16 s2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s2_C4x0
  ))
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_I4 (by decide +kernel)
def s3_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def s3_R : List Nat := [0, 1, 2, 3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_S0 : SliceN true s3_R s3_T (0x55555555555555555555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1, 2, 3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_S0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[(6,4),(1,0),(3,2),(1,2),(3,0),(6,2),(5,4),(1,4),(5,0),(10,2),(9,8),(1,8),(9,0),(12,8),(10,8),(6,0),(12,4),(10,0),(12,0)],[],[])
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGood s3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s3_D3 : List StD := []
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := by intro s h; cases h
noncomputable def s3_D4 : List StD := [
([sw0,sw1,sw2,sw3],[[10000,10001,0,10002,10003,10004],[10005,10001,0,10006,10007,10008],[10009,10001,0,10010,10011,10012],[10013,10014,10005,10000,10015],[10016,10000,10009,10014,10017],[10009,10005,10016,10013,10018]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s3_C4x0 : levelOK true s3_T s3_t 3 (s3_D3.map Prod.fst) ((s3_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep s3_B s3_W s3_I3 (chunks 16 s3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C4x0
  ))
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_I4 (by decide +kernel)
def s4_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s4_R : List Nat := [0, 1, 2, 3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_S0 : SliceN true s4_R s4_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_S0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[(14,12),(5,4),(3,1),(3,2),(3,0),(14,10),(5,1),(5,0),(14,6),(11,10),(3,10),(11,2),(11,9),(11,1),(13,9),(13,1)],[],[])
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGood s4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s4_D3 : List StD := []
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := by intro s h; cases h
noncomputable def s4_D4 : List StD := [
([sw0,sw1,sw2,sw3],[[10000,10001,10002,10003,10004],[10005,10003,10006,10001,10007],[10008,10003,0,10009,10010,10011],[10006,10002,10005,10000],[0,10002,10008,10012,10013],[0,10006,10008,10014,10015]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s4_C4x0 : levelOK true s4_T s4_t 3 (s4_D3.map Prod.fst) ((s4_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s4_I4 : LevelN true s4_T 4 s4_D4 := levelStep s4_B s4_W s4_I3 (chunks 16 s4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C4x0
  ))
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_I4 (by decide +kernel)
def s5_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s5_R : List Nat := [0, 1, 2, 3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_S0 : SliceN true s5_R s5_T (0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0, 1, 2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_S0,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[(6,4),(5,4),(3,1),(3,2),(3,0),(6,2),(5,1),(5,0),(9,1),(9,8),(9,0),(6,0),(14,12),(6,12),(14,10),(6,10)],[],[])
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGood s5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s5_D3 : List StD := []
theorem s5_I3 : LevelN true s5_T 3 s5_D3 := by intro s h; cases h
noncomputable def s5_D4 : List StD := [
([sw0,sw1,sw2,sw3],[[10000,10001,10002,10003,10004],[10005,10003,10006,10001,10007],[0,10003,10008,10009,10010],[10006,10002,10005,10000,10011],[10008,10002,0,10012,10013],[10008,10006,0,10014,10015]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s5_C4x0 : levelOK true s5_T s5_t 3 (s5_D3.map Prod.fst) ((s5_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s5_I4 : LevelN true s5_T 4 s5_D4 := levelStep s5_B s5_W s5_I3 (chunks 16 s5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s5_C4x0
  ))
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_I4 (by decide +kernel)
def s6_T : Nat := 0xe880e880e880e880e880e880e880e880
def s6_R : List Nat := [0, 1, 2, 3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_S0 : SliceN true s6_R s6_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]) := mkSlice (w:=1) s6_B s0_B s0_L (by decide +kernel)
theorem s6_S1 : SliceN true s6_R s6_T (0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3]) := mkSlice (w:=2) s6_B s0_B s0_L (by decide +kernel)
theorem s6_S2 : SliceN true s6_R s6_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s6_B s0_B s0_L (by decide +kernel)
theorem s6_S3 : SliceN true s6_R s6_T (0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1, 2, 3]),(0xcccccccccccccccccccccccccccccccc,4,[0, 2, 3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0, 1, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0, 1, 2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_S0,s6_S1,s6_S2,s6_S3,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[(7,6),(7,5),(13,9),(7,3),(11,3),(11,2),(11,1),(13,5),(13,1),(13,12),(7,4),(11,10),(7,2),(11,9),(7,1),(11,8),(13,8),(14,6),(14,10),(14,8),(14,12),(13,4),(11,0),(13,0),(14,0),(14,4),(14,2)],[],[[],[0],[2,1,2],[2,1,2,1,0,2,1,2,1,0],[2,1,2,1,0],[2,1,2,1,0,2,1,2,1,0,1],[2,0],[2,1,2,1,0,2,1,0],[2]])
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGood s6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s6_D2 : List StD := []
theorem s6_I2 : LevelN true s6_T 2 s6_D2 := by intro s h; cases h
noncomputable def s6_D3 : List StD := [
([sw4,sw0,sw1,sw2],[[10000,10004,10005],[10001,10004,10006],[10003,10007,10008],[10009,10001,10010],[10011,10003,10012],[10013,10003,10014]]),
([sw5,sw6,sw7,sw3],[[10015,1,10000],[10015,0,10001],[10007,10004,10022],[10016,0,10003],[10004,10007,10023],[10004,10017,10024]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s6_C3x0 : levelOK true s6_T s6_t 2 (s6_D2.map Prod.fst) ((s6_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem s6_I3 : LevelN true s6_T 3 s6_D3 := levelStep s6_B s6_W s6_I2 (chunks 16 s6_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s6_C3x0
  ))
noncomputable def s6_D4 : List StD := [
([sw8,sw0,sw1,sw2,sw3],[[10000],[10001],[10003],[10004,3,30000],[10009,10013,10015],[10011,10002,10016],[10017,10004,10005],[10013,10018,10019],[10007,10004,10006],[10004,10007,10008]]),
([sw9,sw0,sw1,sw2,sw3],[[10000,10011,10009],[10001,10013,10020],[10002],[10004,10007],[10009,10013,10015],[10011,10003,10012],[10017,10004,10005],[10013,10003,10014],[10007,10004,10006],[10003,10007,10004]]),
([sw5,sw6,sw1,sw2,sw3],[[10011,1,10000],[10001],[10011,2,10018],[10007,10004,10005],[10009,1,10020],[10003],[10004,10007,10021],[30000,10018,10019],[10007,10004,10025],[10004,10007,10026]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s6_C4x0 : levelOK true s6_T s6_t 3 (s6_D3.map Prod.fst) ((s6_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s6_I4 : LevelN true s6_T 4 s6_D4 := levelStep s6_B s6_W s6_I3 (chunks 16 s6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s6_C4x0
  ))
noncomputable def s6_D5 : List StD := [
([sw5,sw0,sw1,sw2,sw3],[[1,0,10000],[0,10001],[10002,30000,10003,2],[10007,30006,10004,3],[0,10020,1,10009],[10018,30000,10003,10009,10016,0],[10017,30008,10004,10009,10021,0],[10002,30001,10003,10020,10019,1],[10007,30006,10004,10020,10025,1],[10004,10003,10007,10002,10008]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s6_C5x0 : levelOK true s6_T s6_t 4 (s6_D4.map Prod.fst) ((s6_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s6_I5 : LevelN true s6_T 5 s6_D5 := levelStep s6_B s6_W s6_I4 (chunks 16 s6_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s6_C5x0
  ))
noncomputable def s6_D6 : List StD := [
([sw0,sw1,sw2,sw3],[[30000,10020,10009,0,10001,10000,1,10010],[30004,10018,10011,0,10003,10000,2,10012],[30002,10017,10000,0,10004,10011,3,10005],[30007,10002,10013,1,10003,10001,2,10014],[30005,10007,10001,1,10004,10013,3,10006],[30003,10004,10003,2,10007,10002,3,10008]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s6_C6x0 : levelOK true s6_T s6_t 5 (s6_D5.map Prod.fst) ((s6_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem s6_I6 : LevelN true s6_T 6 s6_D6 := levelStep s6_B s6_W s6_I5 (chunks 16 s6_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s6_C6x0
  ))
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_I6 (by decide +kernel)
def s7_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def s7_R : List Nat := [0, 1, 2, 3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by simp [s7_Z]
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[(3,2),(3,1),(5,1),(5,4),(3,6),(3,4),(9,8),(5,0),(9,1),(9,0),(14,10),(14,6),(14,4),(3,0),(5,6),(14,12),(14,8),(7,2),(11,2),(7,0),(13,0),(14,0),(7,6),(7,1),(14,2),(9,2)],[],[[],[1],[2],[2,1],[2,1,2],[2,1,2,1]])
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGood s7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s7_D2 : List StD := []
theorem s7_I2 : LevelN true s7_T 2 s7_D2 := by intro s h; cases h
noncomputable def s7_D3 : List StD := [
([sw0,sw1,sw10,sw3],[[10003,10004,10005],[10006,10002,10007],[10003,10008,10009],[10002,10010,10001],[10008,10011,10012],[10002,10011,10008]]),
([sw9,sw0,sw1,sw3],[[10000,10002,10007],[10001,10010,10002],[10002,10011,10008],[10003,10001,10013],[10000,10008,10009],[10001,10011,10008]]),
([sw0,sw1,sw11,sw3],[[10014,10001,10013],[10000,10002,10007],[10000,10008,10009],[10001,10010,10002],[10001,10011,10008],[10002,10011,10008]]),
([sw12,sw0,sw1,sw3],[[10007,10002,10000],[10002,10001,10016],[10002,10008,10011],[10007,10001,10019],[10007,10008,10020],[10001,10011,10021]]),
([sw0,sw7,sw13,sw3],[[10000,10004,10017],[10006,10001,10013],[10000,10008,10009],[10023],[10008,10011,10024],[10001,10011,10008]]),
([sw0,sw1,sw2,sw14],[[10025,10000,10003],[10000,10002,10007],[10003,10008,10009],[10002,10024,10023],[10008,10011,10001],[10002,10024,10008]]),
([sw0,sw1,sw2,sw15],[[10003,10001,10013],[10000,10002,10007],[10000,10008,10009],[10001,10015,10002],[10001,10011,10008],[10002,10011,10008]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s7_C3x0 : levelOK true s7_T s7_t 2 (s7_D2.map Prod.fst) ((s7_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem s7_I3 : LevelN true s7_T 3 s7_D3 := levelStep s7_B s7_W s7_I2 (chunks 16 s7_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C3x0
  ))
noncomputable def s7_D4 : List StD := [
([sw5,sw0,sw1,sw2,sw3],[[10000],[10001],[10002,30000],[10008,30002],[10014,10015,10003],[10006,10002,10007],[10003,10008,10009],[10002,10010,10016],[10008,10011,10012],[10002,10011,10008]]),
([sw0,sw1,sw16,sw2,sw3],[[10014,10000,10001],[10003],[10000,10002,10017],[10000,10008,10018],[10015],[10001,10010,10002],[10001,10011,10008],[30000,10002],[30002,10008],[10002,10011,10008]]),
([sw17,sw0,sw1,sw2,sw3],[[10003],[10001],[10010,10002],[10011,10008],[10015,10000,10013],[10000,10002,10017],[10000,10008,10018],[10002,10010,10016],[10008,10011,10012],[10002,10011,10008]]),
([sw18,sw0,sw1,sw2,sw3],[[10000],[10015],[10002,10010],[10008,10011],[10003,10001,10013],[10006,10002,10007],[10003,10008,10009],[10001,10010,10002],[10001,10011,10008],[10002,10011,10008]]),
([sw0,sw7,sw1,sw2,sw3],[[10000,10022],[10003,10001,10013],[10000,10002,10007],[10000,10008,10009],[10015],[10010],[10008,10011],[30000,10002,10001],[10001,10011,10008],[10002,10011,10008]]),
([sw0,sw1,sw2,sw13,sw3],[[10003,10000],[10000,10003,10017],[10006,10000],[10000,10008,10009],[30000,10015,10010],[10001],[10008,10011,10012],[10002],[10008,10011,10024],[10008,10011]]),
([sw19,sw0,sw1,sw2,sw3],[[10003,10000],[10001],[10010],[10008,30000],[10003,10000],[10000,10002,10007],[10000,10008,10009],[10002,10015,10023],[10008,10011,10012],[10002,10011,10008]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s7_C4x0 : levelOK true s7_T s7_t 3 (s7_D3.map Prod.fst) ((s7_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s7_I4 : LevelN true s7_T 4 s7_D4 := levelStep s7_B s7_W s7_I3 (chunks 16 s7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C4x0
  ))
noncomputable def s7_D5 : List StD := [
([sw0,sw1,sw2,sw3],[[30000,10015,10003,10001,10000,10013],[30001,10010,10000,10002,10003,10007],[30003,10011,10000,10008,10006,10009],[30000,10002,10001,10010,10015,30001],[30002,10008,10001,10011,10015,30003],[30004,10008,10002,10011,10010,30005]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s7_C5x0 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s7_I5 : LevelN true s7_T 5 s7_D5 := levelStep s7_B s7_W s7_I4 (chunks 16 s7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C5x0
  ))
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_I5 (by decide +kernel)
def s8_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s8_R : List Nat := [0, 1, 2, 3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by simp [s8_Z]
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[(6,4),(3,1),(3,0),(3,2),(9,12),(6,2),(9,1),(9,0),(6,0),(6,12),(9,5),(13,1)],[],[])
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGood s8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s8_D2 : List StD := []
theorem s8_I2 : LevelN true s8_T 2 s8_D2 := by intro s h; cases h
noncomputable def s8_D3 : List StD := [
([sw0,sw1,sw2,sw3],[[10000,10001,10002],[10003,10004,10005],[10003,10006,10007],[10001,10005,10008],[10001,10009,10006],[10006,10010,10011]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s8_C3x0 : levelOK true s8_T s8_t 2 (s8_D2.map Prod.fst) ((s8_D3.drop (0*16)).take 16) = true := by decide +kernel
theorem s8_I3 : LevelN true s8_T 3 s8_D3 := levelStep s8_B s8_W s8_I2 (chunks 16 s8_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s8_C3x0
  ))
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_I3 (by decide +kernel)
def s9_T : Nat := 0xeac8e880eac8e880eac8e880eac8e880
def s9_R : List Nat := [0, 1, 2, 3, 4]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_S0 : SliceN true s9_R s9_T (0xffff0000ffff0000ffff0000ffff,7,[0, 1, 2, 3]) := mkSlice (w:=0) s9_B s6_B s6_L (by decide +kernel)
theorem s9_S1 : SliceN true s9_R s9_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 3, 2, 4]) := mkSlice (w:=1) s9_B s1_B s1_L (by decide +kernel)
theorem s9_S2 : SliceN true s9_R s9_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s9_B s1_B s1_L (by decide +kernel)
theorem s9_S3 : SliceN true s9_R s9_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s9_B s2_B s2_L (by decide +kernel)
theorem s9_S4 : SliceN true s9_R s9_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]) := mkSlice (w:=4) s9_B s5_B s5_L (by decide +kernel)
theorem s9_S5 : SliceN true s9_R s9_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[1, 0, 2, 4]) := mkSlice (w:=0) s9_B s2_B s2_L (by decide +kernel)
theorem s9_S6 : SliceN true s9_R s9_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s9_B s5_B s5_L (by decide +kernel)
theorem s9_S7 : SliceN true s9_R s9_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1, 3, 4]) := mkSlice (w:=1) s9_B s0_B s0_L (by decide +kernel)
theorem s9_S8 : SliceN true s9_R s9_T (0xcc00cc00cc00cc00cc00cc00cc00cc,4,[0, 2, 4]) := mkSlice (w:=2) s9_B s0_B s0_L (by decide +kernel)
theorem s9_S9 : SliceN true s9_R s9_T (0xaaaa0000aaaa0000aaaa0000aaaa,4,[1, 2, 3]) := mkSlice (w:=1) s9_B s0_B s0_L (by decide +kernel)
theorem s9_S10 : SliceN true s9_R s9_T (0xcccc0000cccc0000cccc0000cccc,4,[0, 2, 3]) := mkSlice (w:=2) s9_B s0_B s0_L (by decide +kernel)
theorem s9_S11 : SliceN true s9_R s9_T (0xf0f00000f0f00000f0f00000f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s9_B s0_B s0_L (by decide +kernel)
theorem s9_S12 : SliceN true s9_R s9_T (0xff000000ff000000ff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s9_B s0_B s0_L (by decide +kernel)
theorem s9_S13 : SliceN true s9_R s9_T (0xffff0000ffff0000ffff0000ffff0000,4,[0, 1, 2, 3]) := mkSlice (w:=16) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,7,[0, 1, 2, 3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1, 3, 2, 4]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[1, 0, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[1, 0, 2, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1, 3, 4]),(0xcc00cc00cc00cc00cc00cc00cc00cc,4,[0, 2, 4]),(0xaaaa0000aaaa0000aaaa0000aaaa,4,[1, 2, 3]),(0xcccc0000cccc0000cccc0000cccc,4,[0, 2, 3]),(0xf0f00000f0f00000f0f00000f0f0,4,[0, 1, 3]),(0xff000000ff000000ff000000ff00,4,[0, 1, 2]),(0xffff0000ffff0000ffff0000ffff0000,4,[0, 1, 2, 3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_S0,s9_S1,s9_S2,s9_S3,s9_S4,s9_S5,s9_S6,s9_S7,s9_S8,s9_S9,s9_S10,s9_S11,s9_S12,s9_S13,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,0,3)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(0,2,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[(7,6),(7,5),(13,9),(7,3),(13,5),(11,3),(22,6),(19,3),(22,21),(14,12),(13,12),(25,24),(14,6),(13,4),(14,4),(25,9),(22,4),(25,17),(25,1),(11,10),(11,2),(19,2),(14,10),(25,8),(14,8),(13,1),(22,2),(13,8),(11,9),(22,20),(22,18),(7,4),(7,1),(19,1),(25,26),(14,2),(19,17),(19,18),(7,2),(11,1),(19,26),(19,21),(25,21),(7,0),(13,0),(14,0),(22,16),(22,0),(11,0),(25,16),(25,0),(19,0),(11,8),(22,28),(23,5),(23,21),(22,5),(13,28),(19,5),(13,24),(25,5),(14,28),(19,9),(14,18),(30,28),(30,26),(25,28),(25,10),(19,10),(22,10),(29,5),(15,9),(29,28),(29,1),(19,16),(27,10),(30,10),(30,2),(27,2),(30,8),(29,4),(23,1),(30,18),(14,20),(23,4),(27,26),(19,6),(13,17),(29,21),(29,17),(13,21),(14,26)],[],[[]])
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGood s9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s9_D3 : List StD := []
theorem s9_I3 : LevelN true s9_T 3 s9_D3 := by intro s h; cases h
noncomputable def s9_D4 : List StD := [
([sw20,sw21,sw2,sw3,sw22],[[10031,10000,10052],[10003,10024],[10029,10005,10014],[10028,10007,10016],[10019,10031,10043],[10031,10005,10020],[10031,10007,10021],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw23,sw0,sw1,sw2,sw3],[[10006,10007,10021],[10028,10007,10033],[10007,10006,10026],[10005,10004,10018],[10056,10001,10052],[10019,10057,10022],[10012,10005,10020],[10058,10001,10024],[10001,10005,10039],[10005,10004,10035]]),
([sw21,sw1,sw2,sw3,sw24],[[10056,10028,10001],[10019,10057,10022],[10012,10005,10020],[10006,10007,10021],[10028,10056,10024],[10056,10005,10014],[10028,10007,10016],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw0,sw1,sw2,sw3,sw25],[[10009,10028,10052],[10019,10057,10022],[10012,10005,10020],[10006,10007,10021],[10028,10022,10024],[10053,10005,10039],[10028,10007,10033],[10005,10012,10035],[10007,10006,10026],[10005,10015,10018]]),
([sw0,sw1,sw2,sw26,sw24],[[10009,10028,10052],[10019,10057,10022],[10012,10005,10020],[10019,10015,10023],[10028,10022,10024],[10004,10005,10039],[10028,10061,10062],[10005,10004,10035],[10015,10063,10002],[10005,10004,10018]]),
([sw27,sw0,sw1,sw2,sw24],[[10012,10005,10020],[10001,10005,10039],[10005,10004,10035],[10005,10004,10018],[10056,10001,10052],[10019,10057,10022],[10006,10007,10021],[10058,10001,10024],[10028,10007,10033],[10007,10006,10026]]),
([sw28,sw0,sw1,sw2,sw3],[[10000,10007,10021],[10001,10007,10033],[10003,10006,10026],[10007,10015,10018],[10067,10001,10031],[10019,10003,10038],[10000,10004,10013],[10002,10003,10032],[10001,10061,10004],[10003,10004,10025]]),
([sw29,sw30,sw2,sw3,sw22],[[10052,10001,10031],[10011,10003,10000],[10005,10013],[10000,10007,10006],[10052,10003,10032],[10001,10012,10048],[10001,10007,10033],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw0,sw30,sw2,sw3,sw31],[[10067,10001,10031],[10067,10003,10000],[10000,10004,10013],[10000,10007,10006],[10002,10003,10032],[10001,10061,10004],[10001,10007,10033],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw21,sw30,sw2,sw3,sw22],[[10010,10000,10031],[10011,10003,10000],[10000,10005,10013],[10000,10007,10006],[10028,10003,10024],[10029,10005,10014],[10028,10007,10016],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw32,sw0,sw30,sw2,sw3],[[10006,10007,10000],[10033,10007,10001],[10007,10003,10006],[10018,10005],[10016,10033,10051],[10011,10003,10000],[10000,10018,10050],[10033,10003,10047],[10033,10005,10018],[10018,10060,10073]]),
([sw0,sw30,sw2,sw3,sw33],[[10010,10001,10031],[10011,10003,10000],[10000,10004,10013],[10000,10007,10006],[10002,10003,10032],[10001,10061,10004],[10001,10007,10033],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw34,sw0,sw30,sw2,sw3],[[10006,10007,10000],[10033,10007,10001],[10007,10003,10006],[10018,10005],[10016,10033,10051],[10011,10003,10000],[10000,10018,10050],[10033,10003,10047],[10033,10005,10018],[10018,10060,10073]]),
([sw0,sw1,sw2,sw35,sw3],[[10010,10001,10031],[10066,10003,10038],[10000,10007,10021],[10000,10004,10013],[10002,10003,10032],[10001,10007,10033],[10001,10061,10004],[10003,10006,10026],[10003,10004,10025],[10007,10015,10018]]),
([sw36,sw21,sw1,sw2,sw3],[[10021,10007,10000],[10016,10007,10028],[10026,10003],[10007,10005,10015],[10023,10021,10051],[10021,10003,10026],[10021,10005,10050],[10028,10026,10047],[10029,10005,10014],[10026,10012,10077]]),
([sw0,sw1,sw37,sw3,sw31],[[10010,10001,10031],[10022,10003,10038],[10000,10004,10013],[10000,10057,10086],[10002,10003,10032],[10001,10061,10004],[10001,10006,10016],[10003,10004,10025],[10003,10006,10026],[10004,10087,10060]]),
([sw38,sw0,sw1,sw3,sw31],[[10019,10003,10038],[10002,10003,10032],[10003,10004,10025],[10003,10006,10026],[10067,10001,10031],[10000,10004,10013],[10000,10007,10021],[10001,10061,10004],[10001,10007,10033],[10007,10015,10018]]),
([sw21,sw1,sw2,sw3,sw39],[[10009,10028,10052],[10019,10057,10022],[10012,10005,10020],[10006,10007,10021],[10028,10022,10024],[10029,10005,10014],[10028,10007,10016],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw40,sw21,sw1,sw2,sw3],[[10021,10007,10000],[10016,10007,10028],[10026,10003],[10007,10005,10015],[10023,10021,10051],[10021,10003,10026],[10021,10005,10050],[10028,10026,10047],[10029,10005,10014],[10026,10012,10077]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C4x0 : levelOK true s9_T s9_t 3 (s9_D3.map Prod.fst) ((s9_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C4x1 : levelOK true s9_T s9_t 3 (s9_D3.map Prod.fst) ((s9_D4.drop (1*16)).take 16) = true := by decide +kernel
theorem s9_I4 : LevelN true s9_T 4 s9_D4 := levelStep s9_B s9_W s9_I3 (chunks 16 s9_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C4x0
  · exact s9_C4x1
  ))
noncomputable def s9_D5 : List StD := [
([sw5,sw41,sw1,sw2,sw3,sw22],[[10019,0,10000],[10001],[10002,4,10019],[10004,10005,10020],[10006,10007,10021],[10010,10008,10009],[10022,10002,10003],[10005,10004,10013],[10007,10015,10023],[10002,10022,10024],[10004,10005,10014],[10015,10007,10016],[10005,10004,10025],[10007,10006,10026],[10005,10015,10018]]),
([sw5,sw0,sw42,sw2,sw3,sw22],[[10031],[10001,0,10028],[10002,10003,10032],[10001,6,10004],[10001,10007,10033],[10010,10008,10009],[10022,10003,10027],[10012,10004,10013],[10006,10007],[10003,10022,10024],[10004,10012,10005],[10007,10006,10016],[10003,10004,10025],[10003,10006,10026],[10007,10015,10018]]),
([sw43,sw0,sw1,sw2,sw3,sw22],[[10000],[10001],[10002,4,10003],[10004,3,10005],[10007,13,0],[10010,10036,10009],[10022,10002,10027],[10012,10004,10013],[10006,10007,10021],[10002,10022,10024],[10004,10012,10014],[10015,10007,10033],[10017,10004,10025],[10007,10006,10026],[10007,10015,10018]]),
([sw44,sw0,sw1,sw2,sw3,sw22],[[10000,10037,10010],[10001,10036,10009],[10003,10002],[10005,10004],[10007,10006],[10010,10036,10009],[10022,10003,10038],[10012,10005,10020],[10006,10007,10021],[10002,10003,10032],[10004,10005,10039],[10015,10007,10033],[10003,10004,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw5,sw45,sw1,sw2,sw3,sw22],[[10010,2,10000],[10001],[10002,4,10037],[10004,10040,10037],[10006,10007,10021],[10010,10008,10009],[10022,10002,10003],[10012,10004,10005],[10007,10015,10023],[10002,10022,10024],[10004,10012,10014],[10015,10007,10016],[10030,10004,10035],[10007,10006,10026],[10007,10015,10004]]),
([sw5,sw0,sw46,sw2,sw3,sw22],[[10000],[10009,1,10001],[10002,10041,10036],[10004,6,10036],[10006,10007,10033],[10010,10008,10009],[10022,10002,10027],[10012,10004,10013],[10006,10007],[10002,10022,10003],[10004,10012,10005],[10007,10006,10016],[10017,10004,10025],[10007,10006],[10007,10015,10018]]),
([sw20,sw0,sw2,sw3,sw47,sw22],[[10000,10052],[10003,10024],[10053,10005,10028],[10036],[10028,10007,10015],[10019,10002,10027],[10012,10005,10020],[30000,10001,10031],[10006,10007,10021],[10005,10012,10035],[3,10001,10032],[10007,10006,10026],[10004],[10005,10015,10007],[10001,10007,10054]]),
([sw48,sw20,sw0,sw2,sw3,sw22],[[10001,3,10028],[10019,10001,10031],[10002,10001,10032],[10005],[10001,10007,10054],[10000,10052],[10003,10024],[10004,10028,10039],[10028,10007,10015],[10019,10002,10027],[10037,10004,10013],[10006,10007,10021],[10017,10004,10025],[10007,10006,10026],[10007,10015,10018]]),
([sw19,sw0,sw1,sw3,sw24],[[10059,10022,10019,7],[3,10058],[10004,10030,10035,10005,10022],[10006,10022,10026,10007,10030],[10024,10059,10056,10001,10019],[10012,10037,10005,10019,10020],[10006,10019,10007,10037,10021],[10004,10001,10005,10024,10045],[10002,10024,10007,10001,10047],[10007,10005,10002,10004,10025]]),
([sw0,sw49,sw1,sw2,sw3,sw24],[[10037,10019],[10056,10001,10019],[10019,10057,10022],[10037,10004,10019],[10006,10007,10021],[10028],[10030,10022],[10005],[10007,13,30000],[10058,10001,10022],[10053,10004,10001],[10015,10007,10033],[10060,10004,10022],[10007,10006,10026],[10007,10004,10018]]),
([sw0,sw1,sw2,sw3,sw47,sw24],[[10009,10028,10052],[10019,10057,10022],[10012,10005,10020],[30000,10019,7],[10006,10007,10021],[10028,10022,10024],[10053,10028,10005],[10001],[10028,10007,10015],[10005,10012,10035],[3,10022,11],[10007,10006,10026],[10004],[10005,10015,10007],[30000,10007,13]]),
([sw48,sw0,sw1,sw2,sw3,sw24],[[10019,10037],[10001],[10022,10030],[10005],[10015,10007],[10009,10028,10052],[10019,10057,10022],[10037,10004,10019],[10006,10007,10021],[10028,10022,10024],[10004,10028,10039],[10028,10007,10015],[10060,10004,10022],[10007,10006,10026],[10007,10004,10018]]),
([sw50,sw0,sw1,sw2,sw3,sw24],[[10019,10011],[10028],[10022,11,3],[10004],[10007,10015],[10056,10001,10019],[10019,10057,10022],[10012,10005,10020],[10006,10007,10021],[10058,10001,10022],[10001,10005,10039],[10015,10007,10033],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw0,sw51,sw1,sw2,sw3,sw24],[[10019,10037],[10009,10028,10052],[10019,10057,10022],[10012,10005,10020],[10019,10015,10023],[10001],[10022,10030],[10005,30000],[10007],[10028,10022,10024],[10004,10005,10039],[10061,10015,10028],[10005,10004,10035],[10015,10030,10002],[10005,10004,10018]]),
([sw52,sw0,sw1,sw2,sw3,sw24],[[10019,10011],[10001],[10022,9,3],[10005,10004],[10015],[10009,10028,10052],[10019,10057,10022],[10012,10005,10020],[10006,10007,10021],[10028,10022,10024],[10004,10005,10039],[10028,10007,10033],[10005,10004,10035],[10007,10006,10026],[10005,10004,10007]]),
([sw0,sw1,sw2,sw53,sw3,sw24],[[10056,10001,10052],[10019,10057,10022],[10019,10011],[10012,10005,10020],[10006,10007,10021],[10058,10001,10024],[10001,10064],[10001,10005,10039],[10028,10007,10033],[10022,10065],[10005,10012,10035],[10007,10006,10026],[10004],[10015],[13,10007,10005]]),
([sw54,sw0,sw1,sw2,sw3,sw24],[[10019,10037],[10028,10001],[10022,10030],[10004],[10007],[10056,10001,10052],[10019,10057,10022],[10012,10005,10020],[10019,10015,10023],[10058,10001,10024],[10001,10005,10039],[10028,10001],[10005,10012,10035],[10015,10030,10002],[10005,10015,10018]]),
([sw0,sw1,sw55,sw2,sw3,sw22],[[10029,10001,10019],[10037,10019,10000],[10019,10066,10022],[10037,10004,10019],[10006,10007,10021],[10036,10001,10028],[10036,10001,10022],[10001,10053,10004],[10001,10007,10033],[10030,10022,10003],[10017,10004,10005],[10007,13,0],[10017,10004,10022],[10007,10006,10026],[10007,10015,10018]]),
([sw6,sw0,sw1,sw2,sw3,sw31],[[10000],[10036,10001],[10003],[10017,10004],[10007,13,30000],[10067,10001,10019],[10066,10022,10019],[10068,10004,10019],[10006,10007,10021],[10036,10001,10022],[10001,10061,10004],[10001,10007,10033],[10069,10004,10022],[10007,10006,10026],[10007,10015,10018]]),
([sw56,sw0,sw1,sw2,sw3,sw22],[[10000,1,10019],[10001,10028],[10003,2,10022],[10004,10005],[0,10007,13],[10009,10001,10031],[10019,10066,10022],[10012,10005,10020],[10006,10007,10021],[10028,10001,10032],[10001,10005,10004],[10001,10007,10054],[10005,10004,10025],[10007,10006,10026],[10005,10015,10007]]),
([sw6,sw21,sw1,sw2,sw3,sw22],[[10019,2,10000],[10028,10008,30000],[10003],[10005,6,8],[10007,30000,10],[10009,10028,10001],[10019,10066,10022],[10012,10005,10020],[10006,10007,10021],[10028,10022,10024],[10029,10005,10014],[10028,10007,10016],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw32,sw6,sw0,sw1,sw2,sw3],[[10007,10,13],[10021,10007,10006],[10033,10007,10001],[10026,10006,10007],[10018,10005],[10000],[10033,10054],[10003],[10018,10070],[10016,10033,10051],[10066,10022,10019],[10012,10018,10050],[10033,10016,10047],[10033,10005,10018],[10018,10070,10035]]),
([sw0,sw57,sw1,sw2,sw3,sw22],[[10019,10010,10000],[10010,10001,10019],[10019,10002,10027],[10012,10005,10020],[10006,10007,10021],[10028,10001,10036],[10022,10002,10003],[10005,10004],[10007,10015],[10002,10001,10071],[10001,10005,10039],[10001,10007,10033],[10005,10004,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw0,sw30,sw49,sw2,sw3,sw22],[[10010,10001,10031],[10000,10034,30000],[10011,10003,10000],[10000,10004,10013],[10000,10007,10006],[10001,1,10028],[10002,10003,10032],[10001,10053,10004],[10001,10007,10033],[10003,4,7],[10005],[10007,30000,9],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw0,sw30,sw2,sw3,sw47,sw22],[[10010,10000,10052],[10011,10003,10000],[10000,10005,10012],[30000,10000,1],[10000,10007,10006],[10028,10003,10024],[10053,10005,10028],[10001],[10028,10007,10015],[10003,10012,10005],[7,10003,4],[10003,10006,10007],[10004],[10005,10015,10007],[9,10007,30000]]),
([sw48,sw0,sw30,sw2,sw3,sw22],[[10010,10000],[10028,1,10001],[10002,10003],[10005],[10015,10007],[10010,10000,10052],[10011,10003,10000],[10000,10004,10013],[10000,10007,10006],[10028,10003,10024],[10004,10028,10039],[10028,10007,10015],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw50,sw0,sw30,sw2,sw3,sw22],[[10000,10010],[10028],[10003,10002],[10004],[10007,10015],[10010,10001,10031],[10011,10003,10000],[10000,10005,10012],[10000,10007,10006],[10002,10003,10032],[10001,10005,10039],[10001,10007,10033],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw0,sw58,sw30,sw2,sw3,sw22],[[10000,1,30000],[10010,10001,10031],[10011,10003,10000],[10000,10004,10013],[10000,10007,10006],[10028],[10003,4,7],[10005],[10007,30000,9],[10002,10003,10032],[10053,10004,10001],[10001,10007,10033],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw0,sw30,sw2,sw3,sw59,sw22],[[10010,10000,10052],[10011,10003,10000],[10000,10005,10012],[30000,10000,1],[10000,10007,10006],[10028,10003,10024],[10053,10028,10005],[10001],[10028,10007,10015],[10003,10012,10005],[7,10003,4],[10003,10006,10007],[10004],[10005,10015,10007],[9,10007,30000]]),
([sw60,sw0,sw30,sw2,sw3,sw22],[[10010,10000],[10001],[10002,10003],[10005],[10015,10007],[10010,10000,10052],[10011,10003,10000],[10000,10004,10013],[10000,10007,10006],[10028,10003,10024],[10004,10028,10039],[10028,10007,10015],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw61,sw0,sw30,sw2,sw3,sw22],[[10000,10010],[10028],[10003,10002],[10004],[10007,10015],[10010,10001,10031],[10011,10003,10000],[10000,10005,10012],[10000,10007,10006],[10002,10003,10032],[10001,10005,10039],[10001,10007,10033],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw29,sw1,sw2,sw62,sw3,sw22],[[10028,10001,10031],[10066,10003,10000],[10037],[10005,10013],[10000,10007,10006],[10002,10003,10032],[30000,10001,10052],[10001,10012,10014],[10001,10007,10033],[10022],[10003,10004,10025],[10003,10006,10007],[5,10004,10020],[10019,10007,10075],[10007,10015,10018]]),
([sw63,sw0,sw1,sw2,sw3,sw22],[[10019,10000],[10028,10001,1],[10022,10003],[10005,1,10004],[0,10007,13],[10010,10001,10031],[10019,10003,10000],[10000,10004,10020],[10000,10007,10006],[10002,10003,10032],[10001,10053,10004],[10001,10007,10033],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw0,sw1,sw2,sw62,sw3,sw31],[[10010,10001,10031],[10066,10000,10003],[10019],[10000,10004,10013],[10000,10007,10006],[10002,10003,10032],[30000,10001,8],[10001,10061,10004],[10001,10007,10033],[10022],[10003,10004,10025],[10003,10006,10007],[5,10004,12],[30000,10007,13],[10007,10015,10018]]),
([sw36,sw0,sw49,sw1,sw2,sw3],[[10021,10007,10000],[10007,9,13],[10033,10007,10001],[10026,10003],[10018,10015,10007],[10021,10075],[10023,10021,10051],[10021,10003,10026],[10021,10004,10050],[10028],[10026,10076],[10005],[10002,10026,10047],[10053,10004,10001],[10026,10004,10025]]),
([sw21,sw1,sw2,sw62,sw3,sw22],[[10010,10000,10031],[10066,10003,10000],[10019],[10000,10005,10013],[10000,10007,10006],[10028,10003,10002],[30000,10028,2],[10029,10005,10014],[10028,10007,10016],[10022],[10003,10012,10005],[10003,10006,10007],[8,10005,6],[10,10007,30000],[10005,10015,10007]]),
([sw0,sw1,sw2,sw64,sw3,sw22],[[10010,10000,10028],[10066,10003,10000],[2,10000,10019],[10000,10005,10012],[10000,10007,10006],[10028,10003,10002],[1,10028,10001],[10053,10005,10028],[10028,10007,10015],[2,10003,10022],[10003,10012,10005],[10003,10006,10007],[1,10005,10004],[0,10007,13],[10005,10015,10007]]),
([sw36,sw0,sw1,sw2,sw3,sw47],[[10021,10007,10000],[10015,10007,10028],[10026,10003],[10007,10005,10015],[13,10007,9],[10023,10021],[10021,10003,10026],[10021,10005,10078],[30000,10021,1],[10028,10026,10079],[10053,10028,10005],[10001],[10026,10012,10077],[7,10026,4],[10004]]),
([sw32,sw0,sw1,sw2,sw62,sw3],[[10006,10007,10000],[10033,10007,10001],[10007,10003,10006],[13,10007,10],[10018,10005],[10016,10033],[10066,10000,10003],[10019],[10000,10018,10080],[10033,10003,10081],[30000,10033,2],[10033,10005,10018],[10022],[10018,10060,10073],[8,10018,6]]),
([sw36,sw48,sw0,sw1,sw2,sw3],[[10015,10007],[10021,10007,10000],[10015,10007,10028],[10026,10003],[10018,10015,10007],[10023,10021],[10001],[10002,10026],[10005],[10023,10021],[10021,10003,10026],[10021,10004,10050],[10028,10026,10079],[10004,10028,10039],[10026,10004,10025]]),
([sw0,sw65,sw1,sw2,sw3,sw22],[[10010,10000,10019],[10010,10001,10031],[10011,10003,10000],[10000,10005,10012],[10000,10007,10006],[1,10001,10028],[10002,10003],[10004,10005,1],[10015,10007],[10002,10003,10032],[10001,10005,10039],[10001,10007,10033],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw36,sw50,sw0,sw1,sw2,sw3],[[10007,10015],[10021,10007,10000],[10033,10007,10001],[10026,10003],[10007,10005,10015],[10021,10023],[10028],[10026,10002],[10004],[10023,10021,10051],[10021,10003,10026],[10021,10005,10078],[10002,10026,10047],[10001,10005,10039],[10026,10012,10077]]),
([sw66,sw29,sw1,sw2,sw3,sw22],[[10000,3,10019],[10001,10019,10052],[10003],[10004,10019,10020],[10006,10007],[10028,10001,10031],[10022,10000,10038],[10005,10013],[10000,10007,10006],[10036,10001,10024],[10001,10012,10014],[10001,10007,10033],[10017,10004,10035],[10007,10006,10026],[10007,10015,10018]]),
([sw66,sw0,sw1,sw2,sw3,sw31],[[10019],[10001,10036],[10003],[10004,10017],[10006,10007],[10010,10001,10031],[10022,10000,10038],[10000,10004,10013],[10000,10007,10006],[10036,10001,10022],[10001,10061,10004],[10001,10007,10033],[10069,10004,10022],[10007,10006,10026],[10007,10015,10018]]),
([sw66,sw21,sw1,sw2,sw3,sw22],[[10000,2,10019],[10009,10028],[10003],[10012,10005],[10006,10007],[10010,10000,10031],[10022,10000,10038],[10000,10005,10013],[10000,10007,10006],[10028,10022,10024],[10029,10005,10014],[10028,10007,10016],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw32,sw66,sw0,sw1,sw2,sw3],[[10006,10007],[10006,10007,10000],[10033,10007,10001],[10026,10006,10007],[10018,10005],[10019],[10016,10033],[10003],[10070,10018],[10016,10033],[10022,10000,10038],[10000,10018,10080],[10033,10016,10047],[10033,10005,10018],[10018,10070,10035]]),
([sw0,sw1,sw67,sw2,sw3,sw22],[[10009,10001,10019],[10000,10019,10037],[10019,10003,10038],[10012,10004],[10006,10007,10021],[10001,10009,10028],[10002,10003,10032],[10001,10012,10014],[10001,10007,10033],[10003,10022],[10004,10012,10005],[10007,10006],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw68,sw0,sw1,sw2,sw3,sw31],[[10000],[10001,10029],[10022],[10004,12,5],[10007,10006],[10067,10001,10019],[10019,10003,10038],[10068,10004,10019],[10006,10007,10021],[10002,10003,10032],[10001,10061,10004],[10001,10007,10033],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw0,sw69,sw1,sw2,sw3,sw22],[[2,10019,10000],[10009,10028,10052],[10019,10003,10038],[10012,10005,10020],[10006,10007,10021],[10009,10028,10001],[10022,10003,2],[10012,10005,10004],[10006,10007],[10028,10003,10002],[10029,10005,10014],[10028,10007,10016],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw68,sw21,sw1,sw2,sw3,sw22],[[10000],[10028,10009],[10022],[10005,10012],[10007,10006],[10009,10028,10001],[10019,10003,10038],[10012,10005,10020],[10006,10007,10021],[10028,10003,10002],[10029,10005,10014],[10028,10007,10016],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw32,sw68,sw0,sw1,sw2,sw3],[[10007,10006],[10021,10007,10006],[10033,10007,10001],[10007,10003,10006],[10018,10005],[10000],[10033,10016],[10022],[10018,10012],[10016,10033,10051],[10019,10003,10038],[10012,10018,10050],[10033,10003,10081],[10033,10005,10018],[10018,10060,10073]]),
([sw70,sw0,sw1,sw2,sw3,sw22],[[10000,10019,10010],[10001,10028,10009],[10003,10002],[10005,10012,10004],[10007,10006],[10010,10001,10019],[10019,10003,10038],[10012,10005,10020],[10006,10007,10021],[10002,10003,10032],[10001,10005,10039],[10001,10007,10033],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw71,sw0,sw1,sw2,sw3,sw22],[[10010,10019,10000],[10009,10001,10028],[10002,10003],[10004,10005,10012],[10006,10007],[10010,10001,10019],[10019,10003,10038],[10012,10005,10020],[10006,10007,10021],[10002,10003,10032],[10001,10005,10039],[10001,10007,10033],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw72,sw0,sw1,sw2,sw31],[[5,10000],[10083,10004,10001,8],[10002,10017,10025,10003,10004],[10012,10004,10018,10007,10017],[10083,10013,10001,10019],[10022,10019,10003,10013,10044],[10012,10013,10007,10019,10050],[10002,10036,10003,10001,10032],[10015,10001,10007,10036,10033],[10007,10003,10012,10022,10035]]),
([sw73,sw0,sw1,sw2,sw3,sw31],[[10019],[10001,10036],[10003,30000],[10004,10017],[10007],[10010,10001,10031],[10022,10003,10038],[10000,10004,10013],[10057,10006,10000],[10002,10003,10032],[10001,10061,10004],[10001,10006,10016],[10003,10004,10025],[10003,10006,10026],[10004,10017,10012]]),
([sw74,sw0,sw1,sw2,sw3,sw31],[[10019],[10001,10029],[10003,10022],[10004,10,5],[10006],[10010,10001,10031],[10022,10003,10038],[10000,10004,10013],[10000,10007,10021],[10002,10003,10032],[10001,10061,10004],[10001,10007,10033],[10003,10004,10025],[10003,10022,10007],[10007,10015,10018]]),
([sw0,sw1,sw75,sw2,sw3,sw31],[[10067,10001,10031],[10000,10072],[10019,10003,10038],[10000,10004,10013],[10000,10007,10021],[10001,10029],[10002,10003,10032],[10001,10061,10004],[10001,10007,10033],[10022],[10004,10088],[10006],[10003,10004,10025],[13,10007,10003],[10007,10015,10018]]),
([sw76,sw0,sw1,sw2,sw3,sw31],[[10000,10019],[10001,10036],[10022],[10004,10017],[10007],[10067,10001,10031],[10019,10003,10038],[10000,10004,10013],[10000,10019,10006],[10002,10003,10032],[10001,10061,10004],[10001,10006,10016],[10003,10004,10025],[10003,10006,10026],[10004,10017,10070]]),
([sw77,sw21,sw1,sw2,sw3,sw22],[[10000],[10028,2,30000],[10003],[10005,6,8],[10007,30000,10],[10009,10028,10052],[10066,10022,10019],[10012,10005,10020],[10006,10007,10021],[10028,10022,10024],[10029,10005,10014],[10028,10007,10016],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw21,sw1,sw2,sw78,sw3,sw22],[[10010,10000,10031],[10066,10000,10003],[10019],[10000,10005,10013],[10000,10007,10006],[10028,10003,10002],[30000,10028,2],[10029,10005,10014],[10028,10007,10016],[10022],[10003,10012,10005],[10003,10006,10007],[8,10005,6],[10,10007,30000],[10005,10015,10007]]),
([sw79,sw21,sw1,sw2,sw3,sw22],[[10019],[10009,10028],[10003],[10012,10005],[10006,10007],[10010,10000,10031],[10022,10000,10038],[10000,10005,10013],[10000,10007,10006],[10028,10022,10024],[10029,10005,10014],[10028,10007,10016],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw80,sw21,sw1,sw2,sw3,sw22],[[10000],[10028,10009],[10022],[10005,10012],[10007,10006],[10009,10028,10052],[10019,10003,10038],[10012,10005,10020],[10006,10007,10021],[10028,10003,10002],[10029,10005,10014],[10028,10007,10016],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw81,sw0,sw1,sw2,sw3,sw22],[[10000,10010,10037],[10009],[10003,10002,10022],[10005,10004,10012],[10015,10007],[10010,10001,10031],[10022,10002,10027],[10012,10004,10013],[10006,10007,10021],[10028,10001,10032],[10001,10012,10039],[10001,10007,10054],[10017,10004,10025],[10007,10006,10026],[10007,10015,10018]]),
([sw82,sw0,sw1,sw2,sw3,sw22],[[10010],[10001,10009,10036],[10003,10022,10002],[10005,10012,10004],[10006,10007],[10009,10000,10031],[10019,10000,10038],[10000,10004,10020],[10000,10007,10006],[10002,10022,10024],[10004,10012,10014],[10015,10007,10033],[10017,10004,10025],[10007,10006,10026],[10007,10015,10018]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C5x0 : levelOK true s9_T s9_t 4 (s9_D4.map Prod.fst) ((s9_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C5x1 : levelOK true s9_T s9_t 4 (s9_D4.map Prod.fst) ((s9_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C5x2 : levelOK true s9_T s9_t 4 (s9_D4.map Prod.fst) ((s9_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C5x3 : levelOK true s9_T s9_t 4 (s9_D4.map Prod.fst) ((s9_D5.drop (3*16)).take 16) = true := by decide +kernel
theorem s9_I5 : LevelN true s9_T 5 s9_D5 := levelStep s9_B s9_W s9_I4 (chunks 16 s9_D5 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C5x0
  · exact s9_C5x1
  · exact s9_C5x2
  · exact s9_C5x3
  ))
noncomputable def s9_D6 : List StD := [
([sw5,sw0,sw1,sw2,sw10,sw3,sw22],[[10000],[10001],[7,4,10003],[3],[10004,10005],[10006,10007],[10008,10009,10010],[10011,10003,10010],[10011,10010],[10012,10005,10013],[10006,10007],[7,10003,10009],[1,10009,2],[10004,10005,10014],[10015,10007,10016],[10002],[10003,10004,10005],[10003,10006,10007],[10017,10005],[10015,10007],[10005,10015,10018]]),
([sw83,sw5,sw0,sw1,sw2,sw3,sw22],[[3],[30000],[7],[10003],[10004,10005],[10006,10007],[10000],[10001],[10002,4,7],[10004,10005],[10006,10007],[10008,10009,10010],[10022,10002,10027],[10012,10005,10013],[10006,10007],[10002,10022,10024],[10004,10005,10014],[10015,10007,10016],[10005,10004,10025],[10007,10006,10026],[10005,10015,10018]]),
([sw5,sw0,sw1,sw2,sw3,sw84,sw22],[[10019],[10028],[10002,10003],[8,6,10005],[5],[10006,10007],[10008,10009,10010],[10022,10003,10027],[8,10005,10010],[2,10010,1],[10006,10007],[10002,10003,10024],[10029,10005,10009],[10029,10009],[10015,10007,10016],[10003,10002,10005],[10030,10003],[10003,10006,10026],[10004],[10005,10015,10007],[10006,10007]]),
([sw85,sw5,sw0,sw1,sw2,sw3,sw22],[[5],[8],[30000],[10002,10003],[10005],[10006,10007],[10019],[10028],[10002,10003],[10004,6,8],[10006,10007],[10008,10009,10010],[10022,10003,10027],[10012,10004,10013],[10006,10007],[10002,10003,10024],[10004,10012,10014],[10015,10007,10016],[10003,10004,10025],[10003,10006,10026],[10007,10015,10018]]),
([sw72,sw5,sw0,sw1,sw2,sw3,sw22],[[6,2,5],[8],[10009,2,30000],[10002,10003],[10005],[10006,10007],[10019],[10001],[10002,10003],[10012,6,5],[10006,10007],[10034,10009,10010],[10022,10003,10027],[10012,10010,10013],[10006,10007],[10002,10003,10024],[10029,10012,10014],[10015,10007,10016],[10003,10012,10035],[10003,10006,10026],[10007,10015,10012]]),
([sw19,sw5,sw0,sw1,sw2,sw3,sw22],[[4,1,3],[10010,1,30000],[7],[10003],[10004,10005],[10006,10007],[10000],[10001],[10002,4,3],[10004,10005],[10006,10007],[10008,10009,10010],[10011,10002,10027],[10012,10005,10013],[10006,10007],[10002,10009,10024],[10004,10005,10014],[10015,10007,10016],[10005,10004,10025],[10007,10006],[10005,10015,10018]]),
([sw5,sw0,sw1,sw2,sw3,sw86,sw22],[[10000],[10001],[10002,4,3],[10004,6,5],[30000,4],[10006,10007],[10008,10009,10010],[10022,10002,10027],[10012,10004,10013],[30000,10010,1],[10006,10007],[10002,10022,10024],[10004,10012,10014],[30000,10009,2],[10015,10007,10016],[10042,10002,10004],[10003],[10007,10006],[10005],[10007,10015,10004],[10007,10006]]),
([sw0,sw1,sw11,sw3,sw22],[[1,10011,10008,10001,10000],[1,10022,10019,10003,10000,10038],[1,10012,10000,10005,10019,10020],[1,10006,10000,10007,10037,10021],[2,10002,10028,10003,10001,10032],[2,10004,10001,10005,10028,10039],[2,10015,10001,10007,10036,10033],[3,10005,10003,10004,10002,10025],[3,10007,10003,10006,10030,10026],[8,10007,10005,10015,10017,10018]]),
([sw12,sw0,sw1,sw3,sw22],[[1,10000,10022,10038,10019,10003],[2,10001,10002,10032,10028,10003],[4,10004,10003,10025,10005,10002],[4,10006,10003,10026,10007,10030],[1,10024,10027,10001,10000,10043],[1,10012,10000,10005,10027,10044],[1,10006,10000,10007,10037,10021],[2,10004,10001,10005,10024,10045],[2,10015,10001,10007,10046,10047],[8,10007,10005,10015,10017,10018]]),
([sw0,sw1,sw87,sw2,sw22],[[1,10029,2,10001,10000,10031],[1,10012,10000,10005,10019,10020],[1,10022,10019,10003,10000,10038],[1,10006,10000,10007,10037,10021],[2,10004,10001,10005,10028,10039],[2,10002,10028,10003,10001,10032],[2,10015,10001,10007,10036,10033],[5,10003,10005,10002,10004,10025],[5,10007,10005,10015,10017,10018],[7,10007,10003,10006,10030,10026]]),
([sw88,sw0,sw1,sw2,sw22],[[1,10013,10012,10020,10000,10005],[2,10014,10004,10039,10001,10005],[6,10002,10005,10025,10003,10004],[6,10015,10005,10018,10007,10017],[1,10014,10013,10001,10000,10048],[1,10022,10019,10003,10013,10044],[1,10006,10013,10007,10049,10050],[2,10002,10028,10003,10014,10045],[2,10015,10014,10007,10036,10033],[7,10007,10003,10006,10030,10026]]),
([sw89,sw0,sw1,sw2,sw3],[[1,10023,10006,10021,10000,10007],[2,10016,10015,10033,10001,10007],[7,10030,10007,10026,10003,10006],[8,10017,10007,10018,10005,10015],[1,10016,10023,10001,10000,10051],[1,10022,10023,10003,10000,10038],[1,10012,10000,10005,10023,10050],[2,10002,10028,10003,10016,10047],[2,10004,10016,10005,10028,10039],[7,10005,10003,10004,10002,10025]]),
([sw20,sw0,sw1,sw2,sw3,sw22],[[10010,4,10000,10019,1],[3,10028],[10002,1,10003,10022,2],[10004,5,10005,6],[10015,0,10007,13],[7,10010,10001,10019,10031],[10022,10019,10002,10010,10027],[10012,10037,10005,10019,10020],[10006,10019,10007,10037,10021],[10002,3,10022,10001,10032],[10004,10001,10005,30000],[10015,10001,10007,10055,10054],[10005,10030,10004,10002,10025],[10007,10002,10006,10030,10026],[10007,10005,10015,10017,10018]]),
([sw0,sw1,sw2,sw3,sw24],[[7,10009,10011,10056,10001,10019,10052],[3,10022,10019,7,10057],[7,10012,10037,10005,10019,10020],[7,10006,10019,10007,10037,10021],[3,10028,10058,10022,10001,30000,10024],[30000,10004,10001,10005,10028,10039],[30000,10015,10028,13,10007,10001,10033],[3,10005,10030,10004,10022,10035],[3,10007,10022,10006,10030,10026],[30000,10007,10005,13,10015,10004,10018]]),
([sw19,sw6,sw0,sw1,sw3,sw22],[[4,3,10003],[10011,10022,10019,1],[3,10028],[10004,10030,10035,10005,10022],[10006,10022,10026,10007,10030],[3,4,10000],[10024,10002,10001,2,10032],[10005,3,10004,10002,10025,8],[10007,10002,3,11,30000],[10024,10011,10001,10019],[10012,10037,10005,10019,10020],[10006,10019,10007,10037,10021],[10004,10001,10005,10024,10045],[10015,10001,10007,10046,10047],[10007,10005,10015,10017,10018]]),
([sw6,sw0,sw49,sw1,sw2,sw3,sw22],[[10000],[3,30000,5],[10036,10001],[10003],[10017,10004],[10007,30000,10],[10037,10019],[10029,10001,10019],[10066,10022,10019],[10037,10004,10019],[10006,10007,10021],[10028],[10030,10022],[10005],[10007,30000,9],[10036,10001,10022],[10053,10004,10001],[10001,10007,10033],[10017,10004,10022],[10007,10006,10026],[10007,10015,10018]]),
([sw6,sw0,sw1,sw2,sw3,sw47,sw22],[[10000],[10028,2,30000],[10003],[10005,6,5],[3,2,30000],[10007,30000,10],[10009,10028,10052],[10066,10022,10019],[10012,10005,10020],[30000,10019,1],[10006,10007,10021],[10028,10022,10024],[10053,10028,10005],[10001],[10028,10007,10015],[10005,10012,10035],[3,10022,4],[10007,10006,10026],[10004],[10005,10015,10007],[9,10007,30000]]),
([sw48,sw6,sw0,sw1,sw2,sw3,sw22],[[3,8,6],[10019,10037],[10001],[10022,10030],[10005],[10015,10007],[10000],[10028,2,30000],[10003],[10017,10004],[10007,30000,10],[10009,10028,10052],[10066,10022,10019],[10037,10004,10019],[10006,10007,10021],[10028,10022,10024],[10004,10028,10039],[10028,10007,10015],[10017,10004,10022],[10007,10006,10026],[10007,10015,10018]]),
([sw50,sw6,sw0,sw1,sw2,sw3,sw22],[[2,30000,3],[10019,10011],[10028],[10022,4,3],[10004],[10007,10015],[10000],[10036,10001],[10003],[10005,6,5],[10007,30000,10],[10029,10001,10019],[10066,10022,10019],[10012,10005,10020],[10006,10007,10021],[10036,10001,10022],[10001,10005,10039],[10001,10007,10033],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw0,sw30,sw1,sw2,sw3,sw22],[[1,10010,10000,10019],[1,10010,10000],[1,10011,10003,10000],[10012,10000,10005,10010,10013],[10006,10000,10007,10011],[1,10001],[10002,2,10003,4],[10004,5,10005,6],[10015,0,10007,9],[10002,4,10003],[10004,30000,10005],[10015,9,10007],[10005,10003,10004,10002,10025],[10007,10003,10006,4,7],[10007,10005,10015,10017,10018]]),
([sw0,sw30,sw2,sw3,sw22],[[1,10009,10010,10001,10000,10031],[1,10011,10003,10000],[1,10012,10000,10005,10010,10013],[1,10006,10000,10007,10011],[4,10002,10028,10003,10001,10032],[30000,10004,10001,10005,10028,10039],[9,10015,10001,10007,10036,10033],[4,10005,10003,10004,10002,10025],[4,10007,10003,10006,7],[9,10007,10005,10015,10017,10018]]),
([sw90,sw0,sw2,sw3,sw22],[[1,10000,10009,10031,10010,10001],[2,10003,10028,10032,10002,10001],[2,10005,10001,10039,10004,10028],[2,10007,10001,10033,10015,10036],[1,10024,10052,10003,10000,10043],[1,10012,10000,10005,10052,10048],[1,10006,10000,10007,10074,10051],[4,10005,10003,10004,10024,10045],[4,10007,10003,10006,10046,10047],[8,10007,10005,10015,10017,10018]]),
([sw0,sw49,sw1,sw2,sw62,sw3,sw22],[[10000,1,30000],[10010,10001,10031],[10066,10000,10003],[10019],[10000,10004,10013],[10000,10007,10006],[10028],[10003,4,3],[5,1,30000],[10005],[10007,30000,9],[10002,10003,10032],[30000,10001,2],[10053,10004,10001],[10001,10007,10033],[10022],[10003,10004,10025],[10003,10006,10007],[5,10004,6],[10,10007,30000],[10007,10015,10018]]),
([sw0,sw1,sw2,sw62,sw3,sw47,sw22],[[10010,10000,10028],[10066,10000,10003],[10019],[10000,10005,10012],[30000,10000,1],[10000,10007,10006],[10028,10003,10002],[30000,10028,2],[10053,10028,10005],[10001],[10028,10007,10015],[10022],[10003,10012,10005],[3,10003,4],[10003,10006,10007],[5,10005,6],[30000,1,2],[10,10007,30000],[10004],[10005,10015,10007],[9,10007,30000]]),
([sw48,sw0,sw1,sw2,sw62,sw3,sw22],[[10010,10000],[10001],[10002,10003],[6,1,8],[10005],[10015,10007],[10010,10000,10028],[10066,10000,10003],[10019],[10000,10004,10013],[10000,10007,10006],[10028,10003,10002],[30000,10028,2],[10004,10028,10039],[10028,10007,10015],[10022],[10003,10004,10025],[10003,10006,10007],[5,10004,6],[10,10007,30000],[10007,10015,10018]]),
([sw50,sw0,sw1,sw2,sw62,sw3,sw22],[[10000,10010],[10028],[10003,10002],[2,1,30000],[10004],[10007,10015],[10010,10001,10031],[10066,10000,10003],[10019],[10000,10005,10012],[10000,10007,10006],[10002,10003,10032],[30000,10001,2],[10001,10005,10039],[10001,10007,10033],[10022],[10003,10012,10005],[10003,10006,10007],[5,10005,6],[10,10007,30000],[10005,10015,10007]]),
([sw0,sw1,sw2,sw91,sw22],[[1,10009,10010,10001,10000,10031],[1,10030,10037,10003,10000,10038],[1,10012,10000,10005,10010,10020],[1,10006,10000,10007,10037,10021],[4,10002,10028,10003,10001,10032],[5,10004,10001,10005,10028,10039],[8,10015,10001,10007,10036,10033],[4,10005,10003,10004,10002,10025],[4,10007,10003,10006,10030,10026],[5,10007,10005,10015,10017,10018]]),
([sw92,sw0,sw1,sw2,sw22],[[1,10020,10012,10000,10005],[6,10028,10004,10039,10001,10005],[4,10035,10005,10025,10003,10004],[6,10015,10005,10018,10007,10017],[1,10009,10010,10001,10020,10048],[1,10035,10020,10003,10000,10044],[1,10006,10020,10007,10049,10050],[4,10002,10028,10035,10001,10045],[9,10015,10001,10007,10036,10033],[4,10007,10035,10006,10082,10077]]),
([sw36,sw0,sw1,sw2,sw3],[[1,10021,10006,10000,10007],[9,10036,10015,10033,10001,10007],[4,10026,10007,10003,10006],[9,10017,10007,10018,10005,10015],[1,10009,10023,10001,10021,10051],[1,10026,10021,10003,10000],[1,10012,10021,10005,10023,10050],[4,10002,10028,10026,10001,10047],[30000,10004,10001,10005,10028,10039],[4,10005,10026,10004,10002,10025]]),
([sw66,sw0,sw49,sw1,sw2,sw3,sw22],[[10019],[4,7,5],[10001,10036],[10003],[10004,10017],[10006,10007],[10000,1,30000],[10010,10001,10031],[10022,10000,10038],[10000,10004,10013],[10000,10007,10006],[10028],[10030,10022],[10005],[10007,30000,9],[10036,10001,10022],[10053,10004,10001],[10001,10007,10033],[10017,10004,10022],[10007,10006,10026],[10007,10015,10018]]),
([sw66,sw0,sw1,sw2,sw3,sw47,sw22],[[10019],[10009,10028],[10003],[10012,10005],[4,2,7],[10006,10007],[10010,10000,10028],[10022,10000,10038],[10000,10005,10012],[30000,10000,1],[10000,10007,10006],[10028,10022,10024],[10053,10028,10005],[10001],[10028,10007,10015],[10005,10012,10035],[3,10022,4],[10007,10006,10026],[10004],[10005,10015,10007],[9,10007,30000]]),
([sw48,sw66,sw0,sw1,sw2,sw3,sw22],[[4,7,6],[10010,10000],[10001],[10022,10030],[10005],[10015,10007],[10019],[10009,10028],[10003],[10004,10017],[10006,10007],[10010,10000,10028],[10022,10000,10038],[10000,10004,10013],[10000,10007,10006],[10028,10022,10024],[10004,10028,10039],[10028,10007,10015],[10017,10004,10022],[10007,10006,10026],[10007,10015,10018]]),
([sw66,sw50,sw0,sw1,sw2,sw3,sw22],[[2,7,4],[10019],[10001,10036],[10003],[10012,10005],[10006,10007],[10000,10010],[10028],[10022,4,3],[10004],[10007,10015],[10010,10001,10031],[10022,10000,10038],[10000,10005,10012],[10000,10007,10006],[10036,10001,10022],[10001,10005,10039],[10001,10007,10033],[10005,10012,10035],[10007,10006,10026],[10005,10015,10007]]),
([sw93,sw0,sw1,sw2,sw3,sw22],[[10010,1,10019,10000],[1,10001],[10002,3,10003,2],[10004,5,10005,6],[10006,0,10007,9],[10009,10010,1,10019],[1,10019,10003,10010,10038],[10012,10037,10005,10019,10020],[10006,10019,10007,10037,10021],[10002,3,10003,10009,10024],[10004,10029,10005,10009,10014],[10015,10009,10007,10029,10016],[10005,10003,10004,10002,10025],[10007,10003,10006,9,3],[10007,10005,10015,10017,10018]]),
([sw68,sw0,sw49,sw1,sw2,sw3,sw22],[[10000],[1,30000,5],[10001,10029],[10022],[10004,6,5],[10007,10006],[10037,10019],[10029,10001,10019],[10019,10003,10038],[10037,10004,10019],[10006,10007,10021],[10028],[10003,4,3],[10005],[10007,30000,9],[10002,10003,10032],[10053,10004,10001],[10001,10007,10033],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw68,sw0,sw1,sw2,sw3,sw47,sw22],[[10000],[10028,10009],[10022],[10005,10012],[1,2,30000],[10007,10006],[10009,10028,10052],[10019,10003,10038],[10012,10005,10020],[30000,10019,1],[10006,10007,10021],[10028,10003,10002],[10053,10028,10005],[10001],[10028,10007,10015],[10003,10012,10005],[3,10003,4],[10003,10006,10007],[10004],[10005,10015,10007],[9,10007,30000]]),
([sw48,sw68,sw0,sw1,sw2,sw3,sw22],[[1,8,6],[10019,10037],[10001],[10002,10003],[10005],[10015,10007],[10000],[10028,10009],[10022],[10004,6,5],[10007,10006],[10009,10028,10052],[10019,10003,10038],[10037,10004,10019],[10006,10007,10021],[10028,10003,10002],[10004,10028,10039],[10028,10007,10015],[10003,10004,10025],[10003,10006,10007],[10007,10015,10018]]),
([sw50,sw68,sw0,sw1,sw2,sw3,sw22],[[1,30000,2],[10019,10011],[10028],[10003,10002],[10004],[10007,10015],[10000],[10001,10029],[10022],[10005,10012],[10007,10006],[10029,10001,10019],[10019,10003,10038],[10012,10005,10020],[10006,10007,10021],[10002,10003,10032],[10001,10005,10039],[10001,10007,10033],[10003,10012,10005],[10003,10006,10007],[10005,10015,10007]]),
([sw0,sw94,sw1,sw2,sw3,sw22],[[1,10010,10019,10000],[10029,10010,1,10019],[10022,10019,10003,10010,10027],[1,6,10040,10005,10019,10013],[10006,10019,10007,10011],[1,10001],[10002,3,10003,4],[10004,2,10005,6],[10006,0,10007,9],[10002,7,10003,10029],[10004,10029,10005,6],[10015,9,10007,10029,10016,8],[10005,10003,10004,10002,10025],[10007,10003,10006,10030,10026],[10007,10005,10015,10017,10018]]),
([sw0,sw42,sw1,sw2,sw3,sw22],[[5,10010,10000,1,10019],[30000,10010,10001,10019,8,10031],[10022,10019,10003,10010,10027],[10012,6,10004,10019,10020],[10006,10019,10007,10011],[6,10028],[10003,3,10022,4],[10004,2,10012,1,10005],[10007,0,10006,12],[10002,10036,10003,10001,10032],[10004,10001,10012,6],[10015,10001,10007,10036,10033],[10017,10003,10004,10002,10025],[10007,10003,10006,10030,10026],[10007,10004,10015,10017,10018]]),
([sw72,sw19,sw0,sw1,sw2,sw3,sw22],[[4,30000,6],[10000],[10009,10001],[10002,4,3],[10005],[10006,10007],[10010,10019],[10028],[10003],[10012,6,5],[10006,10007],[10010,10001,10019],[10019,10002,10027],[10012,10019,10020],[10006,10007],[10002,10001,10032],[10001,10012,10014],[10001,10007,10016],[7,10012,10002],[10007,10006],[10007,10015,10012]]),
([sw72,sw0,sw49,sw1,sw2,sw22],[[5,10000],[6,5,10005],[10029,10004,10001,2],[10002,10017,10025,10003,10004],[10006,10004,10018,10007,10017],[10012,10013,1,10019,10020],[10029,10013,10001,10019],[10022,10019,10003,10013,10044],[10006,10013,10007,10049,10050],[5,6,10014],[10003,5,10022,10012,10035,7],[10007,10012,5,12,30000],[10002,10036,10003,10001,10032],[10015,10001,10007,10036,10033],[10007,10003,10006,10030,10026]]),
([sw0,sw1,sw2,sw3,sw95],[[1,10009,10023,10001,10000,10031],[1,10022,10023,10003,10000,10038],[1,10000,10005,10023,10020],[1,10006,10000,10007,10023,10021],[7,10002,10028,10003,10001,10032],[5,10004,10001,10005,10028,10039],[8,10015,10001,10007,10009,10033],[5,10005,10003,10004,10002,10025],[7,10007,10003,10006,10022,10026],[5,10007,10005,10015,10017,10018]]),
([sw96,sw0,sw1,sw2,sw3,sw22],[[2,10000],[10009,1,10001,2,10028],[10022,1,10003,4,10002],[10012,5,10005,6],[10006,0,10007,10],[10009,10011,10001,2],[10022,10011,10003,4],[10012,8,10005,10011,7],[10006,10,10007,10011,7],[2,4,10041,10003,10001],[10004,10001,10005,10009,10014],[10015,10001,10007,10029,10016],[10005,10003,10004,10022,10035],[10007,10003,10006,10030,10026],[10007,10005,10015,10017,10018]]),
([sw41,sw0,sw1,sw2,sw3,sw22],[[4,10000],[10009,3,10028,10001,1],[10022,1,10002,2,10003],[10005,5,10004,6],[10007,0,10015,11],[10009,30000,10001,10019,10052,7],[10022,10019,10002,4],[10012,10037,10005,10019,10020],[10006,10019,10007,10037,10021],[10002,4,10022,10001,10032],[10004,10001,10005,10009,10014],[10015,10001,10007,10029,10016],[10005,10030,10004,10002,10025],[10007,10002,10006,10030,10026],[10007,10005,10015,10017,10018]]),
([sw0,sw1,sw2,sw3,sw97],[[2,10016,10010,10054,10000,10056,10084],[3,10022,10019,10003,10000,10038],[7,10012,10000,10005,10019,10020],[7,10006,10000,10007,10010,10021],[2,10028,10058,10003,10016,10032],[2,10004,10016,10005,10028,10039],[2,10015,10028,10001,10007,10016,10033],[3,10005,10003,10004,10022,10035],[3,10007,10003,10006,10030,10026],[8,10007,10005,10015,10004,10018]]),
([sw29,sw0,sw1,sw2,sw3,sw22],[[5,10000],[10009,6,10028,10001,1],[10022,3,10003,4],[10012,2,10005,10004,1],[10006,0,10007,13],[10009,8,10001,10019,10052],[10022,10019,10003,30000],[10012,5,10004,10019,10020],[10006,10019,10007,10085],[10002,10036,10003,10001,10032],[10004,10001,10012,10009,10014],[10015,10001,10007,10036,10033],[10017,10003,10004,10002,10025],[10007,10003,10006,10030,10026],[10007,10004,10015,10017,10018]]),
([sw0,sw1,sw2,sw3,sw31],[[8,10029,10010,10067,10001,10000,10031],[30000,10022,10019,10003,10000,10038],[5,10000,10004,10019,30000,10013],[30000,10006,10000,13,10007,10019,10021],[8,10002,10036,10003,10001,10032],[5,10004,10001,8,10061],[8,10015,10001,10007,10036,10033],[5,10017,10003,10004,10002,10025],[30000,10007,10003,13,10006,10022,10026],[5,10007,10004,10015,10017,10018]]),
([sw21,sw0,sw1,sw2,sw3,sw22],[[2,10000],[10009,1,10028,2,10001],[10022,3,10003,4],[10012,1,10005,6,10004],[10006,0,10007,10],[10009,2,10028],[10022,30000,10003],[10012,6,10005],[10006,10,10007],[10002,10028,10003,10009,10024],[2,10029,10005,10028,10014],[10015,10028,10007,10029,10016],[10005,10003,10012,10002,10035],[10007,10003,10006,10030,10026],[10007,10005,10015,6,8]]),
([sw21,sw1,sw2,sw3,sw22],[[2,10009,10010,10028,10000,10031],[30000,10022,10019,10003,10000,10038],[6,10012,10000,10005,10019,10020],[10,10006,10000,10007,10037,10021],[2,10002,10028,10003,10009,10024],[2,10029,10005,10028,10014],[2,10015,10028,10007,10029,10016],[6,10005,10003,10012,10002,10035],[10,10007,10003,10006,10030,10026],[6,10007,10005,10015,8]]),
([sw98,sw1,sw2,sw3,sw22],[[1,10031,10010,10009,10000],[1,10003,10019,10038,10022,10000],[1,10005,10000,10020,10012,10019],[1,10007,10000,10021,10006,10037],[2,10002,10028,10003,10031,10043],[2,10013,10031,10005,10028,10048],[2,10015,10031,10007,10074,10051],[6,10005,10003,10013,10002,10044],[7,10007,10003,10006,10030,10026],[6,10007,10005,10015,10049,10050]]),
([sw0,sw1,sw99,sw3,sw22],[[2,10009,10010,10028,10000,10052],[3,10022,10019,10003,10000,10038],[6,10012,10000,10005,10019,10020],[7,10006,10000,10007,10037,10021],[2,10002,10028,10003,10009,10032],[2,10017,10036,10005,10028,10039],[2,10015,10028,10007,10036,10033],[3,10005,10003,10012,10002,10025],[3,10007,10003,10006,10030,10026],[6,10007,10005,10015,10017,10018]]),
([sw100,sw0,sw1,sw3,sw22],[[4,10000,10022,10038,10019,10003],[2,10032,10002,10028,10003],[4,10025,10003,10005,10002,10035],[4,10006,10003,10026,10007,10030],[2,10009,10010,10032,10000,10043],[6,10012,10000,10025,10019,10044],[10,10006,10000,10007,10037,10021],[2,10025,10032,10005,10028,10045],[2,10015,10032,10007,10046,10047],[6,10007,10025,10015,10089,10073]]),
([sw32,sw0,sw1,sw2,sw3],[[10,10037,10006,10021,10000,10007],[2,10033,10015,10028,10007,10001],[10,10030,10007,10026,10003,10006],[6,10018,10007,10005,10015],[2,10016,10010,10033,10000,10051],[30000,10022,10019,10003,10000,10038],[6,10012,10000,10018,10019,10050],[2,10002,10033,10003,10016,10047],[2,10018,10033,10005,10028],[6,10018,10003,10070,10002,10060,10073]]),
([sw101,sw0,sw1,sw2,sw3,sw22],[[2,10000],[10009,1,10001,2,10028],[10002,3,10003,4],[10012,5,10004,10005,1],[10006,0,10007,10],[10009,10010,10001,2],[10022,10011,10003,10010,10027],[10012,5,10005,10010,10013],[10006,10010,10007,10011],[10002,10036,10003,10001,10032],[2,10001,10005,10009,10039],[10015,10001,10007,10036,10033],[10005,10003,10012,10002,10035],[10007,10003,10006,10030,10026],[10007,10005,10015,10,5]]),
([sw0,sw1,sw2,sw3,sw102],[[7,10009,10010,10001,10000,10031],[3,10030,10019,10003,10000,10038],[5,10000,10005,10019,7,10020],[7,10006,10000,10007,10010,10021],[3,10028,10003,10001,8,10032],[5,10017,10001,10005,10028,10039],[8,10015,10001,10007,10009,10033],[3,10005,10003,10090,10091],[3,10007,10003,10006,10030,10026],[5,10007,10005,10015,10017,10018]]),
([sw45,sw0,sw1,sw2,sw3,sw22],[[4,10000],[10009,30000,10001,2],[10022,1,10002,4,10003],[10012,1,10004,3,10005],[10007,0,10015,11],[10009,30000,10001,10037,7],[10022,10037,10002,4],[10012,10037,10004,6],[10006,11,10007,10037,10021,7],[10002,10028,10022,10001,10024],[10004,10001,10012,10028,10014],[10015,10001,10007,10036,10033],[4,10030,10004,10002,10035],[10007,10002,10006,10030,10026],[10007,10004,10015,10088]]),
([sw0,sw46,sw1,sw2,sw3,sw22],[[30000,10010,1,10000],[30000,10010,10036,10000,8],[10022,10019,10002,10000,10027],[10012,10000,10004,10019,10013],[10006,10000,10007,10037,10021],[4,10001],[10002,2,10022,4,10003],[10004,2,10012,3,10005],[10007,0,10006,11],[10002,10036,10022,4],[10004,10036,10012,6],[10015,11,10007,10036,10033,8],[10017,6,10004,10002,10025,4],[10007,10002,10006,10065],[10007,10004,10015,10017,10018]]),
([sw0,sw103,sw1,sw2,sw3,sw22],[[7,10000,1,10019],[10029,10010,10001,10000,10031],[10022,10019,10002,10000,10027],[7,10000,10005,10019,6,10020],[10006,10000,10007,10037,10021],[3,10028],[10002,3,10003,10022,2],[10004,2,10005,4],[10006,0,10007,12],[10002,3,10022,10001,10032],[10004,10001,10005,6],[10015,10001,10007,10029,10016],[10005,3,10004,10002,10025,6],[10007,10002,10006,10065],[10007,10005,10015,10017,10018]]),
([sw104,sw0,sw1,sw2,sw3,sw22],[[4,10000],[10028,8,10001,2],[10022,1,10003,4,10002],[10012,3,10005,10004,1],[10006,0,10007,11],[10009,10011,10001,10019,10052],[10022,10019,10003,4],[10012,5,10004,10019,10020],[10006,10019,10007,10011],[7,10028,10003,10001,4,10032],[10004,10001,10012,10028,10014],[10015,10001,10007,10036,10033],[4,10003,10004,10022,10025],[10007,10003,10006,10030,10026],[10007,10004,10015,10088]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C6x0 : levelOK true s9_T s9_t 5 (s9_D5.map Prod.fst) ((s9_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C6x1 : levelOK true s9_T s9_t 5 (s9_D5.map Prod.fst) ((s9_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C6x2 : levelOK true s9_T s9_t 5 (s9_D5.map Prod.fst) ((s9_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C6x3 : levelOK true s9_T s9_t 5 (s9_D5.map Prod.fst) ((s9_D6.drop (3*16)).take 16) = true := by decide +kernel
theorem s9_I6 : LevelN true s9_T 6 s9_D6 := levelStep s9_B s9_W s9_I5 (chunks 16 s9_D6 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C6x0
  · exact s9_C6x1
  · exact s9_C6x2
  · exact s9_C6x3
  ))
noncomputable def s9_D7 : List StD := [
([sw5,sw0,sw1,sw2,sw3,sw22],[[2,10000],[1,10001],[7,10002,3,30000,10003,4],[8,10004,5,30000,10005,6],[9,10006,0,14,10007],[1,2,10008,10009,10010],[7,10022,10011,1,10003,10010,10027],[8,10012,1,10005,10010,30000,10013],[9,10006,10010,1,10007,10011],[7,10002,2,10003,10009,30000,10024],[8,10004,10029,2,10005,10009,10014],[9,10015,10009,2,10007,10029,10,10016],[7,10005,10003,30000,10004,10002,10025,8],[7,10007,10003,14,10006,10030,10026,9],[8,10007,10005,14,10015,10017,10018,9]]),
([sw0,sw1,sw16,sw2,sw3,sw22],[[1,2,10008,10000,10001],[1,10010],[1,10022,10019,10003,10000,10038],[1,10012,10000,10005,10019,10020],[1,10006,10000,10007,10037,10021],[1,2,10009],[2,10002,10028,10003,10001,10032],[2,10004,10001,10005,10028,10039],[2,10015,10001,10007,10036,10033],[1,3,30000,10003,4],[1,5,30000,10005,6],[1,0,10007,9,30000],[7,10005,10003,10004,10002,10025],[7,10007,10003,10006,10030,10026],[8,10007,10005,10015,10017,10018]]),
([sw17,sw0,sw1,sw2,sw3,sw22],[[2,14,10010],[1,10001],[2,10003,10002,4,3],[2,10005,10004,6,5],[2,10007,0,10015,10],[2,10009,1,10000,10031],[7,10022,10019,1,10003,10000,10038],[8,10012,10000,1,10005,10019,10020],[9,10006,10000,1,10007,10037,10021],[2,10002,7,10003,10009,10024],[2,10004,10029,10005,10009,10014],[2,10015,10009,10007,10029,10016],[7,10005,10003,8,10004,10002,10025],[7,10007,10003,10,10006,10030,10026,9],[8,10007,10005,10015,10017,10018]]),
([sw18,sw0,sw1,sw2,sw3,sw22],[[1,10000],[1,14,10009],[1,10003,10022,4,3],[1,10005,10012,6,5],[1,10007,0,10006,9],[1,10010,10001,2,10031],[1,10022,10011,10003,10010,10027],[1,10012,8,10005,10010,10013],[1,10006,10010,10007,10011],[7,10002,10028,2,10003,10001,10032],[8,10004,10001,2,10005,10028,10039],[9,10015,10001,2,10007,10036,10033],[7,10005,10003,10004,10002,10025],[7,10007,10003,10006,10030,10026],[8,10007,10005,9,10015,10017,10018]]),
([sw6,sw0,sw1,sw2,sw3,sw22],[[3,4,10000],[3,10028,10001,2,30000],[1,10003],[3,10005,10004,6,5],[3,10007,0,15,30000],[7,10009,10011,1,10001,10019,10052],[1,3,10066,10022,10019],[7,10012,10037,1,10005,10019,10020],[7,10006,10019,1,10007,10037,10021],[3,10028,10022,10001,30000,10024],[30000,10004,10001,10005,10028,10039],[9,10015,10001,15,10007,10036,10033],[3,10005,10030,10004,10022,10035],[3,10007,10022,10006,10030,10026],[9,10007,10005,15,10015,10017,10018]]),
([sw0,sw1,sw2,sw62,sw3,sw22],[[1,10009,10010,10001,10000,10031],[1,3,10066,10000,10003],[1,10019],[1,10012,10000,10005,10010,10013],[1,10006,10000,10007,10072],[3,10002,10028,4,10003,10001,10032],[1,30000,10001,2],[30000,10004,10001,10005,10028,10039],[9,10015,10001,10007,10036,10033],[1,4,10022],[3,10005,10003,4,10004,10002,10025],[3,10007,10003,4,10006,7],[1,5,30000,10005,6],[1,0,10007,9,30000],[9,10007,10005,10015,10017,10018]]),
([sw66,sw0,sw1,sw2,sw3,sw22],[[3,10019],[4,10001,10028,2,7],[1,10003],[4,10004,10005,6,5],[4,10006,0,10007,7],[7,10009,10010,1,10001,10000,10031],[3,10022,1,10000,10038],[7,10012,10000,1,10005,10010,10013],[7,10006,10000,1,10007,10072],[3,7,10028,4,10022,10001,10024],[30000,10004,10001,10005,10028,10039],[9,10015,10001,11,10007,10036,10033],[3,10005,10030,4,10004,10022,10035],[3,10007,10022,4,10006,10030,10026],[9,10007,10005,11,10015,10017,10018]]),
([sw68,sw0,sw1,sw2,sw3,sw22],[[1,10000],[1,10001,10009,2,30000],[1,3,10022],[1,10005,10012,6,5],[1,10007,0,10006,9],[1,10009,10011,10001,10019,10052],[1,10019,10003,3,10038],[1,10012,10037,10005,10019,10020],[1,10006,10019,10007,10037,10021],[3,10002,10028,10003,10001,10032],[30000,10004,10001,10005,10028,10039],[9,10015,10001,10007,10036,10033],[3,10005,10003,10004,10002,10025],[3,10007,10003,10006,9],[9,10007,10005,10015,10017,10018]]),
([sw105,sw0,sw1,sw2,sw3,sw22],[[5,6,10019],[5,10001,10028,2,8],[5,10003,3,10002,4],[1,10005],[5,10007,0,10015,16],[8,10009,1,10001,10000,10031],[7,10022,10037,1,10003,10000,10038],[1,5,10040,10012,10000],[9,10006,10000,1,10007,10037,10021],[7,10002,10028,8,10003,10001,10032],[5,10001,10012,10028,8,10014],[8,10015,10001,10007,10036,10033],[5,10003,10012,10002,7,10035],[7,10007,10003,16,10006,10030,10026,9],[5,10007,10012,10015,16]]),
([sw0,sw1,sw2,sw3,sw106,sw22],[[1,10009,10010,10001,10019,10052],[1,10022,10019,10003,10010,10027],[1,5,10040,10019,10005],[1,10000],[1,10006,10019,10007,10011],[7,10002,10028,10003,10001,10032],[5,10004,10001,6,10005,10028,10039],[1,30000,10029,10001,2],[9,10015,10001,8,10007,10036,10033],[5,10005,10003,6,10004,10002,10025],[1,3,10030,10003,4],[7,10007,10003,10006,10030,10026],[1,6,10012],[5,10007,10005,6,10015,10017,10018],[1,10006,0,10007,9]]),
([sw72,sw0,sw1,sw2,sw3,sw22],[[5,10000],[6,10028,10001,2,30000],[6,10002,3,10003,4],[1,10005],[6,10006,0,10007,12],[30000,10009,10010,1,10001,10019,8,10052],[7,10022,10019,1,10003,10010,10027],[5,10012,1,10019,10020],[9,10006,10019,1,10007,10011],[7,10002,10028,8,10003,10001,30000,10032],[5,30000,10001,6,10012,10028,10014],[9,10015,10001,8,10007,10036,12,10033],[5,7,10003,6,10012,10002,10035],[7,10007,10003,12,10006,10030,10026,9],[5,10007,10012,6,10015,12]]),
([sw107,sw0,sw1,sw2,sw3,sw22],[[1,10019],[1,10001,10009,2,8],[1,10003,10022,4,3],[1,5,10012],[1,10007,0,9,30000],[1,10009,8,10001,10000,10031],[1,10022,10037,10003,10000,10038],[1,10000,10005,5,10020],[1,10006,10000,10007,10037,10021],[7,10002,10028,10003,10001,10032],[5,10004,10001,10005,10028,10039],[8,10015,10001,10007,10036,10033],[5,10005,10003,10004,10002,10025],[7,10007,10003,10006,10030,10026],[5,10007,10005,10015,10017,10018]]),
([sw0,sw7,sw1,sw2,sw3,sw22],[[3,10019,1,10000,7],[7,10010,2,10028,10000,10052],[3,10019,10002,10000,7,10027],[7,10012,10000,10005,10019,10020],[7,10006,10000,10007,10037,10021],[3,4,10001],[2,10003],[3,10005,10012,6,5],[3,10007,0,10006,17],[2,3,10041,10002,10028],[8,10004,10036,2,10005,10028,10039],[10,10015,10028,2,10007,10036,10033],[3,10005,10004,10002,10025,8],[3,10007,10002,10006,17],[8,10007,10005,17,10015,10017,10018,10]]),
([sw0,sw1,sw2,sw13,sw3,sw22],[[2,10009,10010,10001,10000,10031],[3,10022,10019,4,10003,10000,10038],[2,30000,10011,1,10000],[8,10012,10000,7,10005,10019,10020],[10,10006,10000,7,10007,10037,10021],[2,3,10041,10001,10003],[2,10028],[2,10004,10001,10005,10009,10014],[2,10015,10001,10007,10029,10016],[2,4,10002],[3,10005,10003,4,10004,10022,10035],[3,10007,10003,4,10006,10030,10026],[2,10017,5,10005,6],[2,10015,0,10007,10],[8,10007,10005,10015,10017,10018]]),
([sw19,sw0,sw1,sw2,sw3,sw22],[[4,10000,10019,1,30000],[3,10028],[2,10003],[4,10004,10005,6,5],[4,10006,0,10007,11],[30000,10009,10010,2,10001,10000,10031,7],[3,30000,10019,4,10002,10000,10027],[8,10012,10000,7,10005,10019,30000,10020],[10,10006,10000,7,10007,10037,11,10021],[3,10002,2,10001,10032],[8,10004,10001,2,10005,10009,10014],[10,10015,10001,2,10007,10029,10016],[3,10005,8,4,10004,10002,10025],[3,10007,10002,4,10006,11],[8,10007,10005,11,10015,10017,10018,10]]),
([sw108,sw0,sw1,sw2,sw3,sw22],[[2,10000,10010,1,7],[2,10001],[2,3,10002],[2,10005,10004,6,5],[2,10007,0,10,30000],[2,7,10010,10028,10000,10052],[3,10022,10019,10003,10000,10038],[7,10012,10000,10005,10019,10020],[7,10006,10000,10007,10037,10021],[2,10028,10003,3,10032],[2,10004,10036,10005,10028,10039],[2,10015,10028,10007,10036,10033],[3,10005,10003,10004,10022,10035],[3,10007,10003,10006,10030,10026],[8,10007,10005,10015,10017,10018]]),
([sw0,sw49,sw1,sw2,sw3,sw22],[[5,10000,1,10019,30000],[8,10029,10010,2,10001,10000,10031],[30000,10022,10019,10003,10000,10038],[5,10000,10004,10019,30000,10013],[10,10006,10000,18,10007,10037,10021],[5,6,10028],[5,10003,3,10022,4],[2,10005],[5,10007,0,18,30000],[8,10002,10036,2,10003,10001,10032],[2,5,10053,10004,10001],[8,10015,10001,2,10007,10036,10033],[5,10017,10003,10004,10002,10025],[10,10007,10003,18,10006,10030,10026],[5,10007,10004,10015,10017,10018]]),
([sw0,sw1,sw2,sw3,sw47,sw22],[[2,10009,10010,10028,10000,10052],[30000,10022,10019,10003,10000,10038],[5,10012,10000,6,10005,10019,10020],[2,30000,1,10000],[10,10006,10000,10007,10037,10021],[2,10002,10028,10003,10009,10024],[2,5,10053,10028,10005],[2,10001],[2,10015,10028,10007,10064],[5,10005,10003,6,10012,10002,10035],[2,3,30000,10003,4],[10,10007,10003,10006,10030,10026],[2,6,10004],[5,10007,10005,6,10015,8],[2,0,10007,10,30000]]),
([sw48,sw0,sw1,sw2,sw3,sw22],[[6,10019,10000,1,8],[5,10001],[6,10002,3,10003,4],[2,10005],[6,10015,0,10007,8],[8,10009,10010,2,10028,10000,10052],[30000,10022,10019,10003,10000,10038],[5,8,10000,6,10004,10019,10013],[10,10006,10000,12,10007,10037,10021],[8,10002,10028,2,10003,10009,10024],[5,10004,2,10028,10039],[8,10015,10028,2,10007,10064],[5,10017,10003,6,10004,10002,10025],[10,10007,10003,12,10006,10030,10026],[5,10007,10004,6,10015,10017,10018]]),
([sw50,sw0,sw1,sw2,sw3,sw22],[[2,10000,10010,1,30000],[2,10028],[2,10003,10002,4,3],[2,5,10004],[2,10007,0,10015,10],[2,10029,10010,10001,10000,10031],[30000,10022,10019,10003,10000,10038],[5,10012,10000,10005,10019,10020],[10,10006,10000,10007,10037,10021],[2,10002,10036,10003,10001,10032],[2,10001,10005,5,10039],[2,10015,10001,10007,10036,10033],[5,10005,10003,10012,10002,10035],[10,10007,10003,10006,10030,10026],[5,10007,10005,10015,10]]),
([sw0,sw1,sw109,sw2,sw3,sw22],[[7,10009,10010,10001,10000,10031],[3,10000,1,10010,7],[3,10030,10019,10003,10000,10038],[5,10000,10005,10019,7,10020],[7,10006,10000,10007,10037,10021],[3,10001,2,10009,8],[3,10028,10003,10001,8,10032],[5,10017,10001,10005,10028,10039],[8,10015,10001,10007,10036,10033],[3,10002],[3,4,10004],[3,10007,0,19,30000],[3,5,10042,10005,10003],[3,10007,10003,10006,10030,10026],[5,10007,10005,10015,10017,10018]]),
([sw0,sw1,sw2,sw3,sw86,sw22],[[30000,10009,10010,7,10001,10000,8,10031],[3,10022,10019,4,10002,10000,10027],[5,10012,10000,6,10004,10019,10013],[4,30000,10037,1,10000],[11,10006,10000,7,10007,10037,10021],[3,10002,10028,4,10022,10001,10024],[5,10004,10001,6,10012,10028,10014],[4,30000,10036,2,10001],[11,10015,10001,8,10007,10036,10033],[3,5,10042,10002,4,10004],[4,10003],[3,10007,10002,4,10006,10065],[3,10005],[5,10007,10004,6,10015,10088],[4,10007,0,10006,11]]),
([sw110,sw0,sw1,sw2,sw3,sw22],[[3,10019,10000,1,7],[3,10028,10001,2,30000],[3,10003],[3,4,10004],[3,10007,0,10006,12],[7,10009,10010,10001,10000,10031],[3,10022,10019,10002,10000,10027],[5,7,10000,6,10005,10019,10020],[7,10006,10000,10007,10037,10021],[3,10002,10028,10022,10001,10024],[5,10017,10001,6,10005,10028,10039],[11,10015,10001,8,10007,10036,12,10033],[3,10005,10002,5,10025],[3,10007,10002,10006,10065],[5,10007,10005,6,10015,10017,10018]]),
([sw111,sw0,sw1,sw2,sw3,sw22],[[4,10000,10019,1,30000],[4,10001,10028,2,8],[4,10002],[3,10005],[4,10007,0,10015,11],[8,10009,10010,7,10001,10000,10031],[3,10030,10019,4,10003,10000,10038],[5,10012,10000,10004,10019,10013],[11,10006,10000,7,10007,10037,10021],[3,8,10028,4,10003,10001,10032],[5,10004,10001,10012,10028,10014],[8,10015,10001,10007,10036,10033],[3,10003,4,10004,5,10025],[3,10007,10003,4,10006,10030,10026],[5,10007,10004,10015,10088]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C7x0 : levelOK true s9_T s9_t 6 (s9_D6.map Prod.fst) ((s9_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C7x1 : levelOK true s9_T s9_t 6 (s9_D6.map Prod.fst) ((s9_D7.drop (1*16)).take 16) = true := by decide +kernel
theorem s9_I7 : LevelN true s9_T 7 s9_D7 := levelStep s9_B s9_W s9_I6 (chunks 16 s9_D7 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C7x0
  · exact s9_C7x1
  ))
noncomputable def s9_D8 : List StD := [
([sw0,sw1,sw2,sw3,sw22],[[30000,10009,10010,10001,10000,10031],[30000,10022,10019,10003,10000,10038],[30000,10012,10000,10005,10019,10020],[0,10006,10000,10007,10037,10021],[30000,10002,10028,10003,10001,10032],[30000,10004,10001,10005,10028,10039],[0,10015,10001,10007,10036,10033],[30000,10005,10003,10004,10002,10025],[0,10007,10003,10006,10030,10026],[0,10007,10005,10015,10017,10018]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s9_C8x0 : levelOK true s9_T s9_t 7 (s9_D7.map Prod.fst) ((s9_D8.drop (0*16)).take 16) = true := by decide +kernel
theorem s9_I8 : LevelN true s9_T 8 s9_D8 := levelStep s9_B s9_W s9_I7 (chunks 16 s9_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s9_C8x0
  ))
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_I8 (by decide +kernel)
def s10_T : Nat := 0xeae8eaa8eae8eaa8eae8eaa8eae8eaa8
def s10_R : List Nat := [0, 1, 2, 3, 4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,6,22)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xffff0000ffff0000ffff0000ffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,6,[0, 1, 2, 3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_S0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[(14,12),(5,4),(3,1),(3,2),(3,0),(14,10),(5,1),(5,0),(14,6),(9,1),(9,8),(9,0),(22,6),(19,18),(3,18),(19,2),(19,17),(19,1),(21,17),(21,1),(25,17),(9,17),(25,1)],[],[])
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGood s10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s10_D5 : List StD := []
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := by intro s h; cases h
noncomputable def s10_D6 : List StD := [
([sw0,sw1,sw2,sw3,sw22],[[0,10000,10001,10002,10003,10004],[0,10005,10003,10006,10001,10007],[0,10008,10003,10009,10010,10011],[0,10012,10003,10013,10014,10015],[0,10006,10002,10005,10000],[0,10009,10002,10008,10000],[0,10002,10012,10016,10017],[0,10009,10006,10008,10005],[0,10006,10012,10018,10019],[0,10012,10009,10020,10021,10022]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s10_C6x0 : levelOK true s10_T s10_t 5 (s10_D5.map Prod.fst) ((s10_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem s10_I6 : LevelN true s10_T 6 s10_D6 := levelStep s10_B s10_W s10_I5 (chunks 16 s10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s10_C6x0
  ))
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_I6 (by decide +kernel)
def s11_T : Nat := 0xfefefeeafefefeeafefefeeafefefeea
def s11_R : List Nat := [0, 1, 2, 3, 4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_S0 : SliceN true s11_R s11_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_S0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[(6,4),(1,0),(3,2),(1,2),(3,0),(6,2),(5,4),(1,4),(5,0),(10,2),(9,8),(1,8),(9,0),(18,2),(17,16),(1,16),(17,0),(12,8),(10,8),(6,0),(12,4),(10,0),(20,4),(18,16),(18,0),(12,0),(20,16),(20,0)],[],[])
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGood s11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s11_D4 : List StD := []
theorem s11_I4 : LevelN true s11_T 4 s11_D4 := by intro s h; cases h
noncomputable def s11_D5 : List StD := [
([sw0,sw1,sw2,sw3,sw22],[[10000,10001,0,10002,10003,10004],[10005,10001,0,10006,10007,10008],[10009,10001,0,10010,10011,10012],[10013,10001,0,10014,10015,10016],[10017,10018,10005,10000,10019],[10020,10000,10009,10018,10021],[10022,10000,10013,10023,10024],[10009,10005,10020,10017,10025],[10013,10005,10022,10026,10027],[10013,10009,0]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s11_C5x0 : levelOK true s11_T s11_t 4 (s11_D4.map Prod.fst) ((s11_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s11_I5 : LevelN true s11_T 5 s11_D5 := levelStep s11_B s11_W s11_I4 (chunks 16 s11_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s11_C5x0
  ))
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_I5 (by decide +kernel)
def s12_T : Nat := 0xeee8eaa8eee8eaa8eee8eaa8eee8eaa8
def s12_R : List Nat := [0, 1, 2, 3, 4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,6,22)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xffff0000ffff0000ffff0000ffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) s12_B s7_B s7_L (by decide +kernel)
theorem s12_S1 : SliceN true s12_R s12_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s12_B s2_B s2_L (by decide +kernel)
theorem s12_S2 : SliceN true s12_R s12_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s12_B s3_B s3_L (by decide +kernel)
theorem s12_S3 : SliceN true s12_R s12_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s12_B s4_B s4_L (by decide +kernel)
theorem s12_S4 : SliceN true s12_R s12_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s12_B s4_B s4_L (by decide +kernel)
theorem s12_S5 : SliceN true s12_R s12_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s12_B s1_B s1_L (by decide +kernel)
theorem s12_S6 : SliceN true s12_R s12_T (0x44444444444444444444444444444444,4,[2, 3, 4]) := mkSlice (w:=2) s12_B s0_B s0_L (by decide +kernel)
theorem s12_S7 : SliceN true s12_R s12_T (0xf0f00000f0f00000f0f00000f0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,6,[0, 1, 2, 3]),(0x55555555555555555555555555555555,5,[1, 2, 3, 4]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]),(0x44444444444444444444444444444444,4,[2, 3, 4]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0, 1, 3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_S0,s12_S1,s12_S2,s12_S3,s12_S4,s12_S5,s12_S6,s12_S7,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(1,2,3)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[(14,12),(5,4),(3,1),(3,2),(3,0),(14,10),(7,6),(7,4),(3,6),(5,1),(14,6),(9,1),(13,12),(13,4),(22,6),(21,20),(5,20),(21,4),(26,24),(19,17),(19,1),(5,12),(9,4),(14,8),(14,4),(26,10),(21,1),(21,17),(26,18),(5,0),(9,0),(25,1),(22,18),(9,8),(14,2),(26,2),(25,17),(3,18),(9,24),(22,4),(22,2),(19,18),(19,2),(11,2),(7,1),(22,20),(11,1),(5,8),(19,0),(22,0),(26,8),(26,0)],[],[[],[2]])
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGood s12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s12_D3 : List StD := []
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := by intro s h; cases h
noncomputable def s12_D4 : List StD := [
([sw0,sw112,sw2,sw3,sw22],[[10001,10002,10004],[10008,10009,10029],[10001,10011,10030],[10001,10016,10017],[10002,10005,10009],[10002,10010,10011],[10002,10014,10020],[10009,10010,10011],[10009,10014,10026],[10011,10025,10031]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s12_C4x0 : levelOK true s12_T s12_t 3 (s12_D3.map Prod.fst) ((s12_D4.drop (0*16)).take 16) = true := by decide +kernel
theorem s12_I4 : LevelN true s12_T 4 s12_D4 := levelStep s12_B s12_W s12_I3 (chunks 16 s12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s12_C4x0
  ))
noncomputable def s12_D5 : List StD := [
([sw0,sw1,sw62,sw3,sw86,sw22],[[10001,10002,10007],[10003],[10001,10021,10022],[10008,10009,10001],[10001,10016,10017],[10018,10002,10023],[10002,10010,10024],[10002,10000,10009],[10002,10014,10020],[4,10010,10005],[1,10009,10005],[10005,10014,10025],[10011],[10010,10025,10014],[10009,10014,10026]]),
([sw0,sw1,sw2,sw3,sw113,sw22],[[10001,10002,10007],[10008,10009,10001],[10001,10011,10013],[10003],[10001,10016,10017],[10002,10005,10009],[10002,10010,10011],[30000,10002,2],[10002,10014,10020],[10009,10010,10011],[10032],[10009,10014,10026],[10028],[10011,10025,10031],[0,10014,5]]),
([sw92,sw0,sw1,sw2,sw3,sw22],[[10033,10001,10003],[10000,10002],[10005,10009],[10011],[10025,10014],[10001,10002,10007],[10008,10009,10001],[10001,10033,10030],[10001,10016,10017],[10002,10005,10009],[10002,10000],[10002,10014,10020],[10009,10005,10034],[10009,10014,10026],[10014,10025,10035]]),
([sw0,sw1,sw2,sw3,sw14,sw22],[[10001,10003],[10003,10009,10029],[10003,10033,10043],[10001,10003],[10003,10037,10042],[10009,10005,10044],[10045,10000,10028],[10045,10000,10002],[10000,10014,10039],[10009,10005,10034],[10009,10005],[10009,10014,10026],[10011],[10014,10025,10035],[10014,10025]]),
([sw114,sw0,sw1,sw2,sw3,sw22],[[10001,10003],[10002],[10032],[10028],[10014,5,0],[10001,10003],[10003,10009,10029],[10003,10011,10030],[10003,10037,10042],[10009,10005,10044],[10011,10010,10046],[10000,10014,10039],[10009,10010,10011],[10009,10014,10026],[10011,10025,10031]]),
([sw19,sw0,sw1,sw3,sw86,sw22],[[10001,10003],[10002],[10010,10005,4],[10009,10005,2],[10014,10025,10005],[10001,10003],[10003,10047,10022],[10003,10009,10029],[10003,10037,10042],[10045,10010,10024],[10009,10023,10044],[10023,10014,10039],[10011],[10010,10025,10014],[10009,10014,10026]]),
([sw115,sw0,sw1,sw2,sw3,sw22],[[10001],[10002,10000],[10009,10005],[10011,10010],[0,10014,5],[10000,10002,10004],[10003,10009,10029],[10003,10011,10030],[10003,10037,10042],[10002,10005,10009],[10002,10010,10011],[10002,10014,10020],[10009,10010,10011],[10009,10014,10026],[10011,10025,10031]]),
([sw0,sw46,sw1,sw2,sw3,sw22],[[10003,10006],[10001,10002,10004],[10003,10009,10029],[10003,10011,10030],[10003,10037,10042],[10000],[10009,10005],[10011,10010],[0,10014,5],[10002,10005,10009],[10002,10010,10011],[10002,10014,10020],[10009,10010,10011],[10009,10014,10026],[10011,10025,10031]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s12_C5x0 : levelOK true s12_T s12_t 4 (s12_D4.map Prod.fst) ((s12_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s12_I5 : LevelN true s12_T 5 s12_D5 := levelStep s12_B s12_W s12_I4 (chunks 16 s12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s12_C5x0
  ))
noncomputable def s12_D6 : List StD := [
([sw0,sw1,sw2,sw62,sw3,sw22],[[10000,10001,10002,10006,10007],[1,10008,10001,10009,3],[1,3,10003],[10010,10001,10011,10012,10013],[10014,10001,1,10015,10016,10017],[10009,10002,6,10000,3],[6,10018,2,10002],[10011,10002,10010,10000],[6,10002,10014,10019,10020],[1,10005],[10011,10009,10010,30000,3],[10025,10009,10014,10027,10026],[10028,4,10011,30000],[10025,0,10014,5],[10014,10011,10025,10036,10031]]),
([sw0,sw1,sw2,sw3,sw116],[[1,10000,10016,10002,10037],[1,10005,10037,10009,10016],[1,10010,10037,10011,10038],[0,10003],[6,10009,10002,10005,10000],[6,10011,10002,10010,10000],[5,6,10000,10014,10002,10039],[7,10011,10009,10010,10005],[5,10025,10005,10014,10009,10040],[5,10014,10010,10025,10011,10035]]),
([sw19,sw0,sw1,sw2,sw3,sw22],[[10001,1,10003,6],[3,2,10002],[2,10005],[10011,4,10028,30000],[10014,0,10025,5],[10000,10001,2,10003,6],[3,10003,10009,10001,6,10029],[10010,10003,10011,10033,10030],[10014,10003,6,10041,10037,10042],[10009,3,2,10000,10044],[10011,10045,10010,10000,10024],[2,10000,10014,10045,10039],[10011,10009,10010,30000,3],[10025,10009,10014,10027,10026],[10014,10011,10025,10036,10031]]),
([sw117,sw0,sw1,sw2,sw3],[[5,10001,10014,10042,10003,6],[0,10002],[5,10009,10025,10005,10014,10040],[5,10011,10014,10010,10025,10035],[2,10039,10001,10020,10003,10048],[6,10005,10003,10009,10001,10029],[6,10010,10003,10011,10033,10030],[2,10009,10020,10005,10039,10049],[2,10011,10020,10010,10050,10051],[7,10011,10009,10010,10005]]),
([sw0,sw1,sw2,sw3,sw86,sw22],[[10000,10001,10002,10003,10004],[10005,10003,30000,10001,3],[10010,10003,30001,10033,10013,4],[1,10003,30000,10001],[10014,10003,7,10041,10037,10042,8],[3,10002,10005,10000,30000,10023],[4,10002,10010,10000,30001,10024],[30000,10002,2,10000],[8,10002,10014,10019,7,10020],[3,10005,10010,4],[3,4,10009],[10025,10005,10014,7,3],[3,10011],[10014,10010,10025,7,4],[8,0,10014,5,7]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s12_C6x0 : levelOK true s12_T s12_t 5 (s12_D5.map Prod.fst) ((s12_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem s12_I6 : LevelN true s12_T 6 s12_D6 := levelStep s12_B s12_W s12_I5 (chunks 16 s12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s12_C6x0
  ))
noncomputable def s12_D7 : List StD := [
([sw0,sw1,sw2,sw3,sw22],[[1,10000,10001,2,10002,10003,10004,6],[1,10005,10003,30000,10009,10001,10029,3],[1,10010,10003,30001,10011,10033,10030,4],[0,10014,10003,30000,10041,10037,10042],[3,10009,10002,2,10005,10000,30000],[4,10011,10002,2,10010,10000,30001],[0,10002,10014,10019,30000,10020],[3,10011,10009,30000,10010,10005,4],[0,10025,10009,10014,10027,10026],[0,10014,10011,10025,10036,10031]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s12_C7x0 : levelOK true s12_T s12_t 6 (s12_D6.map Prod.fst) ((s12_D7.drop (0*16)).take 16) = true := by decide +kernel
theorem s12_I7 : LevelN true s12_T 7 s12_D7 := levelStep s12_B s12_W s12_I6 (chunks 16 s12_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s12_C7x0
  ))
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_I7 (by decide +kernel)
def s13_T : Nat := 0xfeeefeeafeeefeeafeeefeeafeeefeea
def s13_R : List Nat := [0, 1, 2, 3, 4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0x55555555555555555555555555555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1, 2, 3, 4])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_S0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[(6,4),(1,0),(3,2),(1,2),(3,0),(6,2),(5,4),(1,4),(5,0),(10,2),(9,8),(1,8),(9,0),(18,2),(17,16),(1,16),(17,0),(12,8),(10,8),(6,0),(12,4),(10,0),(18,16),(18,0),(12,0),(28,24),(12,24),(28,20),(12,20)],[],[])
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGood s13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s13_D4 : List StD := []
theorem s13_I4 : LevelN true s13_T 4 s13_D4 := by intro s h; cases h
noncomputable def s13_D5 : List StD := [
([sw0,sw1,sw2,sw3,sw22],[[10000,10001,0,10002,10003,10004],[10005,10001,0,10006,10007,10008],[10009,10001,0,10010,10011,10012],[10013,10001,0,10014,10015,10016],[10017,10018,10005,10000,10019],[10020,10000,10009,10018,10021],[0,10000,10013,10022,10023],[10009,10005,10020,10017,10024],[10013,10005,0,10025,10026],[10013,10009,0,10027,10028]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s13_C5x0 : levelOK true s13_T s13_t 4 (s13_D4.map Prod.fst) ((s13_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s13_I5 : LevelN true s13_T 5 s13_D5 := levelStep s13_B s13_W s13_I4 (chunks 16 s13_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s13_C5x0
  ))
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_I5 (by decide +kernel)
def s14_T : Nat := 0xfeeaeaa8feeaeaa8feeaeaa8feeaeaa8
def s14_R : List Nat := [0, 1, 2, 3, 4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (0x55555555555555555555555555555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) s14_B s6_B s6_L (by decide +kernel)
theorem s14_S1 : SliceN true s14_R s14_T (0x33333333333333333333333333333333,6,[0, 2, 3, 4]) := mkSlice (w:=0) s14_B s7_B s7_L (by decide +kernel)
theorem s14_S2 : SliceN true s14_R s14_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) s14_B s7_B s7_L (by decide +kernel)
theorem s14_S3 : SliceN true s14_R s14_T (0xff00ff00ff00ff00ff00ff00ff00ff,6,[0, 1, 2, 4]) := mkSlice (w:=0) s14_B s7_B s7_L (by decide +kernel)
theorem s14_S4 : SliceN true s14_R s14_T (0xffff0000ffff0000ffff0000ffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) s14_B s7_B s7_L (by decide +kernel)
theorem s14_S5 : SliceN true s14_R s14_T (0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) s14_B s3_B s3_L (by decide +kernel)
theorem s14_S6 : SliceN true s14_R s14_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s14_B s3_B s3_L (by decide +kernel)
theorem s14_S7 : SliceN true s14_R s14_T (0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s14_B s3_B s3_L (by decide +kernel)
theorem s14_S8 : SliceN true s14_R s14_T (0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s14_B s3_B s3_L (by decide +kernel)
theorem s14_S9 : SliceN true s14_R s14_T (0x44444444444444444444444444444444,4,[2, 3, 4]) := mkSlice (w:=2) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(0x55555555555555555555555555555555,7,[1, 2, 3, 4]),(0x33333333333333333333333333333333,6,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0, 1, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0, 1, 2, 4]),(0xffff0000ffff0000ffff0000ffff,6,[0, 1, 2, 3]),(0xcccccccccccccccccccccccccccccccc,5,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0, 1, 2, 4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0, 1, 2, 3]),(0x44444444444444444444444444444444,4,[2, 3, 4])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_S0,s14_S1,s14_S2,s14_S3,s14_S4,s14_S5,s14_S6,s14_S7,s14_S8,s14_S9,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(3,[(1,1,2)]),(1,[(1,2,3)]),(4,[(1,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[(14,12),(5,4),(3,1),(3,2),(3,0),(14,10),(5,1),(5,0),(14,6),(9,1),(9,8),(9,0),(22,6),(17,1),(17,16),(17,0),(7,2),(22,20),(14,4),(22,4),(22,18),(14,2),(22,2),(25,8),(26,18),(26,10),(28,12),(11,10)],[],[[],[3,2,3,2,1,3,2,3,2,1,2,3],[3,2,3,1],[3,2,3,2,1,2],[3,2,3,2,1],[3,2,3,2,1,3,2,3,1]])
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGood s14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s14_D4 : List StD := []
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := by intro s h; cases h
noncomputable def s14_D5 : List StD := [
([sw0,sw1,sw2,sw118,sw3,sw22],[[10001,10002,10004],[10003,10006,10007],[10003,10027],[10003,10009,10011],[10003,10013,10015],[10002,10005,10006],[10002,10000],[10002,10000,10009],[10002,10025,10013],[10006,10005],[10006,10005,10009],[10006,10026,10013],[10009,10024,10008],[10013,10025,10012],[10009,10025,10013]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s14_C5x0 : levelOK true s14_T s14_t 4 (s14_D4.map Prod.fst) ((s14_D5.drop (0*16)).take 16) = true := by decide +kernel
theorem s14_I5 : LevelN true s14_T 5 s14_D5 := levelStep s14_B s14_W s14_I4 (chunks 16 s14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s14_C5x0
  ))
noncomputable def s14_D6 : List StD := [
([sw0,sw1,sw2,sw13,sw3,sw22,sw119],[[10001,10003],[10003,10001,10016],[10010,10003],[10003,10010],[10003,10014,10023],[10003,10010],[11,10000,10005],[10002],[10017,10000,10024],[10000,10025,10026],[1,10000,5],[10006],[10020,10005],[10005,10026,10025],[2,10005,6],[3,10024,7],[4,10025,8],[30000,5,7],[10,10024,10025],[10009],[10013]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s14_C6x0 : levelOK true s14_T s14_t 5 (s14_D5.map Prod.fst) ((s14_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem s14_I6 : LevelN true s14_T 6 s14_D6 := levelStep s14_B s14_W s14_I5 (chunks 16 s14_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s14_C6x0
  ))
noncomputable def s14_D7 : List StD := [
([sw0,sw1,sw2,sw13,sw3,sw22],[[1,10000,10001,5,10003],[2,10005,10003,6,10001,10016],[5,0,10010,10003,9],[9,10008,10003,10009,10010,10011],[9,10012,10003,10013,10014,10015],[1,10000,10005,2],[1,2,10002],[1,10009,10017,10008,10000,10018],[1,10013,10000,10012,10017,10019],[1,10006],[2,10009,10020,10008,10005,10021],[2,10013,10005,10012,10020,10022],[5,10009,3,10008,7],[5,10013,4,10012,8],[10,10013,10009,30000,10025,10024,12]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s14_C7x0 : levelOK true s14_T s14_t 6 (s14_D6.map Prod.fst) ((s14_D7.drop (0*16)).take 16) = true := by decide +kernel
theorem s14_I7 : LevelN true s14_T 7 s14_D7 := levelStep s14_B s14_W s14_I6 (chunks 16 s14_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s14_C7x0
  ))
noncomputable def s14_D8 : List StD := [
([sw0,sw1,sw2,sw3,sw22],[[0,10000,10001,10002,10003,10004],[0,10005,10003,10006,10001,10007],[0,10008,10003,10009,10010,10011],[0,10012,10003,10013,10014,10015],[1,10006,10002,30000,10005,10000,2],[1,10009,10002,30004,10008,10000,3],[1,10013,10002,30002,10012,10017,4],[2,10009,10006,30005,10008,10005,3],[2,10013,10006,30001,10012,10020,4],[3,10013,10009,30003,10025,10024,4]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s14_C8x0 : levelOK true s14_T s14_t 7 (s14_D7.map Prod.fst) ((s14_D8.drop (0*16)).take 16) = true := by decide +kernel
theorem s14_I8 : LevelN true s14_T 8 s14_D8 := levelStep s14_B s14_W s14_I7 (chunks 16 s14_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s14_C8x0
  ))
theorem s14_L : LowN true s14_R s14_T 9 := lowSearch s14_B s14_I8 (by decide +kernel)
def s15_T : Nat := 0xfeeefae8feeefae8feeefae8feeefae8
def s15_R : List Nat := [0, 1, 2, 3, 4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
theorem s15_S0 : SliceN true s15_R s15_T (0x33333333333333333333333333333333,5,[0, 2, 3, 4]) := mkSlice (w:=0) s15_B s5_B s5_L (by decide +kernel)
theorem s15_S1 : SliceN true s15_R s15_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 4, 3]) := mkSlice (w:=0) s15_B s5_B s5_L (by decide +kernel)
theorem s15_S2 : SliceN true s15_R s15_T (0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) s15_B s1_B s1_L (by decide +kernel)
theorem s15_S3 : SliceN true s15_R s15_T (0xffff0000ffff0000ffff0000ffff,5,[0, 2, 1, 3]) := mkSlice (w:=0) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0, 2, 3, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0, 1, 4, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0, 1, 2, 4]),(0xffff0000ffff0000ffff0000ffff,5,[0, 2, 1, 3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_S0,s15_S1,s15_S2,s15_S3,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[(6,4),(5,4),(3,1),(3,2),(3,0),(6,2),(5,1),(5,0),(12,4),(9,1),(9,8),(9,0),(18,2),(17,1),(17,16),(17,0),(6,0),(26,24),(18,24),(18,16),(18,0),(12,8),(12,0),(28,24),(12,24),(26,10),(28,20),(18,10)],[],[])
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGood s15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def s15_D5 : List StD := []
theorem s15_I5 : LevelN true s15_T 5 s15_D5 := by intro s h; cases h
noncomputable def s15_D6 : List StD := [
([sw0,sw1,sw2,sw3,sw22],[[0,10000,10001,10002,10003,10004],[1,10005,10003,10006,10001,10007],[2,10008,10003,10009,10010,10011],[3,10012,10003,10013,10014,10015],[0,10006,10002,10005,10000,10016],[0,10009,10002,10017,10018],[0,10013,10002,10012,10019,10020],[1,10009,10006,10008,10021,10022],[1,10013,10006,10023,10024],[2,10013,10009,10025,10026,10027]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem s15_C6x0 : levelOK true s15_T s15_t 5 (s15_D5.map Prod.fst) ((s15_D6.drop (0*16)).take 16) = true := by decide +kernel
theorem s15_I6 : LevelN true s15_T 6 s15_D6 := levelStep s15_B s15_W s15_I5 (chunks 16 s15_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s15_C6x0
  ))
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_I6 (by decide +kernel)
def stop_T : Nat := 0xfeeefae8feeaeaa8feeefae8feeaeaa8
def stop_R : List Nat := [0, 1, 2, 3, 4, 5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17),(5,6,38)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
theorem stop_S0 : SliceN true stop_R stop_T (0x55555555555555555555555555555555,9,[1, 2, 3, 4, 5]) := mkSlice (w:=0) stop_B s9_B s9_L (by decide +kernel)
theorem stop_S1 : SliceN true stop_R stop_T (0xffffffff00000000ffffffff,9,[0, 1, 2, 3, 4]) := mkSlice (w:=0) stop_B s14_B s14_L (by decide +kernel)
theorem stop_S2 : SliceN true stop_R stop_T (0xff00ff00ff00ff00ff00ff00ff00ff,8,[0, 1, 2, 4, 5]) := mkSlice (w:=0) stop_B s12_B s12_L (by decide +kernel)
theorem stop_S3 : SliceN true stop_R stop_T (0xffff0000ffff0000ffff0000ffff,8,[0, 2, 1, 3, 5]) := mkSlice (w:=0) stop_B s12_B s12_L (by decide +kernel)
theorem stop_S4 : SliceN true stop_R stop_T (0x33333333333333333333333333333333,7,[0, 2, 3, 4, 5]) := mkSlice (w:=0) stop_B s10_B s10_L (by decide +kernel)
theorem stop_S5 : SliceN true stop_R stop_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0, 1, 4, 3, 5]) := mkSlice (w:=0) stop_B s10_B s10_L (by decide +kernel)
theorem stop_S6 : SliceN true stop_R stop_T (0x555555550000000055555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) stop_B s6_B s6_L (by decide +kernel)
theorem stop_S7 : SliceN true stop_R stop_T (0xffffffff00000000ffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) stop_B s15_B s15_L (by decide +kernel)
theorem stop_S8 : SliceN true stop_R stop_T (0xcccccccccccccccccccccccccccccccc,6,[0, 2, 4, 3, 5]) := mkSlice (w:=2) stop_B s11_B s11_L (by decide +kernel)
theorem stop_S9 : SliceN true stop_R stop_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]) := mkSlice (w:=4) stop_B s11_B s11_L (by decide +kernel)
theorem stop_S10 : SliceN true stop_R stop_T (0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0, 2, 1, 4, 5]) := mkSlice (w:=8) stop_B s13_B s13_L (by decide +kernel)
theorem stop_S11 : SliceN true stop_R stop_T (0xffff0000ffff0000ffff0000ffff0000,6,[0, 1, 2, 3, 5]) := mkSlice (w:=16) stop_B s13_B s13_L (by decide +kernel)
theorem stop_S12 : SliceN true stop_R stop_T (0x333333330000000033333333,6,[0, 2, 3, 4]) := mkSlice (w:=0) stop_B s7_B s7_L (by decide +kernel)
theorem stop_S13 : SliceN true stop_R stop_T (0xf0f0f0f000000000f0f0f0f,6,[0, 1, 3, 4]) := mkSlice (w:=0) stop_B s7_B s7_L (by decide +kernel)
theorem stop_S14 : SliceN true stop_R stop_T (0xff00ff0000000000ff00ff,6,[0, 1, 2, 4]) := mkSlice (w:=0) stop_B s7_B s7_L (by decide +kernel)
theorem stop_S15 : SliceN true stop_R stop_T (0xffff000000000000ffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) stop_B s7_B s7_L (by decide +kernel)
theorem stop_S16 : SliceN true stop_R stop_T (0x44444444444444444444444444444444,5,[2, 4, 3, 5]) := mkSlice (w:=2) stop_B s1_B s1_L (by decide +kernel)
theorem stop_S17 : SliceN true stop_R stop_T (0x50505050505050505050505050505050,5,[1, 3, 4, 5]) := mkSlice (w:=4) stop_B s1_B s1_L (by decide +kernel)
theorem stop_S18 : SliceN true stop_R stop_T (0x550055005500550055005500550055,5,[1, 2, 4, 5]) := mkSlice (w:=0) stop_B s2_B s2_L (by decide +kernel)
theorem stop_S19 : SliceN true stop_R stop_T (0xcc00cc00cc00cc00cc00cc00cc00cc,5,[0, 2, 4, 5]) := mkSlice (w:=2) stop_B s3_B s3_L (by decide +kernel)
theorem stop_S20 : SliceN true stop_R stop_T (0xf000f000f000f000f000f000f000f,5,[0, 1, 4, 5]) := mkSlice (w:=0) stop_B s4_B s4_L (by decide +kernel)
theorem stop_S21 : SliceN true stop_R stop_T (0x55005500550055005500550055005500,5,[2, 1, 4, 5]) := mkSlice (w:=8) stop_B s5_B s5_L (by decide +kernel)
theorem stop_S22 : SliceN true stop_R stop_T (0x3333000033330000333300003333,5,[0, 2, 3, 5]) := mkSlice (w:=0) stop_B s4_B s4_L (by decide +kernel)
theorem stop_S23 : SliceN true stop_R stop_T (0xf0f00000f0f00000f0f00000f0f0,5,[0, 1, 3, 5]) := mkSlice (w:=4) stop_B s3_B s3_L (by decide +kernel)
theorem stop_S24 : SliceN true stop_R stop_T (0xff000000ff000000ff000000ff,5,[0, 1, 2, 5]) := mkSlice (w:=0) stop_B s4_B s4_L (by decide +kernel)
theorem stop_S25 : SliceN true stop_R stop_T (0x55550000555500005555000055550000,5,[1, 2, 3, 5]) := mkSlice (w:=16) stop_B s5_B s5_L (by decide +kernel)
theorem stop_S26 : SliceN true stop_R stop_T (0xcccccccc00000000cccccccc,5,[0, 2, 3, 4]) := mkSlice (w:=2) stop_B s3_B s3_L (by decide +kernel)
theorem stop_S27 : SliceN true stop_R stop_T (0xf0f0f0f000000000f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) stop_B s3_B s3_L (by decide +kernel)
theorem stop_S28 : SliceN true stop_R stop_T (0xff00ff0000000000ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) stop_B s3_B s3_L (by decide +kernel)
theorem stop_S29 : SliceN true stop_R stop_T (0xffff000000000000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) stop_B s3_B s3_L (by decide +kernel)
theorem stop_S30 : SliceN true stop_R stop_T (0x33333333000000003333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) stop_B s5_B s5_L (by decide +kernel)
theorem stop_S31 : SliceN true stop_R stop_T (0xf0f0f0f000000000f0f0f0f00000000,5,[0, 1, 4, 3]) := mkSlice (w:=32) stop_B s5_B s5_L (by decide +kernel)
theorem stop_S32 : SliceN true stop_R stop_T (0xff00ff0000000000ff00ff00000000,5,[0, 1, 2, 4]) := mkSlice (w:=32) stop_B s1_B s1_L (by decide +kernel)
theorem stop_S33 : SliceN true stop_R stop_T (0xffff000000000000ffff00000000,5,[0, 2, 1, 3]) := mkSlice (w:=32) stop_B s1_B s1_L (by decide +kernel)
theorem stop_S34 : SliceN true stop_R stop_T (0x440044004400440044004400440044,4,[2, 4, 5]) := mkSlice (w:=2) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S35 : SliceN true stop_R stop_T (0x5050000050500000505000005050,4,[1, 3, 5]) := mkSlice (w:=4) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S36 : SliceN true stop_R stop_T (0x444444440000000044444444,4,[2, 3, 4]) := mkSlice (w:=2) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S37 : SliceN true stop_R stop_T (0x505050500000000050505050,4,[1, 3, 4]) := mkSlice (w:=4) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S38 : SliceN true stop_R stop_T (0x550055000000000055005500,4,[1, 2, 4]) := mkSlice (w:=8) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S39 : SliceN true stop_R stop_T (0x55555555000000005555555500000000,4,[1, 2, 3, 4]) := mkSlice (w:=32) stop_B s8_B s8_L (by decide +kernel)
theorem stop_S40 : SliceN true stop_R stop_T (0xf000f00000000000f000f00000000,4,[0, 1, 4]) := mkSlice (w:=32) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S41 : SliceN true stop_R stop_T (0x3333000000000000333300000000,4,[0, 2, 3]) := mkSlice (w:=32) stop_B s0_B s0_L (by decide +kernel)
theorem stop_S42 : SliceN true stop_R stop_T (0xff00000000000000ff00000000,4,[0, 1, 2]) := mkSlice (w:=32) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,9,[1, 2, 3, 4, 5]),(0xffffffff00000000ffffffff,9,[0, 1, 2, 3, 4]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[0, 1, 2, 4, 5]),(0xffff0000ffff0000ffff0000ffff,8,[0, 2, 1, 3, 5]),(0x33333333333333333333333333333333,7,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0, 1, 4, 3, 5]),(0x555555550000000055555555,7,[1, 2, 3, 4]),(0xffffffff00000000ffffffff00000000,7,[0, 1, 2, 3, 4]),(0xcccccccccccccccccccccccccccccccc,6,[0, 2, 4, 3, 5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0, 1, 3, 4, 5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0, 2, 1, 4, 5]),(0xffff0000ffff0000ffff0000ffff0000,6,[0, 1, 2, 3, 5]),(0x333333330000000033333333,6,[0, 2, 3, 4]),(0xf0f0f0f000000000f0f0f0f,6,[0, 1, 3, 4]),(0xff00ff0000000000ff00ff,6,[0, 1, 2, 4]),(0xffff000000000000ffff,6,[0, 1, 2, 3]),(0x44444444444444444444444444444444,5,[2, 4, 3, 5]),(0x50505050505050505050505050505050,5,[1, 3, 4, 5]),(0x550055005500550055005500550055,5,[1, 2, 4, 5]),(0xcc00cc00cc00cc00cc00cc00cc00cc,5,[0, 2, 4, 5]),(0xf000f000f000f000f000f000f000f,5,[0, 1, 4, 5]),(0x55005500550055005500550055005500,5,[2, 1, 4, 5]),(0x3333000033330000333300003333,5,[0, 2, 3, 5]),(0xf0f00000f0f00000f0f00000f0f0,5,[0, 1, 3, 5]),(0xff000000ff000000ff000000ff,5,[0, 1, 2, 5]),(0x55550000555500005555000055550000,5,[1, 2, 3, 5]),(0xcccccccc00000000cccccccc,5,[0, 2, 3, 4]),(0xf0f0f0f000000000f0f0f0f0,5,[0, 1, 3, 4]),(0xff00ff0000000000ff00ff00,5,[0, 1, 2, 4]),(0xffff000000000000ffff0000,5,[0, 1, 2, 3]),(0x33333333000000003333333300000000,5,[0, 2, 3, 4]),(0xf0f0f0f000000000f0f0f0f00000000,5,[0, 1, 4, 3]),(0xff00ff0000000000ff00ff00000000,5,[0, 1, 2, 4]),(0xffff000000000000ffff00000000,5,[0, 2, 1, 3]),(0x440044004400440044004400440044,4,[2, 4, 5]),(0x5050000050500000505000005050,4,[1, 3, 5]),(0x444444440000000044444444,4,[2, 3, 4]),(0x505050500000000050505050,4,[1, 3, 4]),(0x550055000000000055005500,4,[1, 2, 4]),(0x55555555000000005555555500000000,4,[1, 2, 3, 4]),(0xf000f00000000000f000f00000000,4,[0, 1, 4]),(0x3333000000000000333300000000,4,[0, 2, 3]),(0xff00000000000000ff00000000,4,[0, 1, 2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_S0,stop_S1,stop_S2,stop_S3,stop_S4,stop_S5,stop_S6,stop_S7,stop_S8,stop_S9,stop_S10,stop_S11,stop_S12,stop_S13,stop_S14,stop_S15,stop_S16,stop_S17,stop_S18,stop_S19,stop_S20,stop_S21,stop_S22,stop_S23,stop_S24,stop_S25,stop_S26,stop_S27,stop_S28,stop_S29,stop_S30,stop_S31,stop_S32,stop_S33,stop_S34,stop_S35,stop_S36,stop_S37,stop_S38,stop_S39,stop_S40,stop_S41,stop_S42,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(0,[(0,0,1)]),(0,[(1,2,3),(0,0,1)]),(0,[(1,0,1)]),(1,[(1,1,2)]),(0,[(1,0,1),(2,5,4)]),(0,[(2,0,1)]),(2,[(2,1,2)]),(0,[(3,0,1)]),(3,[(2,1,2)]),(0,[(1,0,2)]),(3,[(1,2,3),(0,5,1)]),(3,[(1,2,3)]),(0,[(1,0,2),(1,1,3)]),(2,[(1,2,3),(0,5,1)]),(2,[(1,2,3)]),(1,[(1,2,4),(1,1,3)]),(0,[(1,0,2),(2,1,3)]),(13,[(1,1,2)]),(1,[(1,1,3)]),(0,[(1,0,2),(2,5,4)]),(0,[(2,0,2)]),(0,[(1,1,3),(2,0,2)]),(12,[(1,1,3)]),(0,[(2,0,2),(2,1,3)]),(0,[(1,0,3)]),(5,[(1,1,2)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,3)]),(2,[(2,1,3)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(5,[(2,1,2)]),(12,[(2,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(3,[(2,1,3)]),(0,[(1,1,3)]),(1,[(1,2,4)]),(0,[(1,1,3),(2,5,4)]),(0,[(2,1,3)]),(0,[(1,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[(14,12),(5,4),(3,1),(3,2),(3,0),(14,10),(5,1),(5,0),(14,6),(9,1),(9,8),(9,0),(22,6),(17,1),(17,16),(17,0),(38,6),(35,34),(3,34),(35,2),(7,6),(26,24),(28,24),(44,12),(35,33),(35,1),(50,18),(37,33),(37,1),(26,10),(49,33),(49,1),(22,20),(22,18),(26,18),(41,33),(41,1),(44,42),(25,8),(28,20),(26,16),(28,12),(26,8),(28,16),(28,8),(50,42),(60,52),(58,42),(7,2),(14,4),(22,4),(38,36),(38,4),(14,2),(22,2),(38,34),(38,2),(11,2),(14,8),(26,2),(44,36),(44,4),(11,1),(13,1),(19,2),(50,34),(50,2),(19,1),(21,1),(35,0),(44,8),(37,0),(38,0),(50,16),(50,0),(44,0),(7,1),(13,4),(28,4),(21,4),(50,56),(58,56),(5,16),(17,4),(44,56),(50,36),(26,4),(50,4),(25,1),(5,2),(3,4),(3,6),(5,8),(50,48),(57,1),(22,16),(22,0),(54,4),(28,0),(60,4),(54,20),(3,8),(9,2),(13,2),(25,2),(44,34),(28,2),(44,2),(14,0),(46,2),(26,0),(58,2),(50,8),(60,56),(58,8),(60,16),(41,0),(5,36),(37,4),(49,0),(5,6),(25,56),(50,10),(19,18),(5,20),(3,18),(13,12),(3,10),(5,12),(58,10),(60,20),(38,52),(38,42),(44,40),(9,40),(9,10),(21,6),(9,12),(11,6),(7,4),(3,16),(17,2),(46,10),(44,10),(60,8)],[],[[]])
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGood stop_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def stop_D5 : List StD := []
theorem stop_I5 : LevelN true stop_T 5 stop_D5 := by intro s h; cases h
noncomputable def stop_D6 : List StD := [
([sw32,sw0,sw1,sw99,sw3,sw120,sw121],[[10001,10003],[10041,10012,10002],[10033,10012,10084],[10012,10008,10009],[10006,10012,5],[10012,10016,10026],[10001,10003],[10003,10020],[10003,10010,10057],[10003,10006,10007],[10003,10018,10019],[10021,10000,10050],[10085,10008,10086],[10006,10000,10067],[10000,10016,10087],[10033,10008,10078],[10005],[10033,10016,10026],[10006,10008,10088],[10008,10023,10016],[10006,10016,10028]]),
([sw0,sw1,sw99,sw122,sw3,sw22,sw121],[[10089,10003,10090],[10003,10091,10048],[10014,10006,10007],[10003,10092,10057],[10003,10013,10015],[10003,10018,10019],[10021,10005,10058],[10006,10000,10002],[10093,10008,10000],[10013,10012,10067],[10000,10016,10023],[10033],[10034,10008,10053],[10013,10012,10054],[10005,10016,10056],[10006,10008,10009],[10006,10012,10013],[10006,10016,10028],[10013,10041,10088],[10008,10023,10016],[10013,10026,10031]]),
([sw123,sw0,sw1,sw2,sw3,sw22,sw124],[[10019,10003,10001],[10052,10016,10000],[10006,10016,10033],[10061,10008],[10066,10026,10016],[10016,10026],[10001,10003],[10003,10006,10007],[10003,10010,10057],[10003,10014,10064],[10001,10003],[10006,10052,10072],[10052,10008,10061],[10052,10029,10042],[10052,10073,10025],[10006,10061,10075],[10006,10033,10054],[10006,10005,10033],[10061,10029,10059],[10061,10034,10036],[10013]]),
([sw123,sw125,sw0,sw1,sw2,sw3,sw22],[[10016,12,7],[10019,10003,10001],[10052,10016,10000],[10006,10016,10033],[10061,10008],[10013,10012],[10001,10003],[10052,8,10025],[10005],[10061,10,10036],[10029],[10001,10003],[10003,10006,10007],[10003,10010,10057],[10003,10013,10015],[10006,10052,10072],[10052,10008,10061],[10013,10012,10074],[10006,10061,10075],[10006,10012,10013],[10013,10041,10094]]),
([sw32,sw100,sw0,sw1,sw3,sw120,sw121],[[10012,10084,10033],[10001,10003],[10050,10012,10000],[10078,10008],[10006,10012,8],[10012,10016,10026],[10001,10003],[10050,10033,10021],[10078,10034,10033],[10006,10005,8],[10016,10026,10033],[10001,10003],[10003,10010,10057],[10003,10006,10007],[10003,10018,10019],[10050,10008,10078],[10006,10050,10096],[10050,10016,10097],[10006,10078,10098],[10078,10023,10099],[10006,10016,10028]]),
([sw123,sw100,sw0,sw1,sw3,sw22,sw120],[[10016,10033,10026],[10019,10003,10001],[10052,10016,10000],[10061,10008],[10016,10012,10026],[10006,10016,26],[10001,10003],[10052,10033,10025],[10061,10034,10036],[10012,10033,10084],[10006,10005,8],[10001,10003],[10003,10010,10057],[10003,10082,10083],[10003,10006,10007],[10052,10008,10061],[10052,10012,10097],[10006,10052,10072],[10061,10041,10099],[10006,10061,10075],[10013]]),
([sw126,sw0,sw127,sw2,sw47,sw22,sw121],[[10003,10001],[10000,10008,10080],[10034,10008,10006],[10002,10008,4],[10008,10012,10013],[10008,10016,10023],[10003,10020],[10003,10001,10103],[10001,10002,10004],[10003,10014,10104],[10003,10018,10019],[10021,10000,10053],[10032],[10000,10012,10059],[10000,10016,10023],[10002,10033,10063],[10105,10012,10106],[10033,10016,10107],[10002,10012,10088],[10002,10016,10025],[10012,10026,10016]]),
([sw126,sw128,sw0,sw2,sw47,sw22,sw121],[[10008,10080,10000],[10003,10001],[10053,10008,10033],[10002,10008,9],[10059,10012,10008],[10008,10016,10023],[10003,10001],[10053,10000,10021],[10002,10000,9],[10059,10041,10000],[10016,10023,10000],[10003,10001,10053],[10001,10002,10004],[10003,10014,10059],[10003,10018,10019],[10002,10053,10108],[10053,10012,10059],[10053,10016,10109],[10002,10059,10110],[10002,10016,10025],[10059,10026,10111]]),
([sw129,sw128,sw0,sw2,sw3,sw47,sw22],[[10016,10000,10023],[10003,10001],[10056,10016,10058],[10016,10008,10023],[10002,10016,27],[10066,10012],[10003,10001],[10056,10000,10028],[10008,10000,10080],[10002,10000,9],[10066,10041,10031],[10003,10001,10056],[10003,10101,10102],[10001,10002,10004],[10003,10014,10066],[10056,10008,10109],[10002,10056,10072],[10056,10012,10066],[10009],[10066,10112,10111],[10002,10066,10074]]),
([sw129,sw126,sw0,sw1,sw2,sw47,sw22],[[10023,10008,10016],[10003,10001],[10023,10016,10000],[10109,10016,10053],[10009,10016,27],[10111,10012,10059],[10003,10001],[10000,10008,10080],[10109,10008,10028],[10009,10008,9],[10111,10012,10031],[10102,10003,10001],[10003,10001,10109],[10001,10009,10011],[10003,10014,10111],[10107,10070,10109],[10002],[10000,10111,10114],[10009,10109,10075],[10109,10012,10111],[10009,10111,10094]]),
([sw123,sw32,sw0,sw1,sw2,sw3,sw120],[[10026,10012,10016],[10019,10003,10001],[10097,10016,10050],[10026,10016,10033],[10099,10008,10078],[10013,10016,26],[10001,10003],[10097,10012,10025],[10033,10012,10084],[10099,10008,10036],[10013,10012,8],[10001,10003],[10003,10001],[10003,10010,10057],[10003,10013,10015],[10087,10097,10073],[10097,10008,10099],[10013,10097,10074],[10033,10099,10115],[10006],[10013,10099,10094]]),
([sw0,sw1,sw2,sw3,sw130,sw131,sw22],[[10001,10002,10004],[10003,10006,10007],[10003,10009,10011],[10003,10020],[10003,10018,10019],[10003,10013,10015],[10002,10000,10006],[10002,10008,10009],[10002,10000],[10002,10016,10025],[10002,10012,10013],[10006,10008,10009],[10006,10033,10005],[10006,10016,10026],[10006,10012,10013],[10009,10008],[10009,10023,10036],[10009,10041,10013],[1,10016,7],[10013,10012],[10013,10026,10016]]),
([sw123,sw0,sw1,sw2,sw3,sw130,sw22],[[10019,10003,10001],[10025,10016,10002],[10006,10016,10033],[10036,10008,10009],[7,10016,1],[10013,10012],[10001,10025,10069],[10003,10006,10007],[10003,10036,10116],[10003,10020],[10003,10013,10015],[10006,10000,10025],[10025,10008,10036],[10025,10000,10052],[10013,10012,10025],[10006,10008,10036],[10006,10033,10005],[10006,10012,10013],[10036,10008,10061],[10013,10041,10036],[10013,10012]]),
([sw0,sw1,sw2,sw3,sw130,sw22,sw132],[[10001,10002,10004],[10003,10006,10007],[10003,10009,10011],[10003,10020],[10003,10013,10015],[10003,10117,10118],[10002,10000,10006],[10002,10008,10009],[10002,10000],[10002,10012,10013],[10002,10016,10023],[10006,10008,10009],[10006,10033,10005],[10006,10012,10013],[10006,10016,10028],[10009,10008],[10009,10041,10013],[10009,10023,10016],[10013,10012],[1,10016,7],[10013,10026,10031]]),
([sw129,sw0,sw1,sw2,sw3,sw130,sw22],[[10003,10001],[10002,10016,10000],[10028,10016,10006],[10009,10008],[7,10016,1],[10031,10012,10013],[10001,10002,10004],[10003,10028,10071],[10003,10009,10011],[10003,10020],[10003,10031,10119],[10002,10000,10028],[10002,10008,10009],[10002,10000],[10002,10012,10031],[10009,10008,10028],[10028,10033,10056],[10028,10012,10031],[10009,10008],[10009,10041,10031],[10031,10012,10066]]),
([sw0,sw1,sw2,sw3,sw133,sw22,sw121],[[10120,10002,10020],[10091,10006,10020],[10020,10009,10008],[10003],[10020,10013,10012],[10020,10121,10016],[10002,10000,10006],[10002,10008,10009],[4,10002,10032],[10002,10012,10013],[10002,10016,10025],[10006,10008,10009],[5,10006,10005],[10006,10012,10013],[10006,10016,10028],[2,10009,10039],[10009,10041,10013],[10009,10023,10036],[3,10013,10029],[1,10016,7],[10013,10026,10031]]),
([sw134,sw0,sw1,sw2,sw3,sw22,sw121],[[10020],[10002,10000],[10006,10033,10005],[10009,10008],[10013,10012],[1,10016,7],[10001,10002,10004],[10003,10006,10007],[10003,10009,10011],[10003,10013,10015],[10003,10018,10019],[10002,10000,10006],[10002,10008,10009],[10002,10012,10013],[10002,10016,10025],[10006,10008,10009],[10006,10012,10013],[10006,10016,10028],[10009,10041,10013],[10009,10023,10036],[10013,10026,10031]]),
([sw0,sw1,sw2,sw3,sw130,sw22,sw135],[[10000,10002],[10033,10006],[10008,10009],[10018,10121],[10012,10013],[10003],[10002,10000,10006],[10002,10008,10009],[10002,10000],[10002,10012,10013],[10000,10002,10016],[10006,10008,10009],[10006,10033,10005],[10006,10012,10013],[10033,10006,10016],[10009,10008],[10009,10041,10013],[10008,10009],[10013,10012],[6,10016,7],[10012,10013]]),
([sw136,sw0,sw1,sw2,sw3,sw130,sw22],[[10018],[10002,10016,10023],[10006,10016,10026],[10009,10023,10016],[1,10016,39],[10013,10026,10016],[10001,10002,10004],[10003,10006,10007],[10003,10009,10011],[10003,10020],[10003,10013,10015],[10002,10000,10006],[10002,10008,10009],[10002,10000],[10002,10012,10013],[10006,10008,10009],[10006,10033,10005],[10006,10012,10013],[10009,10008],[10009,10041,10013],[10013,10012]]),
([sw0,sw1,sw2,sw3,sw137,sw130,sw22],[[10001,10002,10004],[10003,10006,10007],[10003,10009,10011],[10003,10121,10016],[10003,10020],[10003,10013,10015],[10002,10000,10006],[10002,10008,10009],[10002,10016,10023],[10002,10000],[10002,10012,10013],[10006,10008,10009],[10006,10016,10026],[10006,10033,10005],[10006,10012,10013],[10009,10023,10016],[10009,10008],[10009,10041,10013],[7],[10013,10026,10016],[10013,10012]]),
([sw138,sw0,sw1,sw2,sw3,sw130,sw22],[[10003,10020],[10002,10016,10000],[10006,10016,10033],[10009,10008],[1],[10013,10012],[10001,10002,10004],[10003,10006,10007],[10003,10009,10011],[10003,10020],[10003,10013,10015],[10002,10000,10006],[10002,10008,10009],[10002,10000,10052],[10002,10012,10013],[10006,10008,10009],[10006,10033,10056],[10006,10012,10013],[10009,10008,10061],[10009,10041,10013],[10013,10012,10066]]),
([sw129,sw139,sw0,sw1,sw2,sw3,sw22],[[10016,13,7],[10003,10001],[10002,10016,10000],[10056,10016,10005],[10009,10008],[10066,10012],[10003,10001],[10032],[10056,9,10028],[10039],[10066,11,10031],[10001,10002,10004],[10003,10001,10056],[10003,10009,10011],[10003,10014,10066],[10002,10056,10072],[10002,10008,10009],[10002,10066,10074],[10009,10008,10075],[10056,10012,10066],[10009,10122,10094]]),
([sw0,sw140,sw1,sw2,sw3,sw22,sw120],[[10001],[10052,10002,10003],[10003,10020],[10003,10009,10057],[10003,10123,10012],[10003,10020],[10052,10002],[10026,10016,10033],[10061,10009],[10016,10012,10026],[39,10016,26],[10002,10052],[10002,10008,10009],[10002,10012,10097],[10002,10052],[10009,10061],[10084,10033,10012],[10006],[10009,10041,10099],[10009,10061],[10013]]),
([sw0,sw1,sw2,sw3,sw22,sw141,sw120],[[10001,10002,10004],[10003,10001],[10003,10009,10011],[10003,10014,10079],[10003,10001],[10003,10001],[10002,10052],[10002,10008,10009],[10002,10012,10097],[10002,10052],[10002,10052],[10009,10061],[10084,10033,10012],[10033,10016,10026],[10005],[10009,10041,10099],[10009,10061],[10009,10061],[10012,10026,10016],[10029],[7]]),
([sw123,sw0,sw1,sw62,sw3,sw22,sw120],[[10001,10020],[10025,10016,10002],[10026,10016,10033],[10036,10008,10009],[10016,10012,10026],[10006,10016,36],[10001,10025,10052],[10003],[10001,10036,10061],[10001,10124,10083],[10091,10006,10001],[10073,10025],[10025,10008,10036],[10025,10012,10097],[10006,10052,10025],[10033,10036,10115],[10084,10012,10033],[16,10006,10005],[10036,10041,10099],[10006,10061,10036],[10013]]),
([sw123,sw0,sw1,sw2,sw3,sw116,sw120],[[10016,10123,10014],[10025,10016,10002],[10026,10016,10033],[10036,10008,10009],[10016,10012,10026],[10013,10016,36],[10052,10025],[10014,10124,10082],[10061,10036],[10003],[10125,10013,10014],[10025,10052],[10025,10008,10036],[10052,10025],[10013,10052,10025],[10036,10061],[10084,10012,10033],[10006],[10061,10036],[10013,10061,10036],[16,10013,10012]]),
([sw123,sw0,sw1,sw2,sw3,sw22,sw142],[[10001,10020],[10025,10016,10002],[10006,10016,10033],[10036,10008,10009],[10013,10012],[7,10016,26],[10001,10025,10052],[10091,10006,10001],[10001,10036,10061],[10001,10013,10079],[10003],[10006,10052,10025],[10025,10008,10036],[10013,10012,10025],[12,10025,8],[10006,10061,10036],[10006,10012,10013],[10005],[10013,10041,10036],[14,10036,10],[10029]]),
([sw123,sw143,sw0,sw1,sw2,sw3,sw22],[[7,10016,26],[10019,10003,10018],[10025,10016,10002],[10006,10016,10033],[10036,10008,10009],[10013,10012],[10001],[10025,10052],[10006,10033,10005],[10036,10061],[10013,10012],[10052,10025,10069],[10003,10006,10007],[10003,10036,10116],[10003,10013,10015],[10006,10052,10025],[10025,10008,10036],[10013,10012,10025],[10006,10061,10036],[10006,10012,10013],[10013,10041,10036]]),
([sw0,sw144,sw1,sw2,sw3,sw47,sw22],[[10003],[10001,10020],[10056,10006],[10001,10126,10008],[10001,10020],[10066,10013],[10023,10016,10000],[10056,10006],[10016,10008,10023],[39,10016,27],[10066,10013],[10006,10056],[10080,10000,10008],[10002],[10013,10066],[10006,10008,10109],[10006,10056],[10006,10012,10013],[10009],[10013,10122,10111],[10013,10066]]),
([sw0,sw1,sw2,sw3,sw145,sw47,sw22],[[10001,10003],[10003,10006,10007],[10003,10010,10057],[10001,10003],[10001,10003],[10003,10013,10015],[10006,10056],[10080,10000,10008],[10000,10016,10023],[10032],[10013,10066],[10006,10008,10109],[10006,10056],[10006,10056],[10006,10012,10013],[10008,10023,10016],[10039],[10013,10122,10111],[7],[10013,10066],[10013,10066]]),
([sw129,sw0,sw16,sw2,sw3,sw47,sw22],[[10003,10020],[10023,10016,10000],[10028,10016,10006],[10016,10008,10023],[10002,10016,37],[10031,10012,10013],[10001],[10003,10028,10056],[10003,10127,10102],[10120,10002,10003],[10003,10031,10066],[10070,10028],[10080,10008,10000],[17,10002,10000],[10000,10031,10114],[10028,10008,10109],[10002,10056,10028],[10028,10012,10031],[10009],[10031,10122,10111],[10002,10066,10031]]),
([sw129,sw0,sw1,sw2,sw106,sw47,sw22],[[10016,10126,10010],[10023,10016,10000],[10028,10016,10006],[10016,10008,10023],[10009,10016,37],[10031,10012,10013],[10010,10127,10101],[10056,10028],[10003],[10128,10009,10010],[10066,10031],[10028,10056],[10080,10008,10000],[10002],[10031,10066],[10056,10028],[10009,10056,10028],[10028,10012,10031],[17,10009,10008],[10066,10031],[10009,10066,10031]]),
([sw129,sw0,sw1,sw2,sw3,sw146,sw22],[[10003,10020],[10002,10016,10000],[10028,10016,10006],[10009,10008],[7,10016,27],[10031,10012,10013],[10120,10002,10003],[10003,10028,10056],[10003,10009,10057],[10001],[10003,10031,10066],[10002,10056,10028],[10002,10008,10009],[10032],[10002,10066,10031],[10009,10008,10028],[13,10028,9],[10028,10012,10031],[10039],[10009,10122,10031],[15,10031,11]]),
([sw129,sw98,sw0,sw1,sw2,sw3,sw22],[[7,10016,27],[10118,10001,10117],[10002,10016,10000],[10028,10016,10006],[10009,10008],[10031,10012,10013],[10003],[10002,10000],[10028,10056],[10009,10008],[10031,10066],[10001,10002,10004],[10056,10028,10071],[10001,10009,10011],[10066,10031,10119],[10002,10056,10028],[10002,10008,10009],[10002,10066,10031],[10009,10008,10028],[10028,10012,10031],[10009,10122,10031]]),
([sw123,sw0,sw1,sw2,sw122,sw3,sw22],[[10019,10003,10001],[10052,10016,10000],[10056,10016,10005],[10026,10016],[10061,10008],[10013,10012],[10001,10003],[10003,10001,10048],[10014,10003],[10003,10010,10057],[10003,10013,10015],[10073,10052,10058],[10073,10052,10025],[10052,10008,10061],[10013,10012,10074],[10006],[10034,10061,10053],[10013,10012,10054],[10034,10061,10036],[10013,10012],[10013,10041,10094]]),
([sw0,sw147,sw1,sw2,sw3,sw22,sw121],[[10010],[10001,10002,10003],[10003,10006,10048],[10003,10009,10057],[10003,10013,10064],[10003,10018,10019],[10021,10002,10000],[10022,10006,10033],[10034,10009],[10029,10013,10041],[10023,10016],[10002,10005,10006],[10002,10008,10009],[10002,10012,10013],[10002,10016,10025],[10006,10008,10009],[10006,10012,10013],[10006,10016,10028],[10009,10041,10013],[10009,10023,10036],[10013,10026,10031]]),
([sw148,sw0,sw1,sw2,sw3,sw22,sw121],[[10003],[10002,10032,10000],[10006,10005],[10009,10008],[10013,10012],[10023,10016],[10010,10002,10004],[10010,10006,10007],[10008,10009,10011],[10012,10013,10015],[10016,10134,10010],[10002,10005,10006],[10002,10008,10009],[10002,10012,10013],[10002,10016,10025],[10006,10008,10009],[10006,10012,10013],[10006,10016,10028],[10009,10041,10013],[10009,10023,10036],[10013,10026,10031]]),
([sw149,sw0,sw16,sw2,sw3,sw22,sw121],[[10135,10002,10003],[10021,10002,10000],[10002,10005,10006],[10002,10008,10009],[10002,10012,10013],[10002,10016,10025],[10001],[10003,10091,10089],[10003,10009,10057],[10003,10013,10136],[10003,10018,10019],[10021,10005,10032],[10032,10009,10049],[10041,10013,10050],[10023,10016,10052],[10009,10008,10063],[10013,10012,10054],[10005,10016,10056],[10009,10041,10013],[10009,10023,10036],[10013,10026,10031]]),
([sw149,sw0,sw1,sw62,sw3,sw22,sw121],[[10137,10006,10001],[10006,10032,10002],[10022,10006,10005],[10006,10008,10009],[10006,10012,10013],[10006,10016,10028],[10001,10091,10090],[10003],[10001,10009,10138],[10001,10013,10079],[10001,10117,10118],[10021,10005,10032],[10009,10008,10049],[10013,10012,10067],[10023,10016,10052],[10034,10009,10053],[10005,10013,10054],[10005,10016,10056],[10009,10041,10013],[10009,10023,10036],[10013,10026,10031]]),
([sw149,sw0,sw1,sw2,sw3,sw22,sw135],[[10134,10018],[10021,10032,10002],[10022,10005,10006],[10009,10008],[10013,10012],[10023,10016],[10032,10018,10117],[10005,10117,10018],[10008,10009],[10012,10013],[10003],[10021,10005,10032],[10009,10008,10049],[10013,10012,10067],[10023,10016,10052],[10009,10008,10063],[10013,10012,10054],[10005,10016,10056],[10009,10041,10013],[10008,10009],[10012,10013]]),
([sw0,sw127,sw150,sw2,sw3,sw22,sw121],[[10003,10120,10139],[10010,10002,10004],[10003,10090,10089],[10003,10009,10011],[10003,10140,10141],[10003,10018,10019],[10000],[10022,10033,10005],[10009,10008,10049],[10041,10012,10050],[10023,10016,10052],[10002,10033,10006],[10002,10008,10009],[10002,10012,10013],[10002,10016,10025],[10009,10008,10063],[10133,10012,10044],[10033,10016,10070],[10009,10041,10088],[10009,10023,10036],[10012,10026,10016]]),
([sw129,sw0,sw1,sw2,sw3,sw151,sw22],[[10003,10001],[10002,10016,10000],[10056,10016,10005],[10061,10023,10016],[10016,10023],[10066,10012],[10001,10002,10004],[10003,10001,10056],[10003,10010,10077],[10003,10001],[10003,10014,10066],[10002,10056,10072],[10002,10000,10049],[10002,10000],[10002,10066,10074],[10056,10070],[10056,10070,10028],[10056,10012,10066],[10009],[10066,10129,10078],[10066,10129,10031]]),
([sw129,sw0,sw1,sw150,sw2,sw3,sw22],[[10003,10001],[10052,10016,10023],[10023,10016],[10056,10016,10005],[10009,10008],[10066,10012],[10001,10003],[10010,10003],[10003,10001,10056],[10003,10009,10011],[10003,10014,10066],[10002],[10070,10056],[10009,10008,10049],[10041,10066,10050],[10070,10056,10028],[10009,10008],[10041,10066,10031],[10009,10008,10075],[10056,10012,10066],[10009,10122,10094]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x0 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x1 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C6x2 : levelOK true stop_T stop_t 5 (stop_D5.map Prod.fst) ((stop_D6.drop (2*16)).take 16) = true := by decide +kernel
theorem stop_I6 : LevelN true stop_T 6 stop_D6 := levelStep stop_B stop_W stop_I5 (chunks 16 stop_D6 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C6x0
  · exact stop_C6x1
  · exact stop_C6x2
  ))
noncomputable def stop_D7 : List StD := [
([sw0,sw1,sw2,sw3,sw47,sw22,sw152,sw121],[[10001,10003],[10003,10006,10007],[10003,10010,10057],[10001,10003],[10003,10014,10012],[10003,10020],[10003,10018,10019],[10006,10000,10033],[10080,10000,10008],[10002],[10000,10012,10041],[4,10000,8],[10000,10016,10023],[10006,10008,10034],[10006,10033],[10006,10012,10033],[10006,10033,10005],[10006,10016,10028],[10009],[10008,10041,10012],[2,10008,10],[10008,10023,10016],[53,10012,11],[53,8,9,3],[13,10016,31],[10013],[10012,10026,10016],[12,10016,30]]),
([sw0,sw1,sw99,sw3,sw47,sw22,sw120,sw121],[[10001,10003],[10003,10020],[10003,10010,10057],[10001,10003],[10003,10082,10083],[10003,10006,10007],[10003,10018,10019],[10021,10000,10033],[10080,10000,10008],[10002],[10000,10012,10041],[10006,10000,8],[10000,10016,10023],[10033,10008,10034],[9],[10084,10012,10033],[10005],[10033,10016,10026],[10009],[10008,10041,10012],[10006,10008,10],[10008,10023,10016],[53,10012,30000],[10006,8],[13,10016,31],[10013],[10012,10026,10016],[10006,10016,10028]]),
([sw32,sw0,sw1,sw99,sw2,sw3,sw22,sw121],[[10001,10003],[10021,10000,10002],[5,22,9,3],[10006,30000,5],[10034,10008,10009],[10012],[10026,10016],[10001,10003],[10003,10020],[10003,10006,10007],[10003,10010,10057],[10003,10013,10015],[10003,10018,10019],[10021,10000,10032],[10006,10000,10021],[10093,10008,10000],[10013,10021,10067],[10000,10016,10023],[10005],[10034,10008],[10013,11,22],[10026,10016],[10006,10008,10034],[10006,30000,10013],[10006,10016,10028],[10013,10034,10088],[10008,10023,10016],[10013,10026,10031]]),
([sw0,sw1,sw2,sw3,sw47,sw22,sw124,sw121],[[10001,10003],[10003,10006,10007],[10003,10010,10057],[10001,10003],[10003,10014,10064],[10001,10003],[10003,10018,10019],[10006,10000,10033],[10080,10000,10008],[10032],[10000,10029,10042],[10000,10021],[10000,10016,10023],[10006,10008,10034],[10006,10033],[10006,10033,10054],[10006,10005,10033],[10006,10016,10028],[10039],[10008,10029,10059],[10008,10034],[10008,10023,10016],[23,10029,11],[20,8,5,3],[27,10016,30000],[10013],[10016,10026,10066],[10016,10026]]),
([sw125,sw0,sw1,sw2,sw3,sw47,sw22,sw121],[[10001,10003],[10000,2,4],[10005],[10008,4,2],[53],[10029],[10016,30,12],[10001,10003],[10003,10006,10007],[10003,10010,10057],[10001,10003],[10003,10013,10015],[10003,10018,10019],[10006,10000,10033],[10080,10000,10008],[10032],[10013,10012],[10000,10016,10023],[10006,10008,10034],[10006,10033],[10006,10012,10013],[10006,10016,10028],[10039],[10013,10041,10008],[10008,10023,10016],[10013,10012],[27,10016,30000],[10013,10026,10031]]),
([sw100,sw0,sw1,sw3,sw47,sw22,sw120,sw121],[[10001,10003],[10000,10033,10021],[10008,10034,10033],[5],[10012,10033,10084],[10006,10005,8],[10016,10026,10033],[10001,10003],[10003,10010,10057],[10001,10003],[10003,10082,10083],[10003,10006,10007],[10003,10018,10019],[10080,10000,10008],[10095],[10000,10012,10041],[10006,10000,8],[10000,10016,10023],[10043],[10008,10041,10012],[10006,10008,10],[10008,10023,10016],[23,10012,30000],[10006,8],[27,10016,30000],[10013],[10012,10026,10016],[10006,10016,10028]]),
([sw153,sw100,sw0,sw1,sw3,sw47,sw22,sw121],[[10005],[10003,10006,10007],[10006,10000,10021],[10006,10008,10034],[10006,8],[10012],[10006,10016,10028],[10001,10003],[10000,10033,10021],[10008,10034,10033],[5],[10013,10054,10029],[10016,10026,10033],[10001,10003],[10003,10010,10057],[10001,10003],[10003,10013,10015],[10003,10018,10019],[10080,10000,10008],[10095],[10013,10029,10042],[10000,10016,10023],[10043],[10013,10029,10059],[10008,10023,10016],[10013,10029],[27,10016,40],[10013,10026,10031]]),
([sw32,sw100,sw0,sw1,sw2,sw3,sw22,sw121],[[9,20,5,3],[10001,10003],[10032,10000],[10006,9,20],[10034,10008],[10012],[10026,10016],[10001,10003],[10000,10021],[10005],[10008,10034],[10013,11,22],[10016,10026],[10001,10003],[10003,10006,10007],[10003,10010,10057],[10003,10013,10015],[10003,10018,10019],[10006,10000,10095],[10032,10008,10000],[10013,10032,10050],[10000,10016,10023],[10006,10008,10043],[10006,30000,10013],[10006,10016,10028],[10013,10034,10078],[10008,10023,10016],[10013,10026,10031]]),
([sw123,sw100,sw0,sw1,sw2,sw3,sw22],[[7,10016,12,10026],[10001,10016,10019,10003,16],[10052,10023,10000,10016],[10006,10026,26,10016],[10061,10016,10008,10023],[10013,10016,10012,10026,10066],[10001,16,10003],[10052,8,10021,10025],[8,10005],[10061,10,10034,10036],[10013,33,10029,30000],[10052,10001,8,10003,16],[16,10003,10006,10001,10007],[10061,10003,10,10010,10057,16],[10012,10003,10013,10014,10015],[10006,10021,8,10052,10072],[10061,10052,10008,10000],[10013,10052,10012,10100],[10034,10006,10061,10,10075],[10013,10006,10012,30000,40],[10013,10061,10029,10034,10059]]),
([sw0,sw127,sw2,sw3,sw47,sw22,sw120,sw121],[[10003,10020],[10003,10001],[10003,10101,10102],[10001,10002,10004],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10021,10000,10033],[10080,10008,10000],[10032],[10000,10012,10041],[8],[10000,10016,10023],[10033,10008,10034],[10002,10033,9],[10084,10033,10012],[10006],[10033,10016,10026],[10009],[10008,10041,10012],[56,10008,30000],[10008,10023,10016],[10002,10012,11],[10002,9],[10002,10016,10025],[10013],[10012,10026,10016],[12,10016,30]]),
([sw128,sw0,sw2,sw3,sw47,sw22,sw120,sw121],[[10003,10001],[10033,10000,10021],[10008,10000,10080],[10002,10000,9],[10012,10041,10000],[4],[10016,10023,10000],[10003,10001],[10003,10101,10102],[10001,10002,10004],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10033,10008,10034],[10002,10033,9],[10084,10033,10012],[10058],[10033,10016,10026],[10009],[10008,10041,10012],[19,10008,30000],[10008,10023,10016],[10002,10012,11],[10002,8,9],[10002,10016,10025],[10042],[10012,10026,10016],[26,10016,30000]]),
([sw126,sw0,sw1,sw2,sw47,sw22,sw120,sw121],[[10003,10001],[10000,10008,10080],[10034,10008,10033],[10009,10008,9],[10008,10012,10041],[2],[10008,10016,10023],[10102,10003,10001],[10003,10001],[10001,10009,10011],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10021,10000,10033],[10002],[10000,10012,10041],[30000,10000],[10000,10016,10023],[10009,10033,9],[10084,10033,10012],[10053],[10033,10016,10026],[10009,10012,11],[10009,9],[10009,10016,10036],[10059],[10012,10026,10016],[28,10016,30000]]),
([sw32,sw0,sw1,sw2,sw3,sw47,sw120,sw121],[[10001,10003],[10041,10012,10000],[10033,10012,10084],[10012,10008,10041],[3],[10013,10012,8],[10012,10016,10026],[10001,10003],[10003,10001],[10003,10010,10057],[10001,10003],[10003,10013,10015],[10003,10018,10019],[10021,10000,10033],[10080,10000,10008],[10050],[10013,10000,8],[10000,10016,10023],[10033,10008,10034],[30000,10033],[10006],[10033,10016,10026],[10078],[10013,10008,10],[10008,10023,10016],[10013,8],[29,10016,30000],[10013,10016,10031]]),
([sw0,sw1,sw2,sw3,sw130,sw47,sw22,sw121],[[10001,10003],[10003,10006,10007],[10003,10010,10057],[10003,10020],[10001,10003],[10003,10013,10015],[10003,10018,10019],[10006,10000,10033],[10080,10000,10008],[4,10000,2],[10002],[10013,10012],[10000,10016,10023],[10006,10008,10034],[10006,10033,10005],[10006,10033],[10006,10012,10013],[10006,10016,10028],[2,10008,4],[10009],[10013,10041,10008],[10008,10023,10016],[9],[10013,10012],[12,10016,30],[10013,10012],[30000,10016],[10013,10026,10031]]),
([sw0,sw1,sw2,sw3,sw130,sw22,sw120,sw121],[[10001,10002,10004],[10003,10001],[10003,10009,10011],[10003,10020],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10002,10000],[10002,10008,10009],[10002,10000],[10002,10012,10041],[10002,10000],[10002,10016,10025],[10009,10008],[5,10033,3],[10084,10033,10012],[10006],[10033,10016,10026],[10009,10008],[10009,10041,10012],[10009,10008],[10009,10023,10036],[3,10012,5],[8],[13,10016,31],[10013],[10012,10026,10016],[30000,10016]]),
([sw0,sw1,sw2,sw3,sw130,sw22,sw121],[[10000,10001,10002,10003,10004],[10033,10003,10006,10001,10007],[10008,10003,10009,10010,10011],[0,10003,30000,10020],[10012,10003,10013,10014,10015],[10016,10003,30000,10017,10018,10019],[10006,10002,10033,10000],[10009,10002,10008,10000],[4,10002,2,10000],[10013,10002,10012,10021],[10023,10002,10016,10024,10025],[10009,10006,10008,10022],[5,10006,3,10033,10005],[10013,10006,10012,10033],[10026,10006,10016,10027,10028],[2,10009,4,10008],[10013,10009,10041,10034],[10016,10009,10023,10035,10036],[10013,3,10012,5],[30000,1,10016,7],[10016,10013,10026,10030,10031]]),
([sw139,sw0,sw1,sw2,sw3,sw22,sw120,sw121],[[10003,10001],[10032],[10033,3,5],[10039],[10012,5,3],[53],[10016,31,13],[10001,10002,10004],[10003,10001],[10003,10009,10011],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10002,10000],[10002,10008,10009],[10002,10012,10041],[10002,10000],[10002,10016,10025],[10009,10008],[10084,10033,10012],[10005],[10033,10016,10026],[10009,10041,10012],[10009,10008],[10009,10023,10036],[10029],[10012,10026,10016],[26,10016,30000]]),
([sw123,sw0,sw1,sw2,sw3,sw47,sw22,sw120],[[10019,10003,10001],[10023,10016,10000],[10026,10016,10033],[10016,10008,10023],[13],[10016,10012,10026],[30,10016,26],[10001,10003],[10003,10001],[10003,10010,10057],[10001,10003],[10003,10014,10079],[10003,10001],[10021,10000,10033],[10080,10000,10008],[10025],[10000,10012,10041],[12,10000,8],[10033,10008,10034],[31,10033,30000],[10084,10033,10012],[10006],[10036],[10008,10041,10012],[14,10008,10],[33,10012,30000],[30000,8],[10013]]),
([sw123,sw0,sw1,sw2,sw3,sw22,sw120],[[10001,10016,10019,10003,30000,31],[10025,10023,10000,10016,10002],[10113,10026,10033,10016],[10036,10016,10008,10023,10009],[31,10016,10012,10026],[7,31,26,10016,30000],[10052,10001,10025,10003,10069],[10033,10003,30000,10001,31],[10061,10003,10036,10010,10116],[10012,10003,30000,10014,10079,33],[16,10003,30000,10001],[10022,10025,10033,10052],[10036,10025,10008,10000],[10041,10025,10012,10073,10097],[12,10025,8,10052],[10036,10033,10061,10022],[31,10084,10033,10012,33],[31,33,10006],[10012,10036,10041,10034,10099],[14,10036,10,10061],[31,10013]]),
([sw129,sw0,sw1,sw2,sw3,sw47,sw22,sw120],[[10003,10001],[10023,10016,10000],[10026,10016,10033],[10016,10008,10023],[31,10016,27],[10016,10012,10026],[12],[10001,10003],[10003,10001],[10003,10010,10057],[10001,10003],[10003,10014,10079],[10003,10001],[10021,10000,10033],[10080,10000,10008],[10002],[10000,10012,10041],[30,10000,30000],[10033,10008,10034],[13,10033,9],[10084,10033,10012],[10028],[10009],[10008,10041,10012],[32,10008,30000],[15,10012,11],[30000,9],[10031]]),
([sw129,sw0,sw1,sw2,sw3,sw47,sw22],[[10003,10016,10001,30000,30],[10081,10023,10000,10016],[10028,10026,10033,10016,10006],[30,10016,10008,10023],[7,30,27,10016,30000],[10031,10016,10012,10026,10013],[10000,10001,30000,10003,30],[10056,10003,10028,10001,10071],[10008,10003,30000,10010,10057,32],[17,10001,30000,10003],[10066,10003,10031,10014,10119],[10028,10021,10056,10000],[30,10080,10000,10008,32],[30,32,10002],[10031,10000,10066,10021],[10034,10028,10008,10070,10109],[13,10028,9,10056],[10031,10028,10012,10033],[30,10009],[10031,10008,10129,10034,10122,10111],[10031,15,10066,11]]),
([sw0,sw1,sw2,sw3,sw154,sw47,sw22,sw121],[[10001,10003],[10003,10006,10007],[10003,10010,10057],[10001,10003],[10001,10003],[10003,10013,10015],[10003,10018,10019],[10006,10000,10033],[10080,10000,10008],[10000,10021],[10051],[10013,10029,10042],[10000,10016,10023],[10006,10008,10034],[10006,10005,10033],[10006,10033],[10006,10033,10013],[10006,10016,10028],[10008,10034],[10060],[10013,10029,10059],[10008,10023,10016],[5],[10013,10029,10012],[10016,10026],[10013,10029],[60,10016,40],[10013,10026,10031]]),
([sw0,sw1,sw2,sw122,sw3,sw47,sw22,sw121],[[10001,10003],[10003,10001,10048],[10014,10003],[10003,10010,10057],[10001,10003],[10003,10013,10015],[10003,10018,10019],[10021,10005,10058],[10021,10000],[10080,10000,10008],[10032],[10013,10012],[10000,10016,10023],[10006],[10034,10008,10053],[30000,10005,9],[10013,10012,10054],[10005,10016,10056],[10034,10008],[22,8,5,3],[10013,10012],[10026,10016],[10039],[10013,10041,10008],[10008,10023,10016],[10013,10012],[27,10016,30000],[10013,10026,10031]]),
([sw123,sw32,sw0,sw1,sw2,sw3,sw22],[[7,10026,12,10016],[10001,10016,10019,10003,16],[10073,10023,10000,10016],[10006,10026,10005,10016,10056],[10130,10016,10008,10023],[10013,10016,26,10026],[10001,16,10003],[10073,8,10000,10025],[10006,31,10005,30000],[10034,10,10008,10036],[8,10012],[10000,10001,8,10003,16],[10005,10003,10006,10001,10007],[10008,10003,10,10010,10057,16],[16,10003,10013,10014,10015],[10006,10073,10005,10000,10058],[10130,10073,10008,10000],[10013,10000,8,10073,10074],[10034,10006,10008,10005,10053],[10013,10006,30000,10033,41],[10013,10008,10,10034,10094]]),
([sw0,sw1,sw2,sw3,sw155,sw22,sw120,sw121],[[10001,10002,10004],[10003,10001],[10003,10009,10011],[10003,10001],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10002,10000],[10002,10000,10009],[10002,10000],[10002,10012,10041],[10002,10000],[10002,10016,10025],[10009,10039,10043],[10033,10022],[10084,10033,10012],[10055],[10033,10016,10026],[10009,10039,10008],[10009,10041,10078],[10009,10039],[10009,10023,10036],[10012,10041],[4],[10016,10023],[10065],[10012,10026,10016],[65,10016,41]]),
([sw48,sw128,sw0,sw2,sw3,sw22,sw120,sw121],[[10032],[10001,10002,10004],[10002,10033,10022],[10008],[10002,10012,10041],[10002,9],[10002,10016,10025],[10003,10001],[10033,10000,10021],[10009,10049,10039],[10012,10041,10000],[4],[10016,10023,10000],[10003,10001],[10003,10009,10011],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10009,10039,10043],[10084,10033,10012],[10058],[10033,10016,10026],[10009,10041,10078],[10009,10039],[10009,10023,10036],[10042],[10012,10026,10016],[26,10016,41]]),
([sw149,sw0,sw1,sw2,sw3,sw22,sw121],[[10010,0,10003,30000],[10021,3,10032,5,10002],[10022,2,10005,4,10006],[10009,2,10008,9],[10013,3,10012,8],[10023,1,10016,7],[10032,10001,30000,10003,73],[10005,10003,30000,10001,10048,74],[10008,10003,10009,10010,10011],[10012,10003,10013,10014,10015],[10016,10003,30000,10017,10018,10019,75],[10022,10021,10005,10032],[10009,10032,10008,10021,10049],[10013,10051,10012,10032,10067],[10023,10032,10016,10051,10052],[10009,10055,10008,10005,10063],[10013,10005,10012,10022,10054],[10026,10005,10016,10055,10056],[10013,10009,10041,10034],[10016,10009,10023,10035,10036],[10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw156,sw22,sw120,sw121],[[10001,10002,10004],[10003,10001],[10003,10010,10008],[10003,10020],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10002,10000],[10002,10008,10000],[10002,10000],[10002,10012,10041],[10002,10000],[10002,10016,10025],[10033,10008,10034],[5,10033,9],[10084,10033,10012],[10006],[10033,10016,10026],[10009],[10008,10041,10012],[56,10008,10],[10008,10023,10016],[3,10012,11],[53,9,2,8],[13,10016,31],[10013],[10012,10026,10016],[12,10016,30]]),
([sw126,sw0,sw127,sw1,sw2,sw3,sw22,sw121],[[10003,10001],[4,20,8,2],[10002,30000,4],[10022,10033,10006],[10008],[10041,10012,10013],[10023,10016],[10003,10020],[10001,10002,10004],[10003,10001],[10003,10009,10011],[10003,10014,10079],[10003,10018,10019],[10000],[10022,10033,10005],[10009,10,20],[10041,10012,10029],[10023,10016],[10002,10033,10022],[10002,30000,10009],[10002,10012,10041],[10002,10016,10025],[10009,10022,10063],[10133,10012,10044],[10033,10016,10070],[10009,10041,10088],[10009,10023,10036],[10012,10026,10016]]),
([sw0,sw1,sw2,sw3,sw151,sw22,sw120,sw121],[[10001,10002,10004],[10003,10001],[10003,10010,10077],[10003,10001],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10002,10000],[10002,10000,10049],[10002,10000],[10002,10012,10041],[10002,10000],[10002,10016,10025],[10033,10039,10043],[10033,10022],[10084,10033,10012],[10005],[10033,10016,10026],[10009],[10012,10041,10078],[19,10039,10],[10016,10023,10061],[10012,10041],[19,9,2,4],[10016,10023],[10029],[10012,10026,10016],[26,10016,30000]]),
([sw126,sw128,sw0,sw1,sw2,sw3,sw22,sw121],[[8,20,4,2],[10003,10001],[10002,8,22],[10005,10033],[10008],[10029,10012],[10023,10016],[10003,10001],[10000],[10005,10022],[10009,10,20],[10012,10041],[10016,10023],[10001,10002,10004],[10003,10001],[10003,10009,10011],[10003,10014,10079],[10003,10018,10019],[10002,10005,10058],[10002,30000,10009],[10002,10012,10042],[10002,10016,10025],[10009,10005,10053],[10005,10012,10029],[10005,10016,10142],[10009,10029,10059],[10009,10023,10036],[10012,10026,10016]]),
([sw129,sw128,sw0,sw1,sw2,sw3,sw22],[[7,10016,13,10023],[10003,10016,10001,17],[10002,10023,27,10016],[10056,10026,10033,10016,10005],[10009,10016,10008,10023,10061],[10066,10016,10012,10026],[10003,17,10001],[9,10000],[10056,9,10022,10028],[10009,32,10039,30000],[10066,11,10041,10031],[17,10001,10002,10003,10004],[10056,10003,9,10001,17],[10008,10003,10009,10010,10011],[10066,10003,11,10014,17],[10022,10002,10056,9,10072],[10009,10002,10008,30000,41],[10041,10002,10066,11,10074],[10009,10056,10008,10142],[10066,10056,10012,10033],[10066,10009,10129,10034,10122]]),
([sw0,sw1,sw150,sw2,sw3,sw22,sw120,sw121],[[10001,10003],[10010,10003],[10003,10001],[10003,10009,10011],[10003,10014,10079],[10003,10001],[10003,10018,10019],[10002],[10022,10033,10095],[10009,10008,10049],[10041,10012,10050],[30000,10032,8],[10023,10016,10052],[10022,10033],[10009,10008],[10041,10012],[20,8,4,2],[10023,10016],[10009,10008],[10084,10033,10012],[10005],[10033,10016,10026],[10009,10041,10012],[10009,10008],[10009,10023,10036],[10029],[10012,10026,10016],[26,10016,30000]]),
([sw129,sw126,sw0,sw1,sw2,sw3,sw22],[[7,10023,13,10016],[10003,10016,10001,17],[10002,10023,10000,10016,10052],[10070,10026,10033,10016,10005],[10009,10016,27,10023],[10129,10016,10012,10026,10029],[10003,17,10001],[10002,30,10032,30000],[10070,9,10033,10028],[9,10008],[10129,11,10012,10031],[10000,10001,10002,10003,10004],[10070,10003,9,10001,17],[17,10003,10009,10010,10011],[10012,10003,11,10014,10079,17],[10070,10002,10142,10000,10143],[10009,10002,30000,10000,40],[10041,10002,10012,10032,10050],[10009,10033,9,10070,10075],[10129,10070,10012,10033,10144],[10012,10009,10129,11,10094]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x0 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x1 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C7x2 : levelOK true stop_T stop_t 6 (stop_D6.map Prod.fst) ((stop_D7.drop (2*16)).take 16) = true := by decide +kernel
theorem stop_I7 : LevelN true stop_T 7 stop_D7 := levelStep stop_B stop_W stop_I6 (chunks 16 stop_D7 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C7x0
  · exact stop_C7x1
  · exact stop_C7x2
  ))
noncomputable def stop_D8 : List StD := [
([sw0,sw1,sw2,sw3,sw157,sw22,sw121],[[4,10000,10001,10002,10003,10004],[5,10005,10003,10006,10001,10007],[10,10008,10003,10010,20],[10,0,10003,10020,20],[21,10012,10003,10013,10014,10015],[12,10016,10003,21,10017,10018,10019],[4,10006,10002,10005,10000],[4,10002,10008,10000],[4,10002,2,10000],[4,10013,10002,10012,10021],[4,10023,10002,10016,10024,10025],[5,10006,10008,10005],[5,10006,2,10005],[5,10013,10006,10012,10022],[5,10026,10006,10016,10027,10028],[4,10009],[10,10013,10008,10029,20],[10,10016,10008,10023,12],[10,10013,3,10012,11],[10,10026,1,10016,7],[12,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw158,sw121],[[4,10032,10001,10002,10003,10004],[5,10033,10003,10006,10001,10007],[20,10008,10003,25,10009,10010,10011],[11,10012,10003,10014,22],[11,0,10003,10020,22],[12,10016,10003,25,10017,10018,10019],[4,10006,10002,10033,10032],[4,10009,10002,10008,10021],[4,10002,10012,10032],[4,10002,3,10032,10000],[4,10023,10002,10016,10024,10025],[5,10009,10006,10008,10022],[5,10006,10012,10033],[5,10006,3,10033,10005],[5,10026,10006,10016,10027,10028],[11,10012,10009,10034,22],[11,2,10009,10,10008],[12,10016,10009,10023,10035,10036],[4,10013],[11,10016,10012,10026,12],[11,10023,1,10016,7]]),
([sw0,sw7,sw1,sw2,sw3,sw22,sw119,sw121],[[18,10003,44,10020,20],[10021,10001,10002,10003,10004],[10022,10003,10006,10001,10007],[10034,10003,44,10010,20],[10029,10003,44,10014,10038,22],[16,10003,44,10010],[10016,10003,40,10017,10018,10019,44],[20,22,10000],[19,10005],[10034,2,20,10],[10029,3,20,11],[4,20,10,24],[10023,14,10016,32,20],[19,20,10037,10006,10002],[10039,10002,10034,10021,10040],[10041,10002,10029,10021,10042],[4,10002,8,10021],[10023,10002,10016,10024,10025],[10034,10006,10039,10022,10043],[10029,10006,10041,10022,10044],[5,10006,9,10022],[10026,10006,10016,10027,10028],[19,20,10045,10034,10029,22],[20,22,10009],[10016,10034,10023,10046],[19,10013],[10016,10029,10026,10047],[10016,12,10023,30]]),
([sw0,sw1,sw2,sw3,sw159,sw22,sw121],[[8,10000,10001,10003,16],[9,10005,10003,10001,10048,16],[10,10008,10003,10010,10057,16],[8,0,10014,10003,16],[16,10012,10003,10013,10014,10015],[16,10016,10003,10017,10018,10019],[8,10022,10021,10005,10000,10058],[8,10039,10032,10008,10000,10049],[8,10002],[8,10013,10000,10012,10032,10050],[8,10023,10000,10016,10051,10052],[9,10034,10033,10008,10005,10053],[8,9,10006],[9,10013,10005,10012,10033,10054],[9,10026,10005,10016,10055,10056],[8,10,10009],[10,10013,10008,10029,10034,10059],[10,10016,10008,10023,10060,10061],[8,10013,3,10012,11],[8,1,10016,7],[23,10016,10013,10026,10030,10031]]),
([sw160,sw0,sw1,sw2,sw3,sw22,sw121],[[10,10010,0,10003,19],[10,10000,2,8,10032,5,10002],[10,10005,2,9,10033,4,10006],[8,10008],[10,10013,3,10012,11],[10,10023,1,10016,7],[16,10000,10001,8,19,10003,21],[16,10005,10003,9,21,10001,10048,17],[10,16,10003,10009,10010,10011],[16,10012,10003,21,10013,10014,10015],[16,10016,10003,21,10017,10018,10019],[19,10022,10021,8,10005,10000,9,10058],[10,10009,10032,8,10000,10062],[19,10013,10000,8,10012,10032,10050],[19,10023,10000,8,10016,10051,10052],[10,10009,10033,9,10005,10063],[20,10013,10005,9,10012,10033,10054],[20,10026,10005,9,10016,10055,10056],[10,10013,10009,10029,19],[10,10016,10009,10023,10035,10036],[23,10016,10013,28,10026,10030,10031,26]]),
([sw0,sw1,sw2,sw3,sw22,sw161,sw121],[[8,10000,10001,10003,16],[9,10005,10003,10001,10048,16],[16,10008,10003,10009,10010,10011],[11,10012,10003,10014,10064,16],[8,0,10010,10003,16],[16,10016,10003,10017,10018,10019],[8,10022,10021,10005,10000],[8,10009,10032,10008,10000,10049],[8,10041,10000,10012,10032,10050],[8,10002],[8,10023,10000,10016,10051,10052],[9,10009,10033,10008,10005,10053],[9,10029,10005,10012,10033,10054],[8,9,10006],[9,10026,10005,10016,10055,10056],[11,10012,10009,10029,10034,10059],[8,2,10009,10008,10],[19,10016,10009,10023,10035,10036],[8,11,10013],[11,10016,10012,10026,10065,10066],[8,1,10016,7]]),
([sw162,sw0,sw1,sw2,sw3,sw22,sw121],[[11,10010,0,10003,23],[11,10032,3,8,10000,5,10002],[11,10033,3,9,10005,4,10006],[11,10009,2,10008,10],[8,10012],[11,10026,1,10016,7],[16,10000,10001,8,25,10003],[16,10005,10003,9,23,10001,10048,17,25],[16,10008,10003,25,10009,10010,10011,19],[11,16,10003,10013,10014,10015],[16,10016,10003,25,10017,10018,10019],[22,10022,10021,8,10005,10000,9],[19,10009,10032,8,10008,10000,10049],[11,10013,10000,8,10032,10067],[22,10023,10000,8,10016,10051,10052],[19,10009,10033,9,10008,10005,23,10053],[11,10013,10005,9,10033,10068],[23,10026,10005,9,10016,10055,10056],[11,10013,10009,10034,23],[19,10016,10009,29,10023,10035,10036,26],[11,10016,10013,10026,10030,10031]]),
([sw163,sw0,sw1,sw2,sw13,sw3,sw22],[[16,10010,10016,10019,10003],[8,10051,10023,10052,10000,10016],[9,10055,10026,10056,10005,10016],[8,12,1],[19,10009,10016,10008,10023,10061],[23,10013,10016,10012,10026,10066],[8,10000,10001,10003,16],[9,10005,10003,10001,10048,16],[8,16,10010,10003],[16,10008,10003,10009,10010,10011],[16,10012,10003,10013,10014,10015],[8,9,10037,10000,10005],[8,10025],[8,10009,10032,10008,10000,10049],[8,10013,10000,10012,10032,10050],[8,9,10028],[9,10009,10033,10008,10005,10053],[9,10013,10005,10012,10033,10054],[8,10009,19,10008],[8,10013,23,10012],[19,10013,10009,10029,10034]]),
([sw163,sw0,sw1,sw2,sw3,sw22],[[7,10010,10016,10019,10003,47],[7,10025,10023,10000,10016,10052,10002],[7,10028,10026,10005,10016,10056,10006],[7,10009,10016,10008,10023,10061],[7,10013,10016,10012,10026,10066],[12,10000,10001,8,10025,10003,10069],[13,10070,10003,9,10028,10001,10071],[16,10008,10003,34,10009,10010,10011,19],[16,10012,10003,35,10013,10014,10015,23],[12,10028,10025,8,10005,10000,9,10072],[12,10009,10025,8,10008,10000],[12,10013,10025,8,10012,10073,10074],[13,10009,10028,9,10008,10070,10075],[13,10013,10028,9,10012,10033],[19,10013,10009,42,10029,10034,23]]),
([sw0,sw1,sw2,sw13,sw3,sw22,sw119,sw121],[[10000,10001,19,10003,34],[10005,10003,23,10001,10048,34],[18,10010,19,10003,34],[10034,10003,34,10010,19],[10029,10003,34,10014,10038,23],[16,10003,34,10010],[10016,10003,34,10017,10018,10019],[19,20,10037,10000,10005],[19,10002],[10039,10032,10034,10000],[10041,10000,10029,10032],[4,10051,8,10000],[10023,10000,10016,10051,10052],[22,19,10006],[10034,10033,10039,10005],[10029,10005,10041,10033],[5,10055,9,10005],[10026,10005,10016,10055,10056],[19,2,10034,10],[19,3,10029,11],[19,24,8,10],[19,14,10016,32,42],[19,10045,10034,10029,22],[19,22,10009],[10016,10034,10023,10046],[19,10013],[10016,10029,10026,10047],[10016,12,10023,30]]),
([sw0,sw1,sw2,sw3,sw14,sw22,sw121],[[4,10000,10001,21,10003],[17,10005,10003,9,10006,10001,10007],[10,10034,10003,10010,10057,21],[10,0,10001,10003,21],[17,10012,10003,21,10013,10014,10015],[12,10016,10003,21,10017,10018,10019],[4,10006,10021,10005,10000,10076],[4,10032,10034,10000],[4,10032,2,10000,10002],[4,10013,10000,10012,10032,10050],[4,10023,10000,10016,10051,10052],[10,10034,10006,9,10005,10053],[10,2,10006,9,8,10005],[20,10013,10006,9,10012,10022],[12,10026,10006,9,10016,10027,10028],[4,10009],[10,10013,22,10029,10034,10059],[10,10016,10034,10023,12],[10,10013,3,10029,11],[10,10016,1,10023,7],[12,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw164,sw121],[[4,10000,10001,25,10003],[17,10033,10003,9,10006,10001,10007],[17,10008,10003,25,10009,10010,10011],[11,10029,10003,10014,10064,22],[11,0,10001,10003,22],[12,10016,10003,25,10017,10018,10019],[4,10006,10021,10033,10000,10076],[4,10009,10032,10008,10000,10049],[4,10000,10029,10032],[4,10000,3,10032,10002],[4,10023,10000,10016,10051,10052],[23,10009,10006,9,10008,10022],[11,10029,10006,9,10033,10054],[11,3,10006,9,8,10033,10005],[12,10026,10006,9,10016,10027,10028],[11,10065,10009,10029,10034,10059],[11,2,10009,10,10034],[12,10016,10009,10023,10035,10036],[4,10013],[11,10016,10029,10026,10065,10066],[11,10016,1,10026,7]]),
([sw19,sw0,sw1,sw2,sw3,sw22,sw119,sw121],[[10001,18,10003,35,22],[20,10002],[19,10005],[10039,2,10034,10],[10041,3,10029,11],[4,22,10,24],[10016,14,10026,32,22],[10000,10001,35,10003,22],[10022,10003,10006,10001,10007],[10034,10003,35,10010],[10029,10003,35,10014,10038,22],[16,10003,35,10010],[10016,10003,35,10017,10018,10019],[10006,20,19,10000,10076],[10039,10032,10034,10000],[10041,10000,10029,10032],[4,10051,8,10000],[10023,10000,10016,10051,10052],[10034,10006,10039,10022,10043],[10029,10006,10041,10022,10044],[5,10006,9,10022],[10026,10006,10016,10027,10028],[19,22,10045,10034,10029],[22,10009],[10016,10034,10023,10046],[19,10013],[10016,10029,10026,10047],[10016,12,10023,30]]),
([sw0,sw1,sw2,sw3,sw165,sw22,sw121],[[16,10000,10001,8,10002,10003,10004],[5,10005,10003,21,10001,10048],[10,10039,10003,10010,10077,19],[10,0,10003,10001,19],[16,10012,10003,21,10013,10014,10015],[13,10016,10003,21,10017,10018,10019],[5,10022,10002,10005,10000,10076],[10,10039,10002,8,10000,10049],[10,2,10002,8,10000],[19,10013,10002,8,10012,10021],[13,10023,10002,8,10016,10024,10025],[5,10033,10039,10005],[5,4,10033,2,10005,10006],[5,10013,10005,10012,10033,10054],[5,10026,10005,10016,10055,10056],[5,10009],[10,10013,10060,10029,10039,10078],[10,10016,10039,10023,10060,10061],[10,10013,3,10029,11],[10,10016,1,10023,7],[13,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw97,sw121],[[16,10032,10001,8,10002,10003,10004],[5,10005,10003,25,10001,10048],[16,10008,10003,25,10009,10010,10011,19],[11,10041,10003,10014,10079,25],[11,0,10003,10001,25],[13,10016,10003,25,10017,10018,10019],[5,10022,10002,10005,10032,10076],[19,10009,10002,8,10008,10021],[11,10041,10002,8,10032,10050],[11,3,10002,8,10032,10000],[13,10023,10002,8,10016,10024,10025],[5,10009,10033,10008,10005,10053],[5,10005,10041,10033],[5,4,10005,3,10033,10006],[5,10026,10005,10016,10055,10056],[11,19,10009,10041,10034,10078],[11,2,10009,10,10034],[13,10016,10009,10023,10035,10036],[5,10013],[11,10016,10041,10026,13],[11,10016,1,10023,7]]),
([sw108,sw0,sw1,sw2,sw3,sw22,sw119,sw121],[[10003,18,10001,34,19],[19,10000],[19,20,10006],[10034,2,10039,10],[10029,3,10041,11],[5,19,10,24],[10016,14,10023,32,19],[10021,10001,10002,10003,10004],[10005,10003,34,10001,10048,20],[10034,10003,34,10010,19],[10029,10003,34,10014,10038],[16,10003,34,10010],[10016,10003,34,10017,10018,10019],[19,10002,10005,20,10076],[10039,10002,10034,10021,10040],[10041,10002,10029,10021,10042],[4,10002,8,10021],[10023,10002,10016,10024,10025],[10034,10033,10039,10005],[10029,10005,10041,10033],[5,10055,9,10005],[10026,10005,10016,10055,10056],[19,10045,10034,10029,22],[19,22,10009],[10016,10034,10023,10046],[19,10013],[10016,10029,10026,10047],[10016,12,10023,30]]),
([sw0,sw1,sw99,sw2,sw3,sw47,sw22,sw121],[[10000,10001,8,10003,16],[16,10003,10020],[16,10003,10006,10001,10007],[10008,10003,10,10010,10057,16],[16,10001,8,10003],[10012,10003,10013,10014,10015],[10016,10003,16,10017,10018,10019],[4,10021,2,10000],[10006,10021,8,10000],[8,10,10080,10000,10008],[8,10002],[10013,10000,10012,10021],[10023,10000,10016,10081],[8,10005],[10034,2,10008,4],[20,8,9],[10013,20,10012,30000,22],[10026,12,10016,26,20],[10034,10006,10008,10],[8,5,20,10006],[10013,10006,10012,30000,20],[10026,10006,10016,10027,10028],[10,8,10009],[10013,10008,10029,10034,10059],[10016,10008,10023,10,19],[10013,53,10012,8,30000],[8,13,10016,26,31],[10016,10013,10026,10030,10031]]),
([sw100,sw0,sw1,sw2,sw3,sw47,sw22,sw121],[[10001,16,10003],[10000,4,10021,2],[8,10005],[10008,2,10034,4],[20,8,5],[10013,22,10029,30000],[10016,12,10026,26],[10000,10001,8,10003,16],[16,10003,10006,10001,10007],[10008,10003,10,10010,10057,16],[16,10001,8,10003],[10012,10003,10013,10014,10015],[10016,10003,16,10017,10018,10019],[10006,10021,8,10000],[8,10,10080,10000,10008],[8,10032],[10013,10000,10012,10021],[10023,10000,10016,10081],[10034,10006,10008,10],[20,10006,8],[10013,10006,10012,30000],[10026,10006,10016,10027,10028],[10,8,10039],[10013,10008,10029,10034,10059],[10016,10008,10023,10,19],[10013,23,10012,8,30000],[8,26,27,10016,30000],[10016,10013,10026,10030,10031]]),
([sw100,sw0,sw1,sw2,sw3,sw22,sw121],[[9,10001,0,10003,17],[9,10000,4,8,10021,2,10002],[8,10005],[9,10008,2,10034,4,10009],[9,10013,3,10029,11],[9,10016,1,10026,7],[16,10000,10001,8,17,10003],[9,16,10003,10006,10001,10007],[16,10008,10003,10,17,10010,10057],[16,10012,10003,17,10013,10014,10015],[16,10016,10003,17,10017,10018,10019],[9,10006,10021,8,10000,10076],[19,10039,10032,8,10008,10000,10,10049],[23,10013,10000,8,10012,10032,10050],[26,10023,10000,8,10016,10051,10052],[9,10034,10006,10008,10,10063],[9,10013,10006,10012,23],[9,10026,10006,10016,10027,10028],[19,10013,10008,10,10029,10034,10059],[19,10016,10008,10,10023,10060,10061],[23,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw47,sw22,sw120,sw121],[[10000,10001,55,10003],[10033,10003,55,10001],[10008,10003,55,10010,10057],[17,10001,55,10003],[10012,10003,55,10014,10079,54],[16,10003,55,10001],[10016,10003,55,10017,10018,10019],[10022,10021,10033,10000],[22,20,10080,10000,10008],[20,10002],[10041,10000,10012,10021],[4,30000,8,10000],[10023,10000,10016,10081],[10034,10033,10008,10022],[5,30000,9,10033],[20,22,10084,10033,10012],[22,10006],[10026,10033,10016,10113],[22,10009],[10012,10008,10041,10034],[2,57,10,10008,30000],[10016,10008,10023,41],[54,3,10012,11,30000],[30000,8,9],[58,13,10016,31,30000],[20,10013],[10016,10012,10026,40],[58,12,10016,30,30000]]),
([sw153,sw0,sw1,sw2,sw3,sw47,sw22,sw121],[[10003,16,10001,59,20],[10021,4,10000,8],[20,10006],[10034,2,10008,10],[5,20,8,30000,23],[20,54,10012],[10026,12,10016,30,20],[10000,10001,59,10003],[10033,10003,59,10001,20],[10008,10003,59,10010,10057,20],[17,10001,59,10003],[10029,10003,10013,10014,10015],[10016,10003,40,10017,10018,10019,59],[10022,10021,10033,10000],[20,10080,22,10000,10008],[20,10002],[10013,10000,10029,10021,10042],[10023,10000,10016,10081],[10034,10033,10008,10022],[5,20,9,10033,30000,23],[10013,20,10033,22,10068],[10026,10033,10016,10113],[20,22,10009],[10013,10008,10029,10034,10059],[10016,10008,10023,40,20],[10013,3,10029,11],[60,13,10016,31,40],[10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw166,sw121],[[8,10000,10001,10003,16],[16,10005,10003,10006,10001,10007],[10,10008,10003,10010,10057,16],[11,10012,10003,10014,10064,16],[8,0,10001,10003,16],[16,10016,10003,10017,10018,10019],[8,10006,10021,10005,10000,10058],[8,10039,10032,10008,10000],[8,10041,10000,10012,10032,10042],[8,10002],[8,10023,10000,10016,10093],[10,10034,10006,10008,10005,10053],[11,10029,10006,10012,10033,10054],[8,5,10006,10005,9],[26,10026,10006,10016,10027,10028],[10,10012,10008,10029,10034,10059],[8,10,10009],[10,10016,10008,10023,10046],[8,11,10013],[11,10016,10012,10026,10065,10066],[8,1,10016,7]]),
([sw32,sw0,sw1,sw2,sw3,sw47,sw22,sw121],[[10001,16,10003],[10021,4,10000,2],[10006,20,10005,30000],[10034,2,10008,4],[22,8,3],[8,10012],[10026,12,10016,26],[10000,10001,8,10003,16],[10005,10003,10006,10001,10007],[10008,10003,10,10010,10057,16],[16,10001,8,10003],[16,10003,10013,10014,10015],[10016,10003,16,10017,10018,10019],[10006,10021,10005,10000,10058],[8,10,10080,10000,10008],[8,10032],[10013,10000,8,10021],[10023,10000,10016,10081],[10034,10006,10008,10005,10053],[30000,10006,8,10005],[10013,10006,30000,10033,54],[10026,10006,10016,10027,10028],[10,8,10039],[10013,10008,10,10034],[10016,10008,10023,10,19],[10013,22,8],[8,26,29,10016,30000],[10016,10013,10026,10030,10031]]),
([sw32,sw0,sw1,sw2,sw3,sw22,sw121],[[11,10001,0,10003,25],[11,10032,3,8,10000,2,10002],[11,10006,5,10005,9],[11,10034,2,10,10008,4,10009],[8,10012],[11,10026,1,10016,7],[16,10000,10001,8,25,10003],[16,10005,10003,25,10006,10001,10007],[16,10008,10003,10,25,10010,10057,19],[11,16,10003,10013,10014,10015],[16,10016,10003,25,10017,10018,10019],[22,10006,10021,8,10005,10000,10058],[19,10039,10032,8,10008,10000,10],[11,10013,10000,8,10032,10067],[22,10023,10000,8,10016,10093],[19,10034,10006,10,10008,10005,10053],[11,10013,10006,10033,54],[26,10026,10006,29,10016,10027,10028],[11,10013,10008,10,10034,10088],[19,10016,10008,10,10023,10046],[11,10016,10013,10026,10030,10031]]),
([sw123,sw0,sw1,sw2,sw3,sw47,sw22],[[16,10001,10016,10019,10003],[8,10081,10023,10000,10016],[26,10006,10026,10005,10016,10056],[10,19,10016,10008,10023],[8,12,1],[26,10013,10016,10012,10026,10066],[8,10000,10001,10003,16],[16,10005,10003,10006,10001,10007],[10,10008,10003,10010,10057,16],[8,16,10001,10003],[16,10012,10003,10013,10014,10015],[8,10006,10021,10005,10000,10058],[8,10,10080,10000,10008],[8,10025],[8,10013,10000,10012,10021],[10,10034,10006,10008,10005,10053],[8,31,10006,10005,30000],[40,10013,10006,30000,10012,10033,41],[8,10,10036],[10,10013,10008,10029,10034,10059],[8,10013,33,10012,30000]]),
([sw123,sw0,sw1,sw2,sw3,sw22],[[7,10001,10016,10019,10003,62],[7,10025,10023,10000,10016,10002],[7,10006,10026,10005,10016,10056],[7,10036,10016,10008,10023,10009],[7,10013,10016,10012,10026,10066],[12,10052,10001,8,10025,10003,10069],[16,10005,10003,62,10006,10001,10007,31],[14,10061,10003,10,10036,10010,10116],[16,10012,10003,62,10013,10014,10015,33],[12,10006,10025,8,10005,10052,10072],[12,10036,10025,8,10008,10000,10],[12,10013,10025,8,10012,10073,10074],[14,10036,10006,10,10061,10005,10075],[31,10013,10006,30000,10012,10033,33],[14,10013,10036,10,10029,10034]]),
([sw0,sw1,sw2,sw167,sw3,sw22,sw121],[[4,10000,10001,17,10003],[9,10033,10003,10001,10048,17],[9,0,10010,10003,17],[17,10008,10003,10,10009,10010,10011],[17,10012,10003,10013,10014,10015],[12,10016,10003,17,10017,10018,10019],[4,10021,10033,10000],[4,2,10021,10000,10002],[4,10009,10032,10008,10000,10062],[4,10013,10000,10012,10032,10050],[4,10023,10000,10016,10051,10052],[4,10006],[9,10009,10033,10008,10,10053],[9,10013,10055,10012,10033,10054],[9,10026,10033,10016,10055,10056],[9,10009,2,10008,8,10],[9,10013,3,10012,11],[9,1,10016,7],[19,10013,10009,10,10029,10039],[12,10016,10009,10,10023,10035,10036],[12,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw168,sw121],[[4,10000,10001,19,10003],[21,10005,10003,25,10006,10001,10007],[19,10034,10003,10,10009,10010,10011],[11,10012,10003,10014,10064,22],[11,0,10001,10003,22],[12,10016,10003,25,10017,10018,10019],[4,10006,10021,10005,10000,10058],[4,10009,10032,10034,10000,10062],[4,10000,10012,10032],[4,2,10000,3,10032,10002],[4,10023,10000,10016,10093],[19,10009,10006,10,10039,10005],[11,10065,10006,10012,10033,10054],[11,5,10006,9,10033],[12,10026,10006,10016,10027,10028],[11,10012,10009,10,10034,10059],[11,2,10009,10,8,10034,10008],[12,10016,10009,10,10023,10035,10036],[4,10013],[11,10016,10012,10026,10065,10066],[11,10023,1,10016,7]]),
([sw48,sw0,sw1,sw2,sw3,sw22,sw120,sw121],[[10001,17,10003,64,22],[20,10002],[10022,5,10033,9],[22,54,10008],[10041,3,10012,11],[4,22,19,9,30000],[10023,13,10016,31,22],[10000,10001,64,10003,22],[10033,10003,64,10001],[10039,10003,10009,10010,10011],[10012,10003,64,10014,10079,22],[16,10003,64,10001],[10016,10003,41,10017,10018,10019,64],[10022,10021,10033,10000],[10009,20,22,10000,10062],[10041,10000,10012,10021],[4,22,8,10000,30000,19],[10023,10000,10016,10081],[10009,10033,10039,10022,10043],[20,22,10084,10033,10012],[22,10006],[10026,10033,10016,10113],[10012,10009,10041,10039,10078],[2,10009,10,10039],[10016,10009,10023,10035,10036],[20,10013],[10016,10012,10026,40,22],[65,12,10016,30,41]]),
([sw153,sw48,sw0,sw1,sw2,sw3,sw22,sw121],[[5,4,20,19],[10003,16,10001,66,20],[10021,4,10000,8],[20,10006],[10009,2,10060,10],[20,22,10012],[10026,12,10016,30,20],[10001,17,10003,66,22],[20,10002],[10022,5,10033,9],[22,20,10008],[10013,3,10065,11],[10023,13,10016,31,22],[10000,10001,66,10003,22],[10033,10003,66,10001,20],[10039,10003,10009,10010,10011],[10029,10003,10013,10014,10015],[10016,10003,40,10017,10018,10019,66],[10022,10021,10033,10000],[10009,20,22,10000,10062],[10013,10000,10029,10021,10042],[10023,10000,10016,10081],[10009,10033,10039,10022,10043],[10013,20,10033,22,10068],[10026,10033,10016,10113],[10013,10009,10029,10039],[10016,10009,10023,10035,10036],[10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw86,sw22,sw169,sw121],[[10032,10001,19,10003,34],[10005,10003,23,10001,34],[10008,10003,34,10010,10077,19],[16,10003,23,10001,34],[10012,10003,34,10014,10064,23],[17,10001,19,10003,34],[10016,10003,34,10017,10018,10019],[10022,10021,10005,10032],[10039,10032,10008,10021],[4,10093,8,10032],[19,23,10131,10032,10012],[19,10002],[10023,10032,10016,10093],[19,10132,23,10005,10008],[19,10006],[10029,10005,10012,10022],[5,10133,9,10005],[10026,10005,10016,10133,10070],[19,23,10009],[10012,10008,10029,10039],[2,10060,10,10008],[10016,10008,10023,10060,10061],[10065,3,10012,11],[20,19,9,8],[10026,12,10016,23,30],[23,19,10013],[10016,10012,10026,10065,10066],[10023,13,10016,19,31]]),
([sw110,sw0,sw1,sw2,sw3,sw22,sw169,sw121],[[10003,16,10001,34],[10021,4,10032,8],[19,10006],[23,19,10008],[10029,3,10012,11],[5,19,8,68,22],[10023,12,10016,30],[10032,10001,19,10003,34],[10005,10003,34,10001],[10034,10003,10009,10010,10011],[10012,10003,34,10014,10064],[17,10001,19,10003,34],[10016,10003,34,10017,10018,10019],[10022,10021,10005,10032],[10009,10032,10034,10021,10040],[19,23,10131,10032,10012],[19,10002],[10023,10032,10016,10093],[10009,19,23,10005,10063],[10029,10005,10012,10022],[5,10133,9,10005],[10026,10005,10016,10133,10070],[10012,10009,10029,10034,10059],[2,10009,10,10034],[10016,10009,10023,10035,10036],[69,19,10013],[10016,10012,10026,10065,10066],[10023,13,10016,19,31]]),
([sw170,sw0,sw1,sw2,sw3,sw22,sw121],[[9,10001,0,10003,17],[9,10000,4,8,10021,3,10002],[8,10005],[9,10009,2,10034,10],[9,10012,3,10029,4,10013],[9,10016,1,10026,7],[16,10000,10001,8,17,10003],[9,10133,10003,10006,10001,10007],[16,10008,10003,17,10009,10010,10011],[16,10012,10003,11,17,10014,10064],[16,10016,10003,17,10017,10018,10019],[9,10006,10021,8,10000,10076],[19,10009,10032,8,10008,10000,10049],[22,10041,10000,8,10012,10032,11,10050],[22,10023,10000,8,10016,10051,10052],[9,10009,10006,10008,10133],[9,10029,10006,10012,11,10068],[9,10026,10006,10016,10027,10028],[19,10012,10009,11,10029,10034,10059,22],[19,10016,10009,27,10023,10035,10036,26],[22,10016,10012,11,10026,10065,10066]]),
([sw171,sw0,sw1,sw2,sw3,sw22,sw121],[[10,10001,0,10003,19],[10,10000,2,8,10032,3,10002],[10,10006,5,10033,9],[8,10008],[10,10029,2,10012,4,10013],[10,10023,1,10016,7],[16,10000,10001,8,19,10003,21],[16,10005,10003,21,10006,10001,10007],[10,10060,10003,10009,10010,10011],[16,10012,10003,11,21,10014,10064],[16,10016,10003,21,10017,10018,10019],[19,10006,10021,8,10005,10000,10058],[10,10009,10032,8,10000,10062],[19,10041,10000,8,10012,10032,11,10042],[19,10023,10000,8,10016,10093],[10,10009,10006,10060,10005],[22,10029,10006,11,10012,10033,10054],[26,10026,10006,28,10016,10027,10028],[10,10012,10009,10029,11,10088],[10,10016,10009,10023,10035,10036],[22,10016,10012,11,10026,10065,10066]]),
([sw0,sw1,sw2,sw172,sw3,sw22,sw121],[[4,10000,10001,17,10003],[9,10005,10003,10001,10048,17],[9,0,10010,10003,17],[17,10008,10003,10009,10010,10011],[17,10012,10003,11,10013,10014,10015],[12,10016,10003,17,10017,10018,10019],[4,10021,10005,10000],[4,3,10021,10000,10002],[4,10009,10032,10008,10000,10049],[4,10013,10000,10012,10032,10067],[4,10023,10000,10016,10051,10052],[4,10006],[9,10009,10055,10008,10005,10053],[9,10013,10005,10012,11,10054],[9,10026,10005,10016,10055,10056],[9,10009,2,10008,10],[9,10013,3,10012,8,11],[9,10026,1,10016,7],[22,10013,10009,11,10041,10034],[12,10016,10009,10023,10035,10036],[12,10016,10013,11,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw173,sw22,sw121],[[4,10000,10001,21,10003],[21,10005,10003,10006,10001,10007],[10,10008,10003,10010,10057,21],[10,0,10001,10003,21],[21,10029,10003,11,10013,10014,10015],[12,10016,10003,21,10017,10018,10019],[4,10006,10021,10005,10000,10058],[4,10032,10008,10000],[4,3,10032,2,10000,10002],[4,10013,10000,10029,10032,10067],[4,10023,10000,10016,10093],[10,71,10006,10008,10005,10053],[10,5,10006,9,10005],[22,10013,10006,11,10041,10033],[12,10026,10006,10016,10027,10028],[4,10009],[10,10013,10008,10029,11,10059],[10,10016,10008,10023,12],[10,10013,2,10029,8,10012,11],[10,10026,1,10016,7],[12,10016,10013,11,10026,10030,10031]]),
([sw117,sw0,sw1,sw2,sw3,sw86,sw22,sw121],[[10001,17,10003,35],[23,10002],[10022,5,10005,9],[10039,2,10008,10],[4,20,23,9,72],[19,10012],[10023,13,10016,31],[10032,10001,35,10003],[10005,10003,23,10001,35],[10008,10003,35,10010,10077],[16,10003,23,10001,35],[10041,10003,10013,10014,10015],[10016,10003,35,10017,10018,10019],[10022,10021,10005,10032],[10039,10032,10008,10021],[4,10093,8,10032],[10013,23,19,10032,10067],[10023,10032,10016,10093],[23,19,10132,10005,10008],[19,10006],[10013,10005,10041,10022,10044],[10026,10005,10016,10133,10070],[69,23,10009],[10013,10008,10041,10039,10078],[10016,10008,10023,10060,10061],[10013,3,10041,11],[10026,12,10016,23,30],[10016,10013,10026,10030,10031]]),
([sw117,sw110,sw0,sw1,sw2,sw3,sw22,sw121],[[4,5,73,74,30000],[10001,17,10003,69],[23,10002],[10022,5,10005,9],[10009,2,73,10,71],[19,10012],[10023,13,10016,31],[10003,16,10001,69],[10021,4,10032,8],[19,10006],[23,10008],[10013,3,74,11],[10023,12,10016,30],[10032,10001,69,10003],[10005,10003,69,10001],[10034,10003,10009,10010,10011],[10041,10003,10013,10014,10015],[10016,10003,69,10017,10018,10019],[10022,10021,10005,10032],[10009,10032,10034,10021,10040],[10013,23,19,10032,10067],[10023,10032,10016,10093],[10009,19,23,10005,10063],[10013,10005,10041,10022,10044],[10026,10005,10016,10133,10070],[10013,10009,10041,10034],[10016,10009,10023,10035,10036],[10016,10013,10026,10030,10031]]),
([sw174,sw0,sw1,sw2,sw3,sw22,sw121],[[8,10003,0,10001,16],[8,10000],[8,10005,4,10022,2,10006],[8,10008,2,10039,5,10009],[8,10013,3,10041,11],[8,10016,1,10023,7],[8,10093,10001,10002,10003,10004],[16,10005,10003,9,10001,10048],[16,10008,10003,10,10010,10057],[16,10012,10003,10013,10014,10015],[16,10016,10003,10017,10018,10019],[8,10022,10002,10005,9,10076],[8,10039,10002,10008,10,10062],[8,10013,10002,10012,10093],[8,10023,10002,10016,10024,10025],[19,10034,10033,9,10008,10005,10,10053],[20,10013,10005,9,10012,10033,10054],[20,10026,10005,9,10016,10055,10056],[19,10013,10008,10,10029,10034,10059],[19,10016,10008,10,10023,10060,10061],[23,10016,10013,26,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw175,sw121],[[17,10000,10001,10002,10003,10004],[9,10005,10003,10001,17],[10,10008,10003,10010,10077,17],[11,10012,10003,10014,10079,17],[9,0,10003,10001,17],[17,10016,10003,10017,10018,10019],[9,10022,10002,10005,10000,10058],[10,10039,10002,10008,10000,10049],[11,10041,10002,10012,10032,10050],[9,4,10002,8,10000],[27,10023,10002,10016,10024,10025],[9,10034,10033,10008,10005],[9,10029,10005,10012,10033,10044],[9,10006],[9,10026,10005,10016,10133,10070],[10,10012,10008,10029,10034,10078],[9,10,10009],[10,10016,10008,10023,10060,10061],[9,11,10013],[11,10016,10012,10026,10047],[9,1,10016,7]]),
([sw176,sw0,sw1,sw2,sw3,sw22,sw121],[[11,10003,0,10001,23],[11,10002,4,10000,8],[11,10033,3,9,10005,2,10006],[11,10034,2,10,10008,5,10009],[9,10012],[11,10026,1,10016,7],[17,10000,10001,25,10002,10003,10004],[17,10005,10003,9,23,10001,20],[17,10008,10003,10,25,10010,10077,20],[11,10065,10003,10013,10014,10015],[17,10016,10003,25,10017,10018,10019],[20,10022,10002,9,10005,10000,10058],[20,10039,10002,10,10008,10000,10049],[11,10013,10002,10065,10032],[27,10023,10002,29,10016,10024,10025],[20,10034,10033,9,10008,10005,10],[11,10013,10005,9,10033,10068],[20,10026,10005,9,10016,10133,10070],[11,10013,10008,10,10034,10088],[20,10016,10008,10,10023,10060,10061],[11,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw177,sw2,sw3,sw22,sw121],[[8,10032,10001,10003,16],[8,0,10010,10003,16],[5,10005,10003,16,10001,10048],[16,10008,10003,10,10009,10010,10011],[16,10012,10003,10013,10014,10015],[13,10016,10003,16,10017,10018,10019],[5,10002],[5,10022,10005,10032],[8,10009,10032,10008,10,10049],[8,10013,10051,10012,10032,10050],[8,10023,10032,10016,10051,10052],[5,10022,2,10005,4,10006],[8,10009,2,10008,10],[8,10013,3,10012,11],[8,10023,1,10016,7],[5,10009,10033,10008,10005,10063],[5,10013,10005,10012,10033,10054],[5,10026,10005,10016,10055,10056],[19,10013,10009,10,10029,10034],[13,10016,10009,10,10023,10035,10036],[13,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw178,sw121],[[21,10000,10001,25,10002,10003,10004],[5,10005,10003,25,10001],[20,10034,10003,10,10009,10010,10011],[11,10012,10003,10014,10079,25],[11,0,10003,10001,25],[13,10016,10003,25,10017,10018,10019],[5,10022,10002,10005,10000,10058],[20,10009,10002,10,10034,10000],[11,78,10002,10012,10032,10050],[11,4,10002,8,10032],[13,10023,10002,10016,10024,10025],[5,10009,10033,10039,10005,10063],[5,10005,10012,10033],[5,2,10005,3,10033,10006],[5,10026,10005,10016,10133,10070],[11,10012,10009,10,10034,10078],[11,2,10009,10,9,10034,10008],[13,10016,10009,10,10023,10035,10036],[5,10013],[11,10016,10012,10026,13],[11,10023,1,10016,7]]),
([sw0,sw127,sw1,sw2,sw3,sw22,sw120,sw121],[[17,10003,10020],[17,10001,10002,10003,10004],[10033,10003,9,10001,17],[10008,10003,10009,10010,10011],[10012,10003,11,10014,10079,17],[17,10003,9,10001],[10016,10003,17,10017,10018,10019],[9,10000],[10022,5,10033,3],[10009,20,10008,30000,22],[10041,3,10012,5],[22,9,8],[10023,13,10016,27,22],[10022,10002,10033,9],[10009,10002,10008,30000,22],[10041,10002,10012,11],[9,4,22,10002],[10023,10002,10016,10024,10025],[10009,10033,10008,10022],[9,11,10084,10033,10012],[9,10006],[10026,10033,10016,10113],[10012,10009,10041,10034,10078],[56,10009,9,10008,30000],[10016,10009,10023,10035,10036],[11,9,10013],[10016,10012,10026,11,22],[9,12,10016,27,30]]),
([sw128,sw0,sw1,sw2,sw3,sw22,sw120,sw121],[[10003,17,10001],[9,10000],[10033,5,10022,3],[10009,20,10039,30000],[10012,3,10041,5],[22,9,4],[10016,13,10023,27],[17,10001,10002,10003,10004],[10033,10003,9,10001,17],[10008,10003,10009,10010,10011],[10012,10003,11,10014,10079,17],[16,10003,9,10001,17],[10016,10003,17,10017,10018,10019],[10022,10002,10033,9],[10009,10002,10008,30000],[10041,10002,10012,11],[22,10002,8,9],[10023,10002,10016,10024,10025],[10009,10033,10008,10022],[9,11,10084,10033,10012],[9,10005],[10026,10033,10016,10113],[10012,10009,10041,10034,10078],[19,10009,9,10008,30000],[10016,10009,10023,10035,10036],[11,9,10029],[10016,10012,10026,11,23],[9,26,10016,27,30000]]),
([sw128,sw0,sw1,sw2,sw3,sw22,sw121],[[8,10003,0,10001,16],[8,10000],[8,10005,4,10022,3,10006],[8,10009,2,10039,10],[8,10012,3,10041,5,10013],[8,10016,1,10023,7],[8,16,10001,10002,10003,10004],[16,10005,10003,9,10001,10048],[16,10008,10003,10009,10010,10011],[16,10012,10003,11,10014,10064],[16,10016,10003,10017,10018,10019],[8,10022,10002,10005,9,10076],[8,10009,10002,10008,19],[8,10041,10002,10012,11,10067],[8,10023,10002,10016,10024,10025],[19,10009,10033,9,10008,10005,10053],[22,10029,10005,9,10012,10033,11,10054],[26,10026,10005,9,10016,10055,10056],[19,10012,10009,11,10029,10034,10059],[19,10016,10009,10023,10035,10036],[22,10016,10012,11,10026,10065,10066]]),
([sw126,sw0,sw1,sw2,sw3,sw22,sw120,sw121],[[10003,17,10001],[10002,22,10032,30000],[10022,5,10033,3],[9,10008],[10041,3,10012,5],[20,9,2],[10023,13,10016,27],[10000,10001,10002,10003,10004],[10033,10003,9,10001,17],[17,10003,10009,10010,10011],[10012,10003,11,10014,10079,17],[17,10003,9,10001],[10016,10003,17,10017,10018,10019],[10022,10002,10033,10000],[10009,10002,30000,10000,57],[10041,10002,10012,10032,10050],[30000,10002,9,10000],[10023,10002,10016,10024,10025],[10009,10033,9,10022],[9,11,10084,10033,10012],[9,10005],[10026,10033,10016,10113],[10012,10009,10041,11],[20,10009,9],[10016,10009,10023,10035,10036],[11,9,10029],[10016,10012,10026,11,23],[9,27,28,10016,30000]]),
([sw126,sw0,sw1,sw2,sw3,sw22,sw121],[[10,10003,0,10001,21],[10,10002,4,10032,8],[10,10005,2,9,10033,3,10006],[9,10008],[10,10029,2,10012,5,10013],[10,10023,1,10016,7],[17,10000,10001,21,10002,10003,10004],[17,10005,10003,9,21,10001],[10,17,10003,10009,10010,10011],[17,10012,10003,11,21,10014,10079],[17,10016,10003,21,10017,10018,10019],[20,10022,10002,9,10005,10000,10058],[10,10009,10002,10000,57],[23,10041,10002,11,10012,10032,10050],[27,10023,10002,28,10016,10024,10025],[10,10009,10033,9,10005,10063],[20,10029,10005,9,10012,10033,11,10044],[20,10026,10005,9,10016,10133,10070],[10,10012,10009,10029,11,10088],[10,10016,10009,10023,10035,10036],[23,10016,10012,11,10026,10047]]),
([sw129,sw0,sw1,sw2,sw3,sw22,sw120],[[17,10003,10016,10001],[27,10002,10023,10000,10016,10052],[9,10113,10026,10033,10016],[27,10009,10016,10008,10023,10061],[11,23,10016,10012,10026],[9,13,1],[17,10000,10001,10002,10003,10004],[9,10033,10003,10001,17],[17,10008,10003,10009,10010,10011],[11,10012,10003,10014,10079,17],[9,17,10003,10001],[9,10022,10002,10033,10000],[40,10009,10002,30000,10008,10000,41],[11,10041,10002,10012,10032,10050],[9,30,10002,10000,30000],[9,10009,10033,10008,10022],[9,11,10084,10033,10012],[9,10028],[11,10012,10009,10041,10034,10078],[9,32,10009,10008,30000],[9,11,10031]]),
([sw129,sw0,sw1,sw2,sw3,sw22],[[7,10003,10016,10001,81],[7,10002,10023,10000,10016,10052],[7,10028,10026,10033,10016,10006],[7,10009,10016,10008,10023,10061],[7,10031,10016,10012,10026,10013],[17,10000,10001,81,10002,10003,10004,30],[13,10056,10003,9,10028,10001,10071],[17,10008,10003,81,10009,10010,10011,32],[15,10066,10003,11,10031,10014,10119],[13,10028,10002,9,10056,10000,10072],[30,10009,10002,30000,10008,10000,32],[15,10031,10002,11,10066,10032,10074],[13,10009,10028,9,10008,10070,10075],[13,10031,10028,9,10012,10033,11],[15,10031,10009,11,10129,10034,10122]]),
([sw0,sw1,sw179,sw2,sw3,sw22,sw121],[[8,10000,10001,10003,16],[8,0,10010,10003,16],[5,10005,10003,16,10001,10048],[16,10008,10003,10009,10010,10011],[16,10012,10003,11,10013,10014,10015],[13,10016,10003,16,10017,10018,10019],[5,10002],[5,10022,10005,10000],[8,10009,10051,10008,10000,10049],[8,10013,10000,10012,11,10050],[8,10023,10000,10016,10051,10052],[5,10022,3,10005,4,10006],[8,10009,2,10008,10],[8,10013,3,10012,11],[8,1,10016,7],[5,10009,10033,10008,10005,10053],[5,10013,10005,10012,10033,10068],[5,10026,10005,10016,10055,10056],[19,10013,10009,11,10029,10034],[13,10016,10009,10023,10035,10036],[13,10016,10013,11,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw180,sw22,sw121],[[21,10000,10001,10002,10003,10004],[5,10005,10003,21,10001],[10,10008,10003,10010,10077,20],[10,0,10003,10001,20],[21,10029,10003,11,10013,10014,10015],[13,10016,10003,21,10017,10018,10019],[5,10022,10002,10005,10000,10058],[10,10060,10002,10008,10000,10049],[10,4,10002,8,10000],[23,10013,10002,11,10029,10032],[13,10023,10002,10016,10024,10025],[5,10033,10008,10005],[5,3,10033,2,10005,10006],[5,10013,10005,10041,10033,10068],[5,10026,10005,10016,10133,10070],[5,10009],[10,10013,10008,10029,11,10078],[10,10016,10008,10023,10060,10061],[10,10013,2,10029,9,10012,11],[10,10026,1,10016,7],[13,10016,10013,11,10026,10030,10031]]),
([sw181,sw0,sw1,sw2,sw3,sw22,sw121],[[8,10003,0,10010,16],[8,10000],[8,10006,5,10022,9],[8,10008,2,10039,3,10009],[8,10012,3,10041,2,10013],[8,10016,1,10023,7],[8,10051,10001,10002,10003,10004],[16,10005,10003,10006,10001,10007],[16,10008,10003,10,10010,10057],[16,10012,10003,11,10014,10064],[16,10016,10003,10017,10018,10019],[8,10006,10002,10005,10051],[8,10039,10002,10008,10,10062],[8,10041,10002,10012,11,10067],[8,10023,10002,10016,10024,10025],[19,10034,10006,10,10008,10005,10053],[22,10029,10006,11,10012,10033,10054],[26,10026,10006,10016,10027,10028],[19,10012,10008,10,10029,10034,11,10059],[19,10016,10008,10,10023,10046],[22,10016,10012,11,10026,10065,10066]]),
([sw182,sw0,sw1,sw2,sw3,sw22,sw121],[[9,10003,0,10010,17],[9,10002,4,10021,8],[9,10005],[9,10008,2,10034,3,10009],[9,10012,3,10029,2,10013],[9,10016,1,10026,7],[17,10000,10001,10002,10003,10004],[9,10055,10003,10006,10001,10007],[17,10008,10003,10,10010,10077],[17,10012,10003,11,10014,10079],[17,10016,10003,10017,10018,10019],[9,10006,10002,10055,10000],[20,10039,10002,10,10008,10000,10049],[23,10041,10002,11,10012,10032,10050],[27,10023,10002,10016,10024,10025],[9,10034,10006,10008,10,10063],[9,10029,10006,10012,11,10068],[9,10026,10006,10016,10027,10028],[20,10012,10008,10,10029,10034,11,10078],[20,10016,10008,10,10023,10060,10061],[23,10016,10012,11,10026,10047]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C8x0 : levelOK true stop_T stop_t 7 (stop_D7.map Prod.fst) ((stop_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C8x1 : levelOK true stop_T stop_t 7 (stop_D7.map Prod.fst) ((stop_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C8x2 : levelOK true stop_T stop_t 7 (stop_D7.map Prod.fst) ((stop_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C8x3 : levelOK true stop_T stop_t 7 (stop_D7.map Prod.fst) ((stop_D8.drop (3*16)).take 16) = true := by decide +kernel
theorem stop_I8 : LevelN true stop_T 8 stop_D8 := levelStep stop_B stop_W stop_I7 (chunks 16 stop_D8 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C8x0
  · exact stop_C8x1
  · exact stop_C8x2
  · exact stop_C8x3
  ))
noncomputable def stop_D9 : List StD := [
([sw0,sw7,sw1,sw2,sw3,sw22,sw121],[[4,0,10003,43,10020],[4,10021,10001,10002,10003,10004],[5,10022,10003,10006,10001,10007],[20,10008,10003,43,10009,10010,10011],[22,10012,10003,43,10013,10014,10015],[12,10016,10003,43,10017,10018,10019],[4,10000],[4,5,10005],[4,10009,2,10008,30000],[4,10013,3,10012,30000],[4,10023,1,10016,7],[4,5,10037,10006,10002],[4,10009,10002,10008,10021],[4,10013,10002,10012,10021],[4,10023,10002,10016,10024,10025],[5,10009,10006,10008,10022],[5,10013,10006,10012,10022],[5,10026,10006,10016,10027,10028],[20,10013,10009,30000,10029,10034,22],[12,10016,10009,10023,10035,10036],[12,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw13,sw3,sw22,sw121],[[4,10000,10001,8,45,10003],[5,10005,10003,9,45,10001,10048],[16,0,10010,8,45,10003],[16,10008,10003,34,10009,10010,10011,19],[16,10012,10003,35,10013,10014,10015,23],[12,10016,10003,36,45,10017,10018,16,10019],[4,5,10037,10000,10005],[5,10002],[4,10009,10032,8,10008,10000,10049],[4,10013,10000,8,10012,10032,10050],[4,10023,10000,8,10016,10051,10052],[4,10006],[5,10009,10033,9,10008,10005,10053],[5,10013,10005,9,10012,10033,10054],[5,10026,10005,9,10016,10055,10056],[19,10009,2,8,10008,30000],[23,10013,3,8,10012,30000],[12,46,1,8,10016,7,26,30000],[19,10013,10009,30000,10029,10034,23],[12,10016,10009,46,10023,10035,19,10036],[12,10016,10013,46,10026,10030,23,10031]]),
([sw19,sw0,sw1,sw2,sw3,sw22,sw121],[[4,10001,0,10003,48],[4,10002],[4,45,10005],[4,10009,2,10034,30000],[4,10013,3,10029,30000],[4,10016,1,10026,7],[4,10000,10001,48,10003],[5,10022,10003,9,10006,10001,10007],[17,10008,10003,48,10009,10010,10011],[17,10012,10003,35,10013,10014,10015,22],[12,10016,10003,48,10017,10018,10019],[4,10006,10000,5,10076],[4,10009,10032,10008,10000,10049],[4,10013,10000,10012,10032,10050],[4,10023,10000,10016,10051,10052],[5,10009,10006,9,10008,10022],[5,10013,10006,9,10012,10022],[5,10026,10006,9,10016,10027,10028],[22,10013,10009,30000,10029,10034,49],[12,10016,10009,10023,10035,10036],[12,10016,10013,10026,10030,10031]]),
([sw108,sw0,sw1,sw2,sw3,sw22,sw121],[[5,10003,0,10001,50],[5,45,10000],[4,10006],[5,10009,2,10039,30000],[5,10013,3,10041,30000],[5,10016,1,10023,7],[4,10021,10001,8,10002,10003,10004],[5,10005,10003,50,10001,10048],[16,10008,10003,34,10009,10010,10011,19],[16,10012,10003,50,10013,10014,10015],[12,10016,10003,13,50,10017,10018,10019],[4,10002,5,10005,10076],[4,10009,10002,8,10008,10021],[4,10013,10002,8,10012,10021],[4,10023,10002,8,10016,10024,10025],[5,10009,10033,10008,10005,10053],[5,10013,10005,10012,10033,10054],[5,10026,10005,10016,10055,10056],[19,10013,10009,30000,10029,10034,51],[12,10016,10009,13,10023,10035,10036],[12,10016,10013,13,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw47,sw22,sw121],[[4,10000,10001,8,52,10003],[16,10005,10003,52,10006,10001,10007],[2,10008,10003,52,10010,10057],[16,0,10001,8,52,10003],[16,10012,10003,52,10013,10014,10015],[12,10016,10003,36,52,10017,10018,16,10019],[4,10006,10021,8,10005,10000,10058],[2,10080,4,10000,10008],[2,10002],[4,10013,10000,8,10012,10021],[4,10023,10000,8,10016,10081],[2,10034,10006,10008,10005,10053],[30000,5,10006,8,10005],[54,10013,10006,30000,10012,10033],[12,10026,10006,61,10016,10027,10028],[2,4,10009],[2,10013,10008,10029,10034,10059],[2,10016,10008,10023,61],[54,10013,3,8,10012,30000],[12,61,1,8,10016,7,26,30000],[12,10016,10013,61,10026,10030,54,10031]]),
([sw48,sw0,sw1,sw2,sw3,sw22,sw121],[[4,10001,0,10003,63],[2,10002],[4,10006,10033,30000,5],[2,4,10008],[4,10013,3,10012,30000],[4,10023,1,10016,7],[4,10000,10001,63,10003],[21,10005,10003,63,10006,10001,10007],[2,10039,10003,10009,10010,10011],[21,10012,10003,63,10013,10014,10015,22],[12,10016,10003,63,10017,10018,10019],[4,10006,10021,10005,10000,10058],[2,10009,4,10000,10062],[4,10013,10000,10012,10021],[4,10023,10000,10016,10081],[2,10009,10006,10039,10005],[22,10013,10006,30000,10012,10033],[12,10026,10006,10016,10027,10028],[2,10013,10009,10029,10039],[2,10016,10009,10023,10035,10036],[12,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw169,sw121],[[4,10032,10001,8,67,10003],[16,10005,10003,67,10006,10001,10007],[16,10008,10003,34,10009,10010,10011,19],[3,10012,10003,67,10014,10064],[16,0,10001,8,67,10003],[12,10016,10003,36,67,10017,10018,16,10019],[4,10006,10021,8,10005,10032],[4,10009,10032,8,10008,10021],[3,10131,4,10032,10012],[3,10002],[4,10023,10032,8,10016,10093],[19,10009,10006,30000,10008,10005],[3,10029,10006,10012,10033,10054],[22,5,10006,8,30000,10005],[12,10026,10006,41,10016,10027,10028],[3,10012,10009,10029,10034,10059],[19,2,10009,8,30000,10008],[12,10016,10009,41,10023,10035,19,10036],[3,4,10013],[3,10016,10012,10026,10065,10066],[12,10023,1,8,10016,7,22]]),
([sw117,sw0,sw1,sw2,sw3,sw22,sw121],[[4,10001,0,10003,70],[3,10002],[4,10006,10005,30000,5],[4,10009,2,10008,30000],[3,4,10012],[4,10023,1,10016,7],[4,10032,10001,70,10003],[25,10005,10003,70,10006,10001,10007],[25,10008,10003,70,10009,10010,10011],[3,10041,10003,10013,10014,10015],[12,10016,10003,70,10017,10018,10019],[4,10006,10021,10005,10032],[4,10009,10032,10008,10021],[3,10013,4,10032,10067],[4,10023,10032,10016,10093],[71,10009,10006,30000,10008,10005],[3,10013,10006,10041,10033],[12,10026,10006,10016,10027,10028],[3,10013,10009,10041,10034],[12,10016,10009,10023,10035,10036],[3,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw86,sw22,sw121],[[17,10000,10001,76,10002,10003,10004],[5,10005,10003,9,76,10001],[2,10008,10003,76,10010,10077],[17,0,10003,9,76,10001],[17,10012,10003,35,10013,10014,10015,23],[13,10016,10003,37,76,10017,10018,17,10019],[5,10022,10002,9,10005,10000,10058],[2,10039,10002,10008,10000,10049],[20,4,10002,9,30000,10000],[23,10013,10002,30000,10012,10032],[13,10023,10002,40,10016,10024,10025],[2,10132,5,10005,10008],[2,10006],[5,10013,10005,9,10012,10022],[5,10026,10005,9,10016,10133,10070],[2,5,10009],[2,10013,10008,10029,10039,10078],[2,10016,10008,10023,10060,10061],[20,10013,3,9,10012,30000],[13,10026,1,9,10016,7,20],[13,10016,10013,40,10026,10030,23,10031]]),
([sw110,sw0,sw1,sw2,sw3,sw22,sw121],[[5,10003,0,10001,77],[5,10002,4,10032,30000],[2,10006],[2,5,10008],[5,10013,3,10012,30000],[5,10023,1,10016,7],[21,10000,10001,77,10002,10003,10004],[5,10005,10003,77,10001],[2,10034,10003,10009,10010,10011],[21,10012,10003,77,10013,10014,10015],[13,10016,10003,77,10017,10018,10019],[5,10022,10002,10005,10000,10058],[2,10009,10002,10034,10000],[78,10013,10002,30000,10012,10032],[13,10023,10002,10016,10024,10025],[2,10009,5,10005,10063],[5,10013,10005,10012,10022],[5,10026,10005,10016,10133,10070],[2,10013,10009,10029,10034],[2,10016,10009,10023,10035,10036],[13,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw120,sw121],[[17,10000,10001,79,10002,10003,10004],[5,10033,10003,9,79,10001],[17,10008,10003,79,10009,10010,10011,57],[3,10012,10003,79,10014,10079],[17,0,10003,9,79,10001],[13,10016,10003,37,79,10017,10018,17,10019],[5,10022,10002,9,10033,10000],[57,10009,10002,30000,10008,10000],[3,10041,10002,10012,10032,10050],[30000,4,10002,9,10000],[13,10023,10002,80,10016,10024,10025],[5,10009,10033,9,10008,10022],[3,10084,5,10033,10012],[3,10006],[5,10026,10033,9,10016,10113],[3,10012,10009,10041,10034,10078],[57,2,10009,9,30000,10008],[13,10016,10009,80,10023,10035,57,10036],[3,5,10013],[3,10016,10012,10026,80],[13,80,1,9,10016,7,27,30000]]),
([sw153,sw0,sw1,sw2,sw3,sw22,sw121],[[5,10003,0,10001,82],[5,10002,4,10000,30000],[3,10006],[5,10009,2,10008,30000],[3,5,10012],[5,10026,1,10016,7],[25,10000,10001,82,10002,10003,10004],[5,10033,10003,82,10001],[20,10008,10003,82,10009,10010,25,10011],[3,10029,10003,10013,10014,10015],[13,10016,10003,82,10017,10018,10019],[5,10022,10002,10033,10000],[20,10009,10002,30000,10008,10000],[3,10013,10002,10029,10032],[13,10023,10002,10016,10024,10025],[5,10009,10033,10008,10022],[3,10013,5,10033,10068],[5,10026,10033,10016,10113],[3,10013,10009,10029,10034],[13,10016,10009,10023,10035,10036],[3,10016,10013,10026,10030,10031]]),
([sw0,sw1,sw2,sw3,sw22,sw119,sw121],[[21,10000,10001,83,10002,10003,10004],[21,10005,10003,83,10006,10001,10007],[2,10034,10003,83,10010],[3,10029,10003,83,10014,10038],[21,0,10003,10,83,10010],[14,10016,10003,38,83,10017,10018,21,10019],[30000,10006,10002,10005,10000],[2,10039,10002,10034,10000],[3,10041,10002,10029,10032,10042],[24,4,10002,10,30000,10000],[14,10023,10002,42,10016,10024,10025],[2,10034,10006,10039,10005],[3,10029,10006,10041,10033,10044],[24,5,10006,10,30000,10005],[14,10026,10006,42,10016,10027,10028],[2,10045,10034,10029,3],[2,3,10009],[2,10016,10034,10023,10046],[2,10013],[3,10016,10029,10026,10047],[14,10016,1,10,10023,7,24]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C9x0 : levelOK true stop_T stop_t 8 (stop_D8.map Prod.fst) ((stop_D9.drop (0*16)).take 16) = true := by decide +kernel
theorem stop_I9 : LevelN true stop_T 9 stop_D9 := levelStep stop_B stop_W stop_I8 (chunks 16 stop_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C9x0
  ))
noncomputable def stop_D10 : List StD := [
([sw0,sw1,sw2,sw3,sw22,sw121],[[0,10000,10001,10002,10003,10004],[0,10005,10003,10006,10001,10007],[0,10008,10003,10009,10010,10011],[0,10012,10003,10013,10014,10015],[0,10016,10003,10017,10018,10019],[30000,10006,10002,10005,10000],[2,10009,10002,30000,10008,10000],[3,10013,10002,30000,10012,10032],[1,10023,10002,10016,10024,10025],[2,10009,10006,30000,10008,10005],[3,10013,10006,30000,10012,10033],[1,10026,10006,10016,10027,10028],[2,10013,10009,30000,10029,10034,3],[1,10016,10009,10023,10035,10036],[1,10016,10013,10026,10030,10031]])
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stop_C10x0 : levelOK true stop_T stop_t 9 (stop_D9.map Prod.fst) ((stop_D10.drop (0*16)).take 16) = true := by decide +kernel
theorem stop_I10 : LevelN true stop_T 10 stop_D10 := levelStep stop_B stop_W stop_I9 (chunks 16 stop_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stop_C10x0
  ))
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_I10 (by decide +kernel)

open PEqualNP.MetaComplexity

def tableFunction (x : Fin 6 → Bool) : Bool :=
  (18369895808706996904 : ℕ).testBit (tableIndex x)

def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stop_T
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = tableFunction (sample r) := by unfold tableFunction; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem physical (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = tableFunction x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    change bit r ((execute C.gates theInputs).getD C.output zero) = bit r graph
    rw [theTable r]
    exact (theEval C legal C.output r).trans (computes (sample r))
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W stop_T) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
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

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stop_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall (h : HasCircuitSize 6 tableFunction 10) : False := by
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 10 := hs
  have hle : C.gates.countP (fun q => !isNot q) ≤ C.gates.length := List.countP_le_length
  obtain ⟨k,hk,run⟩ := physical C legal correct
  exact excludes (u:=true) (L:=11) stop_L k (by omega) run

def tableWitness : Circuit :=
  ⟨[⟨.or, [5, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 tableFunction 11 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 6 tableFunction t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79314__k11

theorem PEqualNP.Outside.V_meta_79314__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808706996904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369895808706996904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79314__k11.upper, PEqualNP.Outside.V_meta_79314__k11.lower⟩
