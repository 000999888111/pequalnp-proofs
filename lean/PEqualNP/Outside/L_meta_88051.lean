import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88051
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
def w2 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w3 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w5 : Nat := 0xffffffff00000000ffffffff00000000
def w6 : Nat := 0x88888888888888888888888888888888
def w7 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w8 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w9 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w10 : Nat := 0xf000f000f000f000f000f000f000f000
def w11 : Nat := 0xf000f000f000f000f000f000f000f00
def w12 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w13 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w14 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w15 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w16 : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w17 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w18 : Nat := 0x44444444444444444444444444444444
def w19 : Nat := 0x80808080808080808080808080808080
def w20 : Nat := 0xcccccccc00000000cccccccc00000000
def w21 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w22 : Nat := 0xeeee0000eeee0000eeee0000eeee
def w23 : Nat := 0xf000f000f000f000f000f000f000f0
def w24 : Nat := 0x2222aaaa2222aaaa2222aaaa2222aaaa
def w25 : Nat := 0x88cc88cc88cc88cc88cc88cc88cc88cc
def w26 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w27 : Nat := 0xfafafafafafafafafafafafafafafafa
def w28 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w29 : Nat := 0xf0f0f0f000000000f0f0f0f00000000
def w30 : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w31 : Nat := 0x70707070707070707070707070707070
def w32 : Nat := 0x7070f0f07070f0f07070f0f07070f0f0
def w33 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w34 : Nat := 0xff00ff0000000000ff00ff0000000000
def w35 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w36 : Nat := 0xff00ff0000000000ff00ff00000000
def w37 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w38 : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w39 : Nat := 0xf000f00ff00ff000f000f00ff00ff00
def w40 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w41 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w42 : Nat := 0xeac0eac0eac0eac0eac0eac0eac0eac0
def w43 : Nat := 0xf000f0f0f0f0f000f000f0f0f0f0f0
def w44 : Nat := 0xa000a000a000a000a000a000a000a000
def w45 : Nat := 0xf300f300f300f300f300f300f300f300
def w46 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w47 : Nat := 0xfafafafa00000000fafafafa00000000
def w48 : Nat := 0xffcc0000ffcc0000ffcc0000ffcc
def w49 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w50 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w51 : Nat := 0x55555555000000005555555500000000
def w52 : Nat := 0x88888888cccccccc88888888cccccccc
def w53 : Nat := 0xcccc8080cccc8080cccc8080cccc8080
def w54 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee00
def w55 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w56 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w57 : Nat := 0xff00a000ff00a000ff00a000ff00a000
def w58 : Nat := 0xff88ff88ff88ff88ff88ff88ff88ff88
def w59 : Nat := 0xffff8080ffff8080ffff8080ffff8080
def w60 : Nat := 0xc0c0c0ccccccccc0c0c0c0ccccccccc
def w61 : Nat := 0x3f003f003f003f003f003f003f003f00
def w62 : Nat := 0x44444444cccccccc44444444cccccccc
def w63 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w64 : Nat := 0x55005500550055005500550055005500
def w65 : Nat := 0x88808880888088808880888088808880
def w66 : Nat := 0x88880000888800008888000088880000
def w67 : Nat := 0xccffccff00000000ccffccff00000000
def w68 : Nat := 0xf000ff00f000ff00f000ff00f000ff00
def w69 : Nat := 0xf800f800f800f800f800f800f800f800
def w70 : Nat := 0xf888f888f888f888f888f888f888f888
def w71 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w72 : Nat := 0xff33ff3300000000ff33ff3300000000
def w73 : Nat := 0xffccffccffccffccffccffccffccffcc
def w74 : Nat := 0xffff00aaffff00aaffff00aaffff00aa
def w75 : Nat := 0xffff00f0ffff00f0ffff00f0ffff00f0
def w76 : Nat := 0x4c4c00004c4c00004c4c00004c4c
def w77 : Nat := 0x8888000088880000888800008888
def w78 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def w79 : Nat := 0xee00ee00ee00ee00ee00ee00ee00ee
def w80 : Nat := 0xff5fff0000000000ff5fff00000000
def w81 : Nat := 0x4cc04cc04cc04cc04cc04cc04cc04cc
def w82 : Nat := 0x8cc08cc08cc08cc08cc08cc08cc08cc
def w83 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w84 : Nat := 0xeee0eee0eee0eee0eee0eee0eee0eee
def w85 : Nat := 0x222222aa222222aa222222aa222222aa
def w86 : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w87 : Nat := 0x70007000700070007000700070007000
def w88 : Nat := 0x88008800880088008800880088008800
def w89 : Nat := 0x88888888aaaaaaaa88888888aaaaaaaa
def w90 : Nat := 0x88aa88aa88aa88aa88aa88aa88aa88aa
def w91 : Nat := 0x88f888f888f888f888f888f888f888f8
def w92 : Nat := 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w93 : Nat := 0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w94 : Nat := 0xaf00af00af00af00af00af00af00af00
def w95 : Nat := 0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w96 : Nat := 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w97 : Nat := 0xeeeeeeee00000000eeeeeeee00000000
def w98 : Nat := 0xf0000000f0000000f0000000f0000000
def w99 : Nat := 0xf000f000ff00ff00f000f000ff00ff00
def w100 : Nat := 0xf000f0f0f000f0f0f000f0f0f000f0f0
def w101 : Nat := 0xf030f030f030f030f030f030f030f030
def w102 : Nat := 0xf080f080f080f080f080f080f080f080
def w103 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w104 : Nat := 0xf500f500f500f500f500f500f500f500
def w105 : Nat := 0xff000000ff000000ff000000ff000000
def w106 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w107 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w108 : Nat := 0xf0c00000f0c00000f0c00000f0c
def w109 : Nat := 0x5f5f0000000000005f5f00000000
def w110 : Nat := 0xf8f80000f8f80000f8f80000f8f8
def w111 : Nat := 0xfafa0000fafa0000fafa0000fafa
def w112 : Nat := 0xfecc0000fecc0000fecc0000fecc
def w113 : Nat := 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa
def w114 : Nat := 0xcc00cccccccccc00cc00cccccccccc
def w115 : Nat := 0xcc4ccc00cc4ccc00cc4ccc00cc4ccc
def w116 : Nat := 0x5ff05ff0000000005ff05ff00000000
def w117 : Nat := 0x8880888088808880888088808880888
def w118 : Nat := 0x8aa08aa08aa08aa08aa08aa08aa08aa
def w119 : Nat := 0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa
def w120 : Nat := 0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa
def w121 : Nat := 0xace0ace0ace0ace0ace0ace0ace0ace
def w122 : Nat := 0xaff0aff000000000aff0aff00000000
def w123 : Nat := 0xaff0aff0a0a0a0a0aff0aff0a0a0a0a
def w124 : Nat := 0xc000c000c000c000c000c000c000c00
def w125 : Nat := 0xc000c00cc00cc000c000c00cc00cc00
def w126 : Nat := 0xc4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c
def w127 : Nat := 0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c
def w128 : Nat := 0xcae0cae0cae0cae0cae0cae0cae0cae
def w129 : Nat := 0xccc0ccc00cc00cc0ccc0ccc00cc00cc
def w130 : Nat := 0xccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c
def w131 : Nat := 0xcff0cff000000000cff0cff00000000
def w132 : Nat := 0xcff0cff0c0c0c0c0cff0cff0c0c0c0c
def w133 : Nat := 0xe000e000e000e000e000e000e000e00
def w134 : Nat := 0xe0e0e0eeeeeeeee0e0e0e0eeeeeeeee
def w135 : Nat := 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w136 : Nat := 0xfff00000fff00000fff00000fff0000
def w137 : Nat := 0x2020a0a02020a0a02020a0a02020a0a0
def w138 : Nat := 0x22222222aaaaaaaa22222222aaaaaaaa
def w139 : Nat := 0x2222a2a22222a2a22222a2a22222a2a2
def w140 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w141 : Nat := 0x22aaaaaa22aaaaaa22aaaaaa22aaaaaa
def w142 : Nat := 0x2aaaaaaa2aaaaaaa2aaaaaaa2aaaaaaa
def w143 : Nat := 0x3000f0003000f0003000f0003000f000
def w144 : Nat := 0x30f0f0f030f0f0f030f0f0f030f0f0f0
def w145 : Nat := 0x33ff20a033ff20a033ff20a033ff20a0
def w146 : Nat := 0x4c004c004c004c004c004c004c004c00
def w147 : Nat := 0x4c0c4c0c4c0c4c0c4c0c4c0c4c0c4c0c
def w148 : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w149 : Nat := 0x4ccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc
def w150 : Nat := 0x5d0c5d0c5d0c5d0c5d0c5d0c5d0c5d0c
def w151 : Nat := 0x7000f0f07000f0f07000f0f07000f0f0
def w152 : Nat := 0x707070f0707070f0707070f0707070f0
def w153 : Nat := 0x70f0f0f070f0f0f070f0f0f070f0f0f0
def w154 : Nat := 0x77007700770077007700770077007700
def w155 : Nat := 0x7700ff007700ff007700ff007700ff00
def w156 : Nat := 0x77707770777077707770777077707770
def w157 : Nat := 0x77770000777700007777000077770000
def w158 : Nat := 0x77778888777788887777888877778888
def w159 : Nat := 0x80008000800080008000800080008000
def w160 : Nat := 0x80808888808088888080888880808888
def w161 : Nat := 0x8080aaaa8080aaaa8080aaaa8080aaaa
def w162 : Nat := 0x8080f0f08080f0f08080f0f08080f0f0
def w163 : Nat := 0x80f080f080f080f080f080f080f080f0
def w164 : Nat := 0x8888f0f08888f0f08888f0f08888f0f0
def w165 : Nat := 0x8888f8f88888f8f88888f8f88888f8f8
def w166 : Nat := 0x88cc88cc00cc00cc88cc88cc00cc00cc
def w167 : Nat := 0x88ff88ff8888888888ff88ff88888888
def w168 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w169 : Nat := 0x8c008c008c008c008c008c008c008c00
def w170 : Nat := 0x8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c
def w171 : Nat := 0x8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0c
def w172 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w173 : Nat := 0x8f008f008f008f008f008f008f008f00
def w174 : Nat := 0x8f888f888f888f888f888f888f888f88
def w175 : Nat := 0xa0000000a0000000a0000000a0000000
def w176 : Nat := 0xa000f0f0a000f0f0a000f0f0a000f0f0
def w177 : Nat := 0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
def w178 : Nat := 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w179 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w180 : Nat := 0xa888a888a888a888a888a888a888a888
def w181 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w182 : Nat := 0xa8fca8fca8fca8fca8fca8fca8fca8fc
def w183 : Nat := 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa
def w184 : Nat := 0xaa00aa00ff00ff00aa00aa00ff00ff00
def w185 : Nat := 0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w186 : Nat := 0xaa22aa22aa22aa22aa22aa22aa22aa22
def w187 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w188 : Nat := 0xaaeeaaee00cc00ccaaeeaaee00cc00cc
def w189 : Nat := 0xaafaaafa00f000f0aafaaafa00f000f0
def w190 : Nat := 0xae0cae0cae0cae0cae0cae0cae0cae0c
def w191 : Nat := 0xaeaeaeae0c0c0c0caeaeaeae0c0c0c0c
def w192 : Nat := 0xaeeeaeee0ccc0cccaeeeaeee0ccc0ccc
def w193 : Nat := 0xb030b030b030b030b030b030b030b030
def w194 : Nat := 0xbb00bb00bb00bb00bb00bb00bb00bb00
def w195 : Nat := 0xc0c00000c0c00000c0c00000c0c00000
def w196 : Nat := 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w197 : Nat := 0xc800c800c800c800c800c800c800c800
def w198 : Nat := 0xc888c888c888c888c888c888c888c888
def w199 : Nat := 0xc8c8c8c8fafafafac8c8c8c8fafafafa
def w200 : Nat := 0xc8fac8fac8fac8fac8fac8fac8fac8fa
def w201 : Nat := 0xc8ffc8ff00000000c8ffc8ff00000000
def w202 : Nat := 0xc8ffc8ffc8c8c8c8c8ffc8ffc8c8c8c8
def w203 : Nat := 0xcc008000cc008000cc008000cc008000
def w204 : Nat := 0xcc00cc0000000000cc00cc0000000000
def w205 : Nat := 0xcc00cc00cccccccccc00cc00cccccccc
def w206 : Nat := 0xcc00cc00ff00ff00cc00cc00ff00ff00
def w207 : Nat := 0xcc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0c
def w208 : Nat := 0xcc44cc44cc44cc44cc44cc44cc44cc44
def w209 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w210 : Nat := 0xccc0ccc000000000ccc0ccc000000000
def w211 : Nat := 0xcccc80cccccc80cccccc80cccccc80cc
def w212 : Nat := 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8
def w213 : Nat := 0xeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0
def w214 : Nat := 0xf000f000f0f0f0f0f000f000f0f0f0f0
def w215 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w216 : Nat := 0xf0f000f0f0f000f0f0f000f0f0f000f0
def w217 : Nat := 0xf333f33300000000f333f33300000000
def w218 : Nat := 0xf8f8f8f800000000f8f8f8f800000000
def w219 : Nat := 0xf8f8f8f888888888f8f8f8f888888888
def w220 : Nat := 0xf8fcf8fc00000000f8fcf8fc00000000
def w221 : Nat := 0xf8fcf8fc88cc88ccf8fcf8fc88cc88cc
def w222 : Nat := 0xf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fc
def w223 : Nat := 0xfa50fa50fa50fa50fa50fa50fa50fa50
def w224 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w225 : Nat := 0xfac8fac8fac8fac8fac8fac8fac8fac8
def w226 : Nat := 0xfaf0faf000000000faf0faf000000000
def w227 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w228 : Nat := 0xfafefafe00cc00ccfafefafe00cc00cc
def w229 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w230 : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000
def w231 : Nat := 0xff0cff0cff0cff0cff0cff0cff0cff0c
def w232 : Nat := 0xff88ff00ff88ff00ff88ff00ff88ff00
def w233 : Nat := 0xffaaffaa00000000ffaaffaa00000000
def w234 : Nat := 0xffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8
def w235 : Nat := 0xfff0fff000000000fff0fff000000000
def w236 : Nat := 0xffffa0a000000000ffffa0a000000000
def w237 : Nat := 0xffffa0aaffffa0aaffffa0aaffffa0aa
def w238 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w239 : Nat := 0xfffff0fafffff0fafffff0fafffff0fa
def w240 : Nat := 0xfffffafafffffafafffffafafffffafa
def s1_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by intro s hs; cases hs
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[(5,4),(14,12),(3,1),(9,1),(14,10),(5,1),(14,6),(3,2),(9,8),(5,6),(3,0),(7,1),(7,6),(9,0),(11,1)],[],[[2],[1,2],[1],[2,1],[1,2,1]])
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGood s1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s1_D5 : List StD := [
([w0,w1,w3,w2],[[1,0,2,7,5001],[5002,4,7,5,0,5000],[5003,6,0,3,8],[5,2,4,1,5000,5001],[5000,3,2,6,1,5004],[5001,3,5,6,4,5002,5003]])]
noncomputable def s1_D4 : List StD := [
([w6,w0,w1,w3,w2],[[7],[2],[4,5000,5001],[6,5004],[9,1,0],[4,0,5],[0,3,6],[5,1,4],[3,1,6],[5,4]]),
([w0,w1,w26,w3,w2],[[9,7,2],[0],[7,5,4],[7,3,6],[1],[2,4,5],[2,6,3],[5002,4,5000],[5003,6],[5,4]]),
([w49,w0,w1,w3,w2],[[0],[1,2],[4,5],[3],[1,2],[4,5],[6,8,13],[2,1],[2,1],[5,4]]),
([w18,w0,w1,w3,w2],[[7],[1],[5,4],[3,6],[0,2,10],[4,0,5],[0,3,6],[2,4,5],[2,6,3],[5,4]]),
([w0,w15,w1,w3,w2],[[0,12],[0,2,7],[7,0],[0,3,6],[1],[4],[3,6],[5,2],[2,6,3],[5,6,3]]),
([w0,w1,w3,w71,w2],[[1,7,0],[7,0],[8,0],[0,3,6],[1,4],[2],[3,1,6],[5],[3,4,6],[3,6]]),
([w13,w0,w1,w3,w2],[[0,7],[2],[4,5000,5001],[6],[1,7,0],[7,0],[0,3,8],[5,1,4],[3,1,14],[5,4]])]
noncomputable def s1_D3 : List StD := [
([w0,w1,w3,w58],[[1,9,0],[4,0,5],[0,3,7],[5,1,4],[3,1,2],[5,4]]),
([w63,w0,w3,w2],[[1,2],[2,1],[2,1],[7,0],[0,3,6],[5,4]]),
([w0,w38,w3,w2],[[1,2],[8,0],[0,3,6],[2,1],[2,1],[5,6,3]]),
([w79,w0,w1,w3],[[6,7,0],[1,2],[4,5],[1,2],[7,5,4],[2,1]]),
([w0,w15,w71,w2],[[1,9,0],[8,0],[0,3,6],[11],[3,1,6],[2,6,3]]),
([w0,w1,w3,w231],[[1,7,0],[7,0],[0,7],[5,1,4],[3,1,2],[5,4]]),
([w0,w196,w3,w2],[[1,2],[7,0],[0,3,6],[2,1],[2,1],[5,6,3]])]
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C4x0 : levelOK true s1_T s1_t 3 (s1_D3.map Prod.fst) ((s1_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s1_I4 : LevelN true s1_T 4 s1_D4 := levelStep s1_B s1_W s1_I3 (chunks 32 s1_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C5x0 : levelOK true s1_T s1_t 4 (s1_D4.map Prod.fst) ((s1_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s1_I5 : LevelN true s1_T 5 s1_D5 := levelStep s1_B s1_W s1_I4 (chunks 32 s1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s1_C5x0
  ))
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_I5 (by decide +kernel)
def s2_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by intro s hs; cases hs
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[(3,1),(3,2),(5,1),(5,4),(6,2),(6,4)],[],[])
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGood s2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s2_D3 : List StD := [
([w0,w1,w3],[[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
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
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_I3 (by decide +kernel)
def s3_T : Nat := 0xe888e888e888e888e888e888e888e888
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
theorem s3_S0 : SliceN true s3_R s3_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(0xff00000000000000ff00,4,[0,1,2])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_S0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[(3,1),(3,2),(13,12),(14,12),(13,5),(13,9),(14,6),(14,10)],[],[])
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGood s3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s3_D4 : List StD := [
([w0,w1,w3,w2],[[3,2,0,1],[7,1,5,2],[6,1,4,2],[5,0,7,3],[4,0,6,3],[500]])]
def s3_D3 : List StD := []
theorem s3_I3 : LevelN true s3_T 3 s3_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s3_C4x0 : levelOK true s3_T s3_t 3 (s3_D3.map Prod.fst) ((s3_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s3_I4 : LevelN true s3_T 4 s3_D4 := levelStep s3_B s3_W s3_I3 (chunks 32 s3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s3_C4x0
  ))
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_I4 (by decide +kernel)
def s4_T : Nat := 0xe8888880e8888880e8888880e8888880
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
theorem s4_S0 : SliceN true s4_R s4_T (0xcccccccc00000000cccccccc,6,[0,2,3,4]) := mkSlice (w:=2) s4_B s1_B s1_L (by decide +kernel)
theorem s4_S1 : SliceN true s4_R s4_T (0xaaaaaaaa00000000aaaaaaaa,6,[1,2,3,4]) := mkSlice (w:=1) s4_B s1_B s1_L (by decide +kernel)
theorem s4_S2 : SliceN true s4_R s4_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s4_B s3_B s3_L (by decide +kernel)
theorem s4_S3 : SliceN true s4_R s4_T (0xff00ff0000000000ff00ff00,5,[0,1,2,4]) := mkSlice (w:=8) s4_B s3_B s3_L (by decide +kernel)
theorem s4_S4 : SliceN true s4_R s4_T (0xf0f0f0f000000000f0f0f0f0,5,[0,1,3,4]) := mkSlice (w:=4) s4_B s3_B s3_L (by decide +kernel)
theorem s4_S5 : SliceN true s4_R s4_T (0xff00000000000000ff000000,4,[0,1,2]) := mkSlice (w:=24) s4_B s2_B s2_L (by decide +kernel)
theorem s4_S6 : SliceN true s4_R s4_T (0xf0f0000000000000f0f00000,4,[0,1,3]) := mkSlice (w:=20) s4_B s2_B s2_L (by decide +kernel)
theorem s4_S7 : SliceN true s4_R s4_T (0xf000f00000000000f000f000,4,[0,1,4]) := mkSlice (w:=12) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(0xcccccccc00000000cccccccc,6,[0,2,3,4]),(0xaaaaaaaa00000000aaaaaaaa,6,[1,2,3,4]),(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xff00ff0000000000ff00ff00,5,[0,1,2,4]),(0xf0f0f0f000000000f0f0f0f0,5,[0,1,3,4]),(0xff00000000000000ff000000,4,[0,1,2]),(0xf0f0000000000000f0f00000,4,[0,1,3]),(0xf000f00000000000f000f000,4,[0,1,4])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_S0,s4_S1,s4_S2,s4_S3,s4_S4,s4_S5,s4_S6,s4_S7,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(4,[]),(0,[]),(5,[]),(1,[]),(7,[]),(6,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(2,[(0,2,3)]),(1,[(0,1,2)]),(1,[(0,0,1)]),(1,[(1,1,2)]),(0,[(3,3,0)]),(0,[(3,3,1)]),(1,[(0,0,3)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(1,[(0,1,2),(1,1,2)]),(1,[(2,1,2)]),(1,[(2,3,1)]),(1,[(3,0,1)]),(0,[(0,1,0)]),(0,[(0,1,2)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(3,[(0,2,3)]),(0,[(0,1,2),(1,1,2)]),(0,[(1,1,2)]),(0,[(1,1,3)]),(0,[(2,0,3)]),(0,[(2,1,2),(1,4,3)]),(0,[(2,1,3)]),(0,[(2,3,2),(3,4,1)]),(1,[(0,0,3),(3,4,1)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,0,1)]),(1,[(3,1,2)]),(1,[(3,3,1)]),(3,[(2,2,3)]),(4,[(0,2,3)]),(0,[(0,0,1),(1,4,3)]),(0,[(0,0,2)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,1,3)]),(0,[(1,0,1),(2,4,3)]),(0,[(1,0,2),(0,4,1)]),(0,[(1,1,3),(0,1,3)]),(1,[(0,0,1),(3,4,3)]),(1,[(2,1,2),(1,4,3)]),(1,[(2,1,3)]),(1,[(2,3,2),(3,4,1)]),(1,[(3,0,3)]),(1,[(3,1,3),(3,4,2)]),(2,[(0,0,1),(0,2,3)]),(2,[(0,0,2),(0,2,3)]),(2,[(0,3,2)]),(3,[(3,2,3)]),(4,[(2,2,3)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[(30,26),(30,28),(30,22),(29,28),(30,14),(7,5),(11,3),(11,10),(29,13),(19,3),(29,21),(29,25),(7,3),(11,9),(7,6),(19,18),(19,17),(11,14),(15,13),(23,22),(7,21),(19,2),(27,26),(7,22),(23,3),(7,1),(7,2),(11,13),(15,3),(15,14),(19,16),(29,9),(7,13),(11,12),(19,22),(19,26),(23,17),(29,17)],[],[[3],[0],[2],[2,3],[2,3,2],[0,2,3],[3,2],[0,3,2],[0,2],[0,2,3,2],[0,3]])
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGood s4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s4_D8 : List StD := [
([w0,w1,w3,w2,w4],[[1,3,503,5,505],[0,7,505,3,5003],[5002,2,14,505,3,5000],[5006,4,7,505,3],[5001,11,13,503,1,5005],[5008,10,5,503,1,5010],[5007,8,5,503,1,5001],[6,12,2,0,5000,5003],[5000,9,12,4,0,5004],[5003,9,6,4,2,5002,5006]])]
noncomputable def s4_D7 : List StD := [
([w6,w0,w1,w3,w2,w4],[[503],[503,505],[0,12,502,5003],[5002,2,6,500,5000],[5006,4,9,501],[503,505],[505,0,3],[505,5002,2,3],[505,5006,4,3],[503,5001,11,1],[503,5008,10,1],[503,5007,8,1],[6,12,2,0,5000,5003],[5000,9,12,4,0,5004],[5003,9,6,4,2,5002,5006]]),
([w8,w0,w1,w3,w2,w4],[[505,502],[1,508,5,5005],[505],[2,506,10,5005],[5000,4,507,8,5009],[505,1,7],[505,502,0],[505,15,7],[505,7,15],[13,508,1,502,5005],[10,5,508,1,506],[5000,8,5,508,1,507],[506,6,2,0,5003],[507,9,5000,4,0,5004],[9,6,507,4,506]]),
([w78,w0,w1,w3,w2,w4],[[505,501,7],[501,503,5007,5],[501,502,12,507],[501,500,6,504],[505],[505,3,15],[505,15,3],[505,15,3],[505,501,4],[507,11,0],[504,10,2],[501,5,4],[504,6,2],[501,507,12],[501,504,6]]),
([w0,w1,w10,w3,w2,w4],[[1,3,524,5,511],[506,7,505],[506,7,12],[506,5002,14,6],[5006,4,7,511,3,504],[506,5001,5,503],[506,5001,13,12],[506,5008,5,6],[5007,8,5,524,1,504],[500],[502],[506,9,501],[500,502,6,12],[507,9,12,4,504],[504,9,6,4,507]]),
([w0,w1,w3,w2,w21,w4],[[1,3,529,5,513],[502,0,11],[500,2,10],[500,15,505],[504,4,8],[502,11,0],[500,10,2],[500,5001,16,503],[504,8,4],[500,502],[500,502,12],[502,504,9],[500,6],[500,504,9],[500,504,9]]),
([w35,w0,w1,w3,w2,w4],[[501,505,5004,14],[501,503,5009,5],[501,507,12],[501,500,5000,504,5003],[501,4],[1,3,533,5,552],[507,0,11],[504,2,10],[501,7,9],[507,11,0],[504,10,2],[501,5001,5,9],[504,6,2],[501,9,502,24],[501,9,504,6]])]
noncomputable def s4_D6 : List StD := [
([w19,w6,w0,w1,w3,w2,w4],[[526],[526],[538],[12],[2,5000,5003],[4,5004],[7],[13],[0],[2,6],[4,9],[508,3],[0,3,11],[2,3,10],[4,3,8],[11,1,0],[10,1,2],[8,1,4],[6,0,2],[9,0,4],[6,2]]),
([w19,w0,w1,w3,w2,w4],[[5003,526],[5005,508,5],[509],[2,5000,500,5003],[4,5000,501,5004],[1,3,13,7],[0,7,11,3],[2,15,10,3],[4,7,8,3],[11,13,0,1],[10,16,2,1],[8,13,4,1],[6,2,0,5003],[9,5000,4,0,5004],[9,6,4,2]]),
([w6,w0,w1,w3,w46,w2,w4],[[14],[5],[502,12],[509],[2,6],[4,9],[525,3],[3,12],[503,3,509],[2,3,10],[4,3,8],[5001,1,12],[505,1,503],[10,1,2],[8,1,4],[0],[6,2],[12,4,9],[5002,2,5000],[5006,4],[6,2]]),
([w77,w6,w0,w1,w3,w2,w4],[[517],[517],[516],[0,12],[2,6],[9],[15],[16],[0,12],[2,6],[4,501],[531,3],[0,3,11],[2,3,10],[4,3,8],[11,1,0],[10,1,2],[8,1,4],[6,0,2],[12,0],[6,2]]),
([w31,w6,w0,w1,w3,w2,w4],[[525],[509,3],[522,1],[0],[6,2],[9,4],[7],[13],[12,5003],[2,6],[4,9],[509,3],[3,12],[2,3,10],[4,3,8],[5001,1,12],[10,1,2],[8,1,4],[6,2],[12,4,9],[6,2]]),
([w31,w0,w1,w3,w2,w4],[[7,509,3,525],[13,509,1],[508],[6,2,500,5003],[9,5000,4,501,5004],[1,3,13,7],[522,7,3],[2,15,10,3],[4,7,8,3],[509,13,1],[10,16,2,1],[8,13,4,1],[6,12,2,5000],[9,12,4,5000],[9,6,4,2]]),
([w6,w8,w1,w3,w2,w4],[[3,7,503,508,502],[505],[0,7,502],[2,15,6,7],[4,7,9,15],[1,3,508,5005],[505],[2,10,3,5005],[4,5000,8,3,5009],[508,1],[10,2,1,508],[8,5000,4,1,508],[6,2,0,5003],[9,5000,4,0,5004],[9,6,4,2]]),
([w6,w0,w1,w10,w3,w2,w4],[[7],[5],[506],[12,502],[5002,6,500],[4,9],[524,3],[3,505],[3,12],[5002,3,6],[4,3,8],[5001,1,503],[5001,1,12],[5008,1,6],[8,1,4],[0],[2],[9,4],[6,12],[12,4,9],[6,4,9]]),
([w6,w0,w1,w3,w2,w21,w4],[[7],[5],[0,502],[2,500,5002],[500],[4,9],[529,3],[0,3,11],[2,3,10],[3,505],[4,3,8],[11,1,0],[10,1,2],[5001,1,503],[8,1,4],[0,2],[12],[9,0,4],[6],[9,2,4],[9,4]]),
([w35,w6,w0,w1,w3,w2,w4],[[501,5004],[3,505,5004],[1,503,5009],[12],[2,5000,5003],[4],[7],[5],[0,502],[2,6],[9,501],[533,3],[0,3,11],[2,3,10],[3,9],[11,1,0],[10,1,2],[5001,1,9],[6,0,2],[9,0,24],[6,2]]),
([w19,w8,w0,w1,w3,w2,w4],[[508],[5003],[5],[522],[2,506,5003],[4,507,5004],[3],[508,5005],[11],[2,10],[4,8],[1,7,13],[17,0,7],[2,7,10],[7,8,4],[13,1],[10,1,2],[13,1],[6,0,2],[9,0,4],[6,2]]),
([w24,w0,w41,w1,w3,w2,w4],[[3],[518],[501,5,503],[0,11],[2,10],[514,8],[15,516],[5,15],[0,11],[2,10],[8,15],[1],[11,0],[10,2],[4],[11,5,0],[5,2,13],[20,8,5],[6,0,2],[12,0],[6,2]]),
([w24,w0,w1,w3,w2,w4],[[517],[1,514,5],[0,11,502,5010],[2,5002,10,500,5005],[4,514,8,518],[1,514,5],[0,15,11,19],[2,15,10,22],[4,8,15,516],[11,13,0,1],[10,5,2,1],[8,5,4,1],[6,12,2,0],[12,4,0],[5002,6,4,2]]),
([w44,w8,w0,w1,w3,w2,w4],[[520],[506],[1,18],[520],[10],[4,8],[14],[1,5],[12],[506,5005],[4,8],[1,5],[17,0,7],[2,7,6],[7,8,4],[13,1],[5,1],[5,1],[6,0,2],[9,0,4],[6,2]]),
([w44,w0,w1,w3,w2,w4],[[506],[1,18,503,5007],[5010,520],[5005,539],[4,8,501,5007],[1,5,7,511],[0,7,12,14],[2,14,6,7],[4,7,8,15],[13,0,1,506],[5002,5,2,1,506],[8,5,4,1],[6,12,2,0],[9,12,4,0],[9,6,4,2]]),
([w30,w0,w41,w1,w3,w2,w4],[[7,3],[530],[13,5],[11],[2,10],[515,8],[3,15],[3,5,7],[0,3,7],[2,3,14],[7,3],[16],[0,507],[10,2],[9],[13,5],[5,2,13],[20,8,5],[6,0,2],[0,8],[6,2]]),
([w30,w0,w1,w3,w2,w4],[[7,3,505,5004],[13,515,5],[546],[2,10,500,5005],[9,515,8,530],[3,5,7,515],[0,7,535,3],[2,14,10,3],[7,8,3,507],[515,13,5],[10,5,2,13],[8,5,9,16],[6,2,0,507],[9,507,0,8],[9,6,8,2]]),
([w8,w0,w15,w1,w3,w2,w4],[[3],[508,509],[13,503,5005],[11],[2,10],[4,8],[7,505,5003],[7,13],[512,502],[2,7,10],[7,8,4],[1],[0],[10,2],[8,4],[508,502],[10,2],[13,4,8],[6,2],[9,4],[6,2]]),
([w8,w0,w15,w1,w2,w4],[[502],[0,11,508,512],[13,11,508,5005],[2,10,11,5005],[4,5000,8,11,5009],[0,7,512,5003],[512,508],[2,15,10,7],[4,7,8,15],[502],[10,5001,2,0,5003],[8,5010,4,0,5004],[10,16,2,13],[8,13,4,16],[9,6,4,2]]),
([w78,w0,w41,w1,w3,w2],[[501,517],[554,518],[501,531,5],[0,501,8,507,12],[2,501,8,504,6],[4,3,516,15],[516,3,15],[0,15,11,3],[2,15,10,3],[501],[11,507,0],[10,504,2],[11,13,0,5],[10,5,2,13],[6,12,2,0]]),
([w8,w0,w7,w1,w3,w2,w4],[[3],[5002,5000,5005],[16,5],[11],[5002,10,500],[4,8],[15,7],[5,7],[17,0,7],[15,7],[7,8,4],[1],[5001,0,502],[2],[8,4],[16,5],[32,10,5],[5,4,8],[0,10],[9,0,4],[9,4]]),
([w8,w0,w1,w10,w2,w4],[[502],[1,5,12,5005],[0,12,505,511,500],[6,12,506,5005],[4,12,8,510],[1,5,7,511],[0,7,511,506],[511,15,7],[4,7,8,15],[5001,5,0,1,506],[5,6,1,506],[8,5,4,1],[502],[9,4,0,506],[9,6,4,507]]),
([w35,w37,w0,w1,w3,w2],[[501,537],[7,4,14,540],[1,501,4,5004,5],[501,536],[2,501,4,504,5004],[501],[1,16,9,5001],[0,9,11,502],[2,9,10,541],[1,5,7,540],[0,7,11,14],[2,14,10,7],[11,13,0,1],[10,5,2,1],[6,504,2]]),
([w8,w0,w1,w3,w105,w2,w4],[[3],[1,5],[11],[504,5005],[6,500,5005],[9,501,5009],[1,5],[17,0,7],[7,22],[15,7],[7,9,15],[13,1],[5,1],[5,1],[5,1],[0,502],[6,0,507],[9,0,506],[2],[4],[507,6]]),
([w179,w0,w1,w3,w2,w4],[[502],[1,523,5],[0,523,11,509],[2,506,10],[4,507,8],[1,523,5],[0,7,11,538,502],[2,15,10,7],[4,7,8,15],[11,502,0],[10,5,2,1],[8,5,4,1],[6,506,0,2],[9,507,0,4],[9,6,4,2]]),
([w0,w1,w98,w3,w2,w4],[[1,3,5,7],[7,505,3],[7,12,3,507],[5002,14,6,3,504],[5006,7,9,3,504],[5001,5,503,1],[5001,13,12,1,507],[5008,5,6,1,504],[5007,5,9,1,504],[504],[507],[506],[6,12,542,527,504],[9,12,542,510,504],[9,6,527,510,507]]),
([w0,w1,w10,w21,w4],[[1,3,528,5,519],[506,0,11],[500,15,6],[504,4,8],[506,11,0],[500,5001,16,6],[504,8,4],[500,506,28],[504,9,4],[500,6,510,9]]),
([w40,w0,w1,w3,w2,w4],[[500],[1,5,503,5007],[0,508,11,513,539],[2,544,10,513,520],[4,504,8],[1,5,15,513],[0,15,11,513,502],[2,15,10,513,500],[4,504,8],[11,13,0,1],[10,5,2,1],[8,5,4,1],[502,500],[9,504,4],[9,504,2,4]]),
([w92,w0,w1,w3,w2,w4],[[502],[1,5,503,5009],[0,508,12,521,537],[2,506,10],[4,536,8,521],[1,5,15,521],[0,15,12,521,502],[2,15,10,22],[4,507,8],[5001,13,0,1,502],[10,5,2,1],[8,5,4,1],[6,12,2,0],[502,12,0],[506,6,2]]),
([w0,w1,w3,w2,w75],[[1,3,532,5,551],[507,0,11],[500,2,10],[501,4,8],[507,11,0],[500,10,2],[501,8,4],[500,6,2],[501,9,4],[501,9,4]]),
([w0,w1,w100,w2,w4],[[1,3,534,5,553],[506,0,11],[500,5002,14,6],[504,4,8],[506,11,0],[500,5008,5,6],[504,8,4],[500,6,507],[504,9,4],[500,6,558,9]])]
noncomputable def s4_D5 : List StD := [
([w6,w0,w1,w3,w2,w59],[[7],[13],[0,507],[2,6],[4,9],[543,3],[0,3,11],[2,3,10],[4,3,8],[11,1,0],[10,1,2],[8,1,4],[6,0,2],[9,0,4],[6,2]]),
([w32,w6,w0,w1,w2,w4],[[0,12],[0,3,11],[11,1,0],[6,0,2],[12,0],[7],[5],[2,6],[4,9],[545,3],[2,3,10],[4,3,8],[10,1,2],[8,1,4],[6,2]]),
([w19,w0,w1,w46,w2,w4],[[14],[5],[5003],[2,506,12],[4,507,12],[1,17,3],[0,3,7],[2,3,10],[4,3,8],[11,1,0],[10,1,2],[8,1,4],[0,2],[5000,0,4],[6,2]]),
([w31,w19,w0,w1,w2,w4],[[503],[0,3,7],[11,1,0],[6,0,2],[9,0,4],[26],[25],[2,5000,12],[4,12],[1,7,3],[2,3,10],[7,3],[10,1,2],[13,1],[6,2]]),
([w24,w66,w1,w3,w2,w4],[[503],[1,5],[0,3,7],[2,3,14],[7,3],[30],[0,19,15],[2,22,15],[21],[11,1,0],[5,1],[5,1],[6,0,2],[12,0],[6,2]]),
([w159,w0,w1,w3,w2,w4],[[29],[18],[5000],[5003],[4,501,5006],[1,5],[0,3,7],[2,3,14],[7,3],[11,1,0],[5,1],[5,1],[6,0,2],[12,0],[6,2]]),
([w19,w0,w1,w3,w2,w59],[[19],[20],[],[2,504,5003],[5004],[1,7,3],[0,3,7],[2,3,10],[7,3],[11,1,0],[10,1,2],[13,1],[6,0,2],[9,0,4],[6,2]]),
([w32,w66,w0,w1,w2,w4],[[502],[0,3,7],[11,1,0],[6,0,2],[12,0],[15],[16],[2],[9],[1,5],[2,3,14],[7,3],[5,1],[5,1],[6,2]]),
([w32,w0,w1,w3,w2,w4],[[7,3],[13,1],[0],[6,2],[9,4],[1,5],[7,3],[2,3,14],[7,3],[13,1],[5,1],[5,1],[6,2],[9,4],[6,2]]),
([w32,w0,w1,w2,w4],[[7,0,3,11],[13,11,1,0],[6,12,2,0],[9,12,4,0],[1,3,5,7],[2,14,10,3],[4,7,8,3],[10,5,2,1],[8,5,4,1],[9,6,4,2]]),
([w19,w0,w1,w10,w2,w4],[[14],[5],[0,500,12],[6,500,12],[4,510,12],[1,7,3],[0,3,7],[15,3],[7,3],[11,1,0],[16,1],[13,1],[2],[9,0,4],[6,4,9]]),
([w35,w66,w0,w1,w3,w2],[[],[3,14],[1,5],[12],[2,4,5004],[15],[16],[0,502,9],[2,541,9],[1,5],[0,3,7],[2,3,14],[11,1,0],[5,1],[6,0,2]]),
([w6,w8,w1,w46,w2,w4],[[3,12],[5],[7],[2,6],[4,9],[1,12,3],[11],[2,3,10],[4,3,8],[505,1,0],[10,1,2],[8,1,4],[0,2],[5000,0,4],[6,2]]),
([w6,w0,w1,w102,w2,w4],[[7],[13],[0,12],[5002,6,500],[4,9],[548,3],[0,3,11],[5002,3,6],[4,3,8],[11,1,0],[5008,1,6],[8,1,4],[6,0,2],[12,0],[6,4,9]]),
([w110,w6,w0,w1,w3,w2],[[4,9],[3,8,4],[1,4,8],[0,4,12],[2,4,6],[14],[5],[0,12],[2,6],[547,3],[0,3,11],[2,3,10],[11,1,0],[10,1,2],[6,0,2]]),
([w77,w157,w0,w1,w3,w2],[[],[7],[5],[0,12],[2,6],[4,3,8],[8,1,4],[12,0],[6,2],[1,21,3],[0,3,11],[2,3,10],[11,1,0],[10,1,2],[6,0,2]]),
([w31,w6,w8,w1,w2,w4],[[17],[0,3,11],[522,1],[6,0,2],[9,0,4],[3,12],[13],[2,7,6],[7,9,4],[1,12,3],[2,3,10],[4,3,8],[10,1,2],[8,1,4],[6,2]]),
([w87,w0,w1,w3,w2,w4],[[7,3],[5,1],[0],[2],[9,4],[1,5],[7,3],[14,3],[7,3],[13,1],[5,1],[5,1],[6,12],[12,4,9],[6,4,9]]),
([w162,w0,w1,w3,w2,w4],[[3,14],[1,5],[12],[2,500,5003],[4,9,5004],[1,5],[0,3,7],[2,3,14],[7,3],[11,1,0],[5,1],[5,1],[6,0,2],[9,0,31],[6,2]]),
([w31,w0,w1,w2,w21,w4],[[0,3,7],[5,0,1],[0,2],[5003],[9,0,4],[1,7,3],[2,3,10],[15,3],[7,3],[10,1,2],[16,1],[13,1],[6],[9,2,4],[12,4,9]]),
([w35,w31,w0,w1,w2,w4],[[0,12],[3,12,26],[1,12,25],[2,5000,12],[4],[0,3,7],[5,0,1],[6,0,2],[9,0,31],[1,7,3],[2,3,10],[7,3],[10,1,2],[13,1],[6,2]]),
([w24,w6,w41,w3,w2,w4],[[3,5,7],[518],[0,3,11],[2,3,10],[514,3],[1,15,5],[0,5,13],[5,13],[5,15],[11,1,0],[10,1,2],[4],[6,0,2],[12,0],[6,2]]),
([w6,w44,w1,w3,w2,w4],[[3,503],[5],[0,14,7],[2,7,14],[7,9,4],[1,503,3],[11],[10],[4,3,8],[1,0],[5002,1,2],[8,1,4],[6,0,2],[12,0],[6,2]]),
([w30,w6,w0,w3,w2,w4],[[1,5,13],[1,3,505],[11],[2,1,10],[4,1,8],[7],[0,5,13],[5,13],[5,9,8],[0,3,535],[2,3,10],[3,8],[6,0,2],[9,0,8],[6,2]]),
([w6,w8,w15,w3,w2,w4],[[3,503],[1,505],[7,33,502],[2,7,6],[7,9,4],[1,503,3],[11],[2,3,10],[4,3,8],[0],[10,1,2],[8,1,4],[6,2],[9,4],[6,2]]),
([w6,w8,w15,w2,w4],[[3,7,503,508,502],[1,7,505,512,502],[2,15,6,7],[4,7,9,15],[1,3,508,512],[2,10,3,5005],[4,5000,8,3,5009],[10,5001,2,1,5003],[8,5010,4,1,5004],[9,6,4,2]]),
([w6,w8,w7,w3,w2,w4],[[3,5,7],[1,7,5],[0,5,7],[5,7],[5,9,4],[1,5002,3],[11],[5002,3,10],[4,3,8],[5001,1,0],[2],[8,1,4],[0,10],[9,0,4],[9,4]]),
([w6,w8,w1,w10,w2,w4],[[3,12],[5],[0,17,7],[15,7],[7,9,4],[1,12,3],[0,3,11],[6,3,12],[4,3,8],[5001,1,0],[1,6],[8,1,4],[2],[9,0,4],[6,4,9]]),
([w35,w6,w37,w1,w3,w2],[[7,14],[8],[1,4,5004],[12],[2,4,5004],[3,9],[5],[0,14,7],[2,7,14],[1,9,3],[0,3,11],[2,3,10],[11,1,0],[10,1,2],[6,0,2]]),
([w6,w0,w1,w10,w21,w4],[[7],[5],[0,506],[6,500],[4,9],[528,3],[0,3,11],[3,6],[4,3,8],[11,1,0],[5001,1,6],[8,1,4],[28],[9,0,4],[6,4,9]]),
([w65,w0,w1,w3,w2,w4],[[7],[5],[0,502,12],[2,500,6],[4,501,5006],[1,15,3],[0,3,11],[2,3,10],[4,3,8],[11,1,0],[10,1,2],[8,1,4],[0,2],[9,0,4],[9,2,4]]),
([w156,w0,w1,w3,w2,w4],[[7,15,3],[5,16,1],[12,0],[6,2],[9,4],[1,15,3],[0,3,11],[2,3,10],[4,3,8],[11,1,0],[10,1,2],[8,1,4],[6,0,2],[12,0],[6,2]]),
([w6,w40,w1,w3,w2,w4],[[3,503],[5],[0,34,15],[2,35,15],[4,9],[1,503,3],[0,3,11],[2,3,10],[4,3,8],[11,1,0],[10,1,2],[8,1,4],[0,2],[9,0,4],[9,2,4]]),
([w165,w0,w1,w3,w2,w4],[[3,14],[1,5],[0,12],[2,6],[4,501,9],[1,5],[0,3,11],[2,3,14],[14,3],[11,1,0],[5,1],[5,1],[6,0,2],[12,0],[6,2]]),
([w160,w0,w1,w3,w2,w4],[[7],[5],[0,12],[2,6],[4,9,5004],[1,15,3],[0,3,11],[2,3,10],[4,3,8],[11,1,0],[10,1,2],[8,1,4],[6,0,2],[12,0],[6,2]]),
([w6,w92,w1,w3,w2,w4],[[3,503],[5],[0,12],[2,6],[4,15,21],[1,503,3],[0,3,11],[2,3,10],[4,3,8],[5001,1,0],[10,1,2],[8,1,4],[6,0,2],[12,0],[6,2]]),
([w6,w0,w1,w3,w2,w75],[[7],[5],[0,560],[2,6],[4,9],[532,3],[0,3,11],[2,3,10],[4,3,8],[11,1,0],[10,1,2],[8,1,4],[6,0,2],[9,0,4],[6,2]]),
([w6,w0,w1,w100,w2,w4],[[7],[5],[0,12],[5002,6,500],[4,9],[534,3],[0,3,11],[5002,3,6],[4,3,8],[11,1,0],[5008,1,6],[8,1,4],[6,0,2],[12,0],[6,4,9]]),
([w24,w37,w1,w3,w2,w4],[[7,503,3],[1,5],[0,14,7],[2,7,14],[7,23,4],[1,15,30],[0,11],[2,10],[8],[11,1,0],[5,1],[5,1],[6,0,2],[12,0],[6,2]]),
([w32,w37,w0,w1,w2,w4],[[0,11],[0,14,7],[11,1,0],[6,0,2],[12,0],[3],[1,16],[2,10],[8],[1,5],[2,7,14],[23,4,7],[5,1],[5,1],[6,2]]),
([w24,w37,w41,w1,w3,w2],[[7,8,3],[23],[501,5,7],[0,14,7],[2,7,14],[4,15,8],[5,15,8],[0,11],[2,10],[1],[11,0],[10,2],[11,5,0],[5,2,13],[6,0,2]]),
([w137,w0,w1,w3,w2,w4],[[3],[1,5],[11],[2,10],[4,8],[1,5],[0,17,7],[2,7,10],[7,8,4],[13,1],[5,1],[5,1],[6,0,2],[9,0,4],[6,2]]),
([w0,w193,w1,w3,w2,w4],[[7,3],[3,7],[0,3,7],[2,3,14],[7,3],[1,13,18],[11],[2,10],[4,8],[13,0,18],[10,2],[13,4,8],[6,0,2],[12,0],[6,2]]),
([w24,w0,w1,w103,w3,w2],[[3],[1,5],[4,8],[9,12,502],[2,10],[1,5],[4,8],[15,12,19],[2,10],[5,1],[13,1],[5,1],[0],[6,2],[6,2]]),
([w35,w24,w0,w1,w3,w2],[[4,8],[4,8],[1,5],[12],[2,4,5002],[3],[1,5],[0,11],[2,10],[1,5],[0,11],[2,10],[11,1,0],[5,1],[6,0,2]]),
([w30,w0,w195,w1,w2,w4],[[7,3],[503],[11,5,13],[2,11,10],[12,11],[3,19],[3,5,7],[2,3,14],[7,3],[36],[10,0,2],[24],[5,2,13],[5,9,8],[6,2]]),
([w141,w0,w1,w3,w2,w4],[[3],[1,5],[0,11],[2,10],[4,8],[1,5],[0,11],[2,10],[4,8],[11,1,0],[5,1],[5,1],[6,0,2],[12,0],[6,2]]),
([w175,w0,w1,w3,w2,w4],[[3],[1,503,5001],[11],[10],[8],[1,5],[0,14,7],[2,7,14],[7,9,4],[13,1],[5,1],[5,1],[6,0,2],[12,0],[6,2]]),
([w144,w0,w1,w3,w2,w4],[[7,3],[1,13,5],[11],[2,6,10],[4,9,8],[3,5,7],[0,3,7],[14,3],[7,3],[13,5],[5,13],[5,9,8],[6,0,10],[9,0,8],[6,10]]),
([w44,w0,w15,w1,w2,w4],[[3],[0,503,11],[11,27,13],[10],[4,11,8],[0,14,7],[7,13],[2,7,14],[7,8,4],[1],[6,0,2],[8,0,4],[16,2,13],[13,4,8],[6,2]]),
([w30,w0,w41,w1,w103,w2],[[7,3],[549],[13,5],[0,8],[2,10],[3,9,15],[3,5,7],[0,3,7],[2,3,14],[16],[8,0],[10,2],[5,0,8],[5,2,13],[6,0,2]]),
([w161,w0,w1,w3,w2,w4],[[7],[1,5],[0,12],[2,6],[4,8,550],[1,5],[0,3,11],[2,3,10],[4,3,21],[11,1,0],[5,1],[5,1],[6,0,2],[12,0],[6,2]]),
([w143,w0,w1,w3,w2,w4],[[7,3],[1,5,18],[11],[10],[4,9,8],[3,5,7],[0,3,7],[2,3,14],[7,3],[13,5],[5,2,13],[5,9,8],[6,0,2],[12,0],[6,2]]),
([w176,w0,w1,w3,w2,w4],[[7,14],[1,5],[11],[2,501,10],[4,9,8],[1,5],[0,14,7],[2,7,14],[7,8,15],[13,1],[5,1],[5,1],[6,0,2],[9,0,8],[6,2]]),
([w30,w37,w0,w1,w3,w2],[[4,8,9],[7,14],[1,4,5],[11],[2,4,10],[3],[5,9,8],[0,8,9],[2,10],[5,7],[0,14,7],[2,7,14],[13,5],[5,2,13],[6,0,2]]),
([w30,w0,w1,w10,w2,w4],[[7,3],[1,13,5],[0,500,11],[6,500,12],[4,9,8],[3,5,7],[0,3,7],[14,3],[7,3],[5,0,18],[5,13],[5,9,8],[2],[9,0,8],[6,8,9]]),
([w0,w1,w42,w3,w2,w4],[[14,13],[15,14],[15,14],[2,29,14],[14,8,4],[16,13],[11,18,13],[16,2,13],[13,4,8],[503,11,0],[505,2,10],[9,4],[2,11],[9,4],[9,2,4]]),
([w8,w0,w7,w1,w10,w4],[[3],[6,5002,12],[16,5],[0,10],[4,8],[15,7],[5,7],[0,10],[7,8,4],[1],[10,0],[8,4],[5,0,10],[5,4,8],[9,0,4]]),
([w8,w0,w1,w98,w2,w4],[[3],[1,5],[0,505],[6,527,12],[12,510],[1,5],[0,505],[15,7],[7,9,15],[5,1],[5,1],[5,1],[2],[4],[6,507]]),
([w8,w0,w95,w1,w2,w4],[[3],[0,12,11],[11,12],[2,11,10],[4,11,8],[0,7,15],[7,16],[2,7,10],[7,8,4],[1],[10,0,2],[8,0,4],[10,2],[8,4],[6,2]]),
([w8,w0,w1,w68,w4],[[502],[1,5,12,5005],[0,12,10,504],[4,12,8,557],[1,5,7,555],[0,15,10,7],[4,7,8,15],[10,5,0,1],[8,5,4,1],[9,6,4,0]]),
([w120,w0,w1,w3,w2,w4],[[7],[1,5],[0,11,12],[2,10,6],[4,8,9],[1,5],[0,3,12],[2,3,6],[4,3,9],[13,1],[5,1],[5,1],[6,0,2],[12,0],[6,2]]),
([w40,w0,w1,w10,w4],[[500],[1,5,6,5007],[0,6,11,519,506],[4,6,8,510],[1,5,15,519],[0,15,11,519,506],[4,504,8],[11,5,0,1],[8,5,4,1],[9,504,4]]),
([w85,w0,w1,w3,w2,w4],[[3],[1,5],[0,11],[2,10],[4,8],[1,5],[0,11],[2,7,10],[7,8,4],[11,1,0],[5,1],[5,1],[12,0],[12,0],[2,4]]),
([w139,w0,w1,w3,w2,w4],[[3],[1,5],[0,11],[2,10],[4,8],[1,5],[0,11],[2,7,10],[7,8,4],[11,1,0],[5,1],[5,1],[6,0,2],[9,0,4],[6,2]])]
noncomputable def s4_D4 : List StD := [
([w31,w0,w1,w2,w59],[[0,3,7],[11,1,0],[6,0,2],[12,0,4],[1,7,3],[2,3,10],[7,3],[10,1,2],[13,1],[6,2]]),
([w158,w0,w1,w3,w2],[[4,3,7],[8,1,5],[9,0,4],[9,2,4],[1,20],[0,3,11],[2,3,10],[11,1,0],[10,1,2],[6,0,2]]),
([w19,w0,w1,w69,w4],[[14],[5],[0,506,12],[4,507,12],[1,15,3],[0,3,7],[4,3,8],[11,1,0],[8,1,4],[6,0]]),
([w32,w0,w1,w2,w4],[[0,3,7],[11,1,0],[6,0,2],[12,0],[1,5],[2,3,14],[7,3],[5,1],[5,1],[6,2]]),
([w153,w0,w1,w2,w4],[[0,3,7],[11,1,0],[6,0,2],[12,0],[1,5],[2,3,14],[7,3],[5,1],[5,1],[6,2]]),
([w32,w0,w1,w232,w4],[[0,3,7],[11,1,0],[6,0,2],[12,0],[1,5],[2,3,14],[7,3],[5,1],[5,1],[6,2]]),
([w32,w155,w0,w1,w4],[[6,0,2],[0,3,7],[11,1,0],[12,0],[2,3,14],[5,1],[6,2],[1,5],[7,3],[5,1]]),
([w164,w0,w1,w3,w2],[[3,14],[1,5],[0,4,12],[2,4,9],[1,5],[0,3,7],[2,3,14],[11,1,0],[5,1],[6,0,2]]),
([w19,w0,w1,w68,w4],[[14],[5],[0,559,12],[4,510,12],[1,7,3],[0,3,11],[7,3],[11,1,0],[13,1],[6,0]]),
([w6,w8,w1,w69,w4],[[3,12],[5],[0,6],[4,9],[1,12,3],[0,3,11],[4,3,8],[10,1,0],[8,1,4],[6,0]]),
([w87,w0,w1,w21,w4],[[0,3,7],[5,1],[37],[9,0,4],[1,5],[15,3],[7,3],[16,1],[5,1],[6,4,9]]),
([w151,w0,w1,w2,w4],[[0,3,7],[11,1,0],[6,0,2],[12,0],[1,5],[14,3],[7,3],[5,1],[5,1],[6,4,9]]),
([w31,w0,w1,w2,w75],[[0,3,7],[5,0,1],[6,0,2],[12,0,4],[1,7,3],[2,3,10],[7,3],[10,1,2],[13,1],[6,2]]),
([w6,w44,w15,w2,w4],[[3,27,7],[1,14,5],[2,7,14],[7,9,4],[1,503,3],[10],[4,3,8],[6,1,2],[8,1,4],[6,2]]),
([w30,w6,w37,w3,w2],[[1,5,7],[1,3,9],[11],[2,1,10],[3,9],[0,5,7],[5,7],[0,3,9],[2,3,10],[6,0,2]]),
([w6,w42,w3,w2,w4],[[1,14,5],[11,14,13],[2,13,14],[14,9,4],[503,1],[505,1],[9,1,4],[2,11],[9,4],[9,2,4]]),
([w6,w8,w7,w10,w4],[[3,5,7],[1,7,5],[5,17,0],[5,9,4],[1,5002,3],[0,3,11],[4,3,8],[10,1,0],[8,1,4],[9,0,4]]),
([w6,w8,w95,w2,w4],[[3,12],[1,7,5],[2,7,6],[7,15],[1,12,3],[2,3,10],[4,3,8],[10,1,2],[8,1,4],[6,2]]),
([w6,w8,w1,w68,w4],[[3,12],[5],[0,7,6],[7,9,4],[1,12,3],[0,3,11],[4,3,8],[10,1,0],[8,1,4],[6,0]]),
([w65,w0,w1,w10,w4],[[7],[5],[0,506,6],[4,556,6],[1,15,3],[0,3,11],[4,3,8],[11,1,0],[8,1,4],[9,0,4]]),
([w6,w40,w1,w10,w4],[[3,6],[5],[0,506,15],[4,9],[1,6,3],[0,3,11],[4,3,8],[11,1,0],[8,1,4],[9,0,4]]),
([w152,w0,w1,w2,w4],[[0,3,7],[11,1,0],[6,0,2],[12,0],[1,5],[2,3,14],[7,3],[5,1],[5,1],[6,2]]),
([w24,w0,w1,w216,w2],[[3],[1,5],[0,11],[2,10],[1,5],[0,11],[2,10],[11,1,0],[5,1],[6,0,2]]),
([w142,w1,w3,w2,w4],[[1,5],[0,3,7],[2,3,14],[7,3],[11,1,0],[5,1],[5,1],[6,0,2],[12,0],[6,2]]),
([w0,w1,w42,w10,w4],[[14,13],[15,14],[2,11],[14,8,4],[16,13],[11,2],[13,4,8],[6,2,0],[6,4,9],[9,2,4]]),
([w85,w0,w1,w3,w105],[[3],[1,5],[0,11],[2,10],[1,5],[0,11],[7,10,2],[11,1,0],[5,1],[12,0]])]
noncomputable def s4_D3 : List StD := [
([w6,w42,w10,w4],[[1,14,5],[2,17,14],[14,9,4],[6,1],[6,1],[9,2,4]])]
def s4_D2 : List StD := []
theorem s4_I2 : LevelN true s4_T 2 s4_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C3x0 : levelOK true s4_T s4_t 2 (s4_D2.map Prod.fst) ((s4_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s4_I3 : LevelN true s4_T 3 s4_D3 := levelStep s4_B s4_W s4_I2 (chunks 32 s4_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C3x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C4x0 : levelOK true s4_T s4_t 3 (s4_D3.map Prod.fst) ((s4_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s4_I4 : LevelN true s4_T 4 s4_D4 := levelStep s4_B s4_W s4_I3 (chunks 32 s4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C4x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C5x0 : levelOK true s4_T s4_t 4 (s4_D4.map Prod.fst) ((s4_D5.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C5x1 : levelOK true s4_T s4_t 4 (s4_D4.map Prod.fst) ((s4_D5.drop (1*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C5x2 : levelOK true s4_T s4_t 4 (s4_D4.map Prod.fst) ((s4_D5.drop (2*32)).take 32) = true := by decide +kernel
theorem s4_I5 : LevelN true s4_T 5 s4_D5 := levelStep s4_B s4_W s4_I4 (chunks 32 s4_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C5x0
  · exact s4_C5x1
  · exact s4_C5x2
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C6x0 : levelOK true s4_T s4_t 5 (s4_D5.map Prod.fst) ((s4_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s4_I6 : LevelN true s4_T 6 s4_D6 := levelStep s4_B s4_W s4_I5 (chunks 32 s4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C6x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C7x0 : levelOK true s4_T s4_t 6 (s4_D6.map Prod.fst) ((s4_D7.drop (0*32)).take 32) = true := by decide +kernel
theorem s4_I7 : LevelN true s4_T 7 s4_D7 := levelStep s4_B s4_W s4_I6 (chunks 32 s4_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C7x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s4_C8x0 : levelOK true s4_T s4_t 7 (s4_D7.map Prod.fst) ((s4_D8.drop (0*32)).take 32) = true := by decide +kernel
theorem s4_I8 : LevelN true s4_T 8 s4_D8 := levelStep s4_B s4_W s4_I7 (chunks 32 s4_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s4_C8x0
  ))
theorem s4_L : LowN true s4_R s4_T 9 := lowSearch s4_B s4_I8 (by decide +kernel)
def s5_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
theorem s5_S0 : SliceN true s5_R s5_T (0xff00000000000000ff,4,[0,1,2]) := mkSlice (w:=0) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(0xff00000000000000ff,4,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_S0,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[(5,4),(6,2),(6,4),(10,2),(3,1),(3,2),(5,1),(9,1),(9,8),(10,8)],[],[])
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGood s5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s5_D4 : List StD := [
([w0,w1,w3,w2],[[2,0,4,5],[1,5,6,0],[3,0,7,8],[6,4,1,2],[7,2,3,9],[3,1,500]])]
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
def s6_T : Nat := 0xa880a880a880a880a880a880a880a880
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
theorem s6_S0 : SliceN true s6_R s6_T (0xaaaa000000000000aaaa,4,[1,2,3]) := mkSlice (w:=1) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(0xaaaa000000000000aaaa,4,[1,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_S0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[(7,3),(7,5),(11,3),(11,9),(13,5),(13,9)],[],[])
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGood s6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s6_D4 : List StD := [
([w0,w1,w3,w2],[[500],[500],[500],[5,3,0,1],[4,1,2,3],[2,0,4,5]])]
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
def s7_T : Nat := 0xeee0e8a0eee0e8a0eee0e8a0eee0e8a0
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,6,22)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
theorem s7_S0 : SliceN true s7_R s7_T (0xffff000000000000ffff,5,[0,2,1,3]) := mkSlice (w:=0) s7_B s3_B s3_L (by decide +kernel)
theorem s7_S1 : SliceN true s7_R s7_T (0xff00ff0000000000ff00ff00,5,[0,1,2,4]) := mkSlice (w:=8) s7_B s5_B s5_L (by decide +kernel)
theorem s7_S2 : SliceN true s7_R s7_T (0xf0f0f0f000000000f0f0f0f,5,[3,0,1,4]) := mkSlice (w:=0) s7_B s6_B s6_L (by decide +kernel)
theorem s7_S3 : SliceN true s7_R s7_T (0xcccccccc00000000cccccccc,5,[2,3,0,4]) := mkSlice (w:=2) s7_B s5_B s5_L (by decide +kernel)
theorem s7_S4 : SliceN true s7_R s7_T (0x555555550000000055555555,5,[1,2,3,4]) := mkSlice (w:=0) s7_B s6_B s6_L (by decide +kernel)
theorem s7_S5 : SliceN true s7_R s7_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s7_B s2_B s2_L (by decide +kernel)
theorem s7_S6 : SliceN true s7_R s7_T (0xf000f00000000000f000f00,4,[0,1,4]) := mkSlice (w:=8) s7_B s2_B s2_L (by decide +kernel)
theorem s7_S7 : SliceN true s7_R s7_T (0xcccc000000000000cccc,4,[0,2,3]) := mkSlice (w:=2) s7_B s2_B s2_L (by decide +kernel)
theorem s7_S8 : SliceN true s7_R s7_T (0x444444440000000044444444,4,[2,3,4]) := mkSlice (w:=2) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(0xffff000000000000ffff,5,[0,2,1,3]),(0xff00ff0000000000ff00ff00,5,[0,1,2,4]),(0xf0f0f0f000000000f0f0f0f,5,[3,0,1,4]),(0xcccccccc00000000cccccccc,5,[2,3,0,4]),(0x555555550000000055555555,5,[1,2,3,4]),(0xff00000000000000ff00,4,[0,1,2]),(0xf000f00000000000f000f00,4,[0,1,4]),(0xcccc000000000000cccc,4,[0,2,3]),(0x444444440000000044444444,4,[2,3,4])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_S0,s7_S1,s7_S2,s7_S3,s7_S4,s7_S5,s7_S6,s7_S7,s7_S8,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(4,[]),(1,[]),(8,[]),(6,[]),(5,[]),(7,[]),(0,[(0,2,3)]),(3,[(1,2,3)]),(2,[(0,2,0)]),(4,[(0,0,2)]),(4,[(3,1,0)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[(11,3),(11,9),(5,4),(22,6),(25,9),(5,1),(14,6),(25,17),(14,12),(14,10),(22,20),(21,20),(25,24),(21,17),(7,4),(11,10),(26,10),(13,12),(13,9),(7,3),(7,6),(11,2),(26,18),(26,24)],[],[[1,2,0,1]])
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGood s7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s7_D7 : List StD := [
([w0,w1,w3,w2,w4],[[503,2,502,1,14,505],[500,9,5,2,503],[503,2,504,0,21,5000],[501,3,4,11,503],[500,5,502,8,1],[7,10,504,0,502],[501,4,502,10,508,1],[500,5,504,6,9,506],[501,4,5000,3,13,500],[501,3,504,7,507,0]])]
noncomputable def s7_D6 : List StD := [
([w0,w1,w3,w27,w2,w4],[[8,2,1,20],[500,503],[500],[6,2,0,17],[3,2,4,11],[5,1,19,8],[505,23,1],[7,10,0,1],[4,1,3,10],[500,503],[0,5,6,18],[4,5,3,13],[22,506,0],[16,501,3],[3,0,4,7]]),
([w9,w0,w1,w3,w2,w4],[[2,503,15,505],[500],[502],[7,506,0],[3,501,16,508],[8,2,502,505],[500,5,513,2],[6,2,0,17],[3,2,4,11],[5,500,502],[7,10,0,8],[4,8,3,10],[0,5,6,18],[4,5,3,13],[3,0,4,7]]),
([w0,w1,w3,w2,w4,w107],[[8,11,1,510],[9,12,5,11],[6,11,0,12],[501,503],[501],[5,1,9,8],[7,10,0,1],[4,1,510,10],[508,8,1],[0,5,6,9],[4,9,13,501],[500,9,5],[501,4,507,7],[507,6,0],[501,503]]),
([w0,w7,w1,w3,w2,w4],[[503,2,505,15],[10,2,502,505],[9,15,5,2],[512,2,7,17],[3,2,4,11],[504],[5,500,9,506],[502],[3,501,16,507],[5,511,9,10],[504,502],[4,509,3,10],[7,5,504,506],[4,9,3,13],[3,509,4,7]])]
noncomputable def s7_D5 : List StD := [
([w0,w1,w3,w2,w4,w240],[[2,1,14],[12,2],[2,0,6],[2,4,3],[15],[1,8],[7,1,0],[1,3,4],[1,502],[5,6,0],[5,3,4],[9],[0,4,3],[5000,0,504],[16]]),
([w111,w0,w1,w3,w2,w4],[[11,2],[10,1],[13,5],[7,0],[3],[2,1,14],[12,2],[2,0,6],[2,11],[1,8],[7,1,0],[1,10],[5,6,0],[5,13],[0,7]]),
([w0,w1,w3,w2,w107,w238],[[11,1,8],[12,11],[11,0,6],[2],[503,4],[1,8],[7,1,0],[8,1],[1,8],[0,6],[500,3],[9],[3,0,6],[0,4,7],[500,3]]),
([w135,w0,w1,w3,w2,w4],[[2,12],[8,1],[5],[6,0],[3,4],[2,1,14],[9,2,12],[2,0,6],[2,4,3],[1,9,8],[7,1,0],[1,3,4],[0,9,6],[9,3,4],[0,4,3]])]
noncomputable def s7_D4 : List StD := [
([w0,w212,w3,w2,w4],[[2,1,14],[12,2],[2,0,6],[2,4,3],[1,8],[7,1,0],[1,3,4],[5,6,0],[5,3,4],[0,4,3]])]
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C5x0 : levelOK true s7_T s7_t 4 (s7_D4.map Prod.fst) ((s7_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I5 : LevelN true s7_T 5 s7_D5 := levelStep s7_B s7_W s7_I4 (chunks 32 s7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C5x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C6x0 : levelOK true s7_T s7_t 5 (s7_D5.map Prod.fst) ((s7_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I6 : LevelN true s7_T 6 s7_D6 := levelStep s7_B s7_W s7_I5 (chunks 32 s7_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C6x0
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s7_C7x0 : levelOK true s7_T s7_t 6 (s7_D6.map Prod.fst) ((s7_D7.drop (0*32)).take 32) = true := by decide +kernel
theorem s7_I7 : LevelN true s7_T 7 s7_D7 := levelStep s7_B s7_W s7_I6 (chunks 32 s7_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s7_C7x0
  ))
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_I7 (by decide +kernel)
def s8_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
theorem s8_S0 : SliceN true s8_R s8_T (0xff00000000000000ff00,4,[0,1,2]) := mkSlice (w:=8) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(0xff00000000000000ff00,4,[0,1,2])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_S0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[(5,4),(3,1),(3,2),(5,1),(14,10),(14,12),(14,6)],[],[])
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGood s8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s8_D4 : List StD := [
([w0,w1,w3,w2],[[5,0,1,2],[4,2,3,0],[6,0,500],[3,1,4,5],[500],[500]])]
def s8_D3 : List StD := []
theorem s8_I3 : LevelN true s8_T 3 s8_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s8_C4x0 : levelOK true s8_T s8_t 3 (s8_D3.map Prod.fst) ((s8_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s8_I4 : LevelN true s8_T 4 s8_D4 := levelStep s8_B s8_W s8_I3 (chunks 32 s8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s8_C4x0
  ))
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_I4 (by decide +kernel)
def s9_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_S0 : SliceN true s9_R s9_T (0x55550000000000005555,4,[1,2,3]) := mkSlice (w:=0) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(0x55550000000000005555,4,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_S0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[(1,0),(6,2),(6,4),(10,2),(10,8),(12,4),(12,8)],[],[])
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGood s9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s9_D4 : List StD := [
([w0,w1,w3,w2],[[2,0,500],[1,0,500],[3,0,500],[6,4,1,2],[5,2,3,4],[3,1,5,6]])]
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
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_I4 (by decide +kernel)
def s10_T : Nat := 0xeee8eae0eee8eae0eee8eae0eee8eae0
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
theorem s10_S0 : SliceN true s10_R s10_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s10_B s5_B s5_L (by decide +kernel)
theorem s10_S1 : SliceN true s10_R s10_T (0xff00ff0000000000ff00ff,5,[2,0,1,4]) := mkSlice (w:=0) s10_B s8_B s8_L (by decide +kernel)
theorem s10_S2 : SliceN true s10_R s10_T (0xf0f0f0f000000000f0f0f0f,5,[0,3,1,4]) := mkSlice (w:=0) s10_B s3_B s3_L (by decide +kernel)
theorem s10_S3 : SliceN true s10_R s10_T (0xcccccccc00000000cccccccc,5,[2,0,3,4]) := mkSlice (w:=2) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xff00ff0000000000ff00ff,5,[2,0,1,4]),(0xf0f0f0f000000000f0f0f0f,5,[0,3,1,4]),(0xcccccccc00000000cccccccc,5,[2,0,3,4])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_S0,s10_S1,s10_S2,s10_S3,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[(5,1),(26,10),(6,2),(6,4),(9,1),(19,3),(26,18),(6,10),(19,17)],[],[])
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGood s10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s10_D6 : List StD := [
([w0,w1,w3,w2,w4],[[503,3,8],[501,0,2],[502,4,6],[500,1,5],[501,2,0],[502,6,4],[500,503,3],[502,501,7],[500,1,501,0],[500,5,1]])]
def s10_D5 : List StD := []
theorem s10_I5 : LevelN true s10_T 5 s10_D5 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_C6x0 : levelOK true s10_T s10_t 5 (s10_D5.map Prod.fst) ((s10_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s10_I6 : LevelN true s10_T 6 s10_D6 := levelStep s10_B s10_W s10_I5 (chunks 32 s10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s10_C6x0
  ))
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_I6 (by decide +kernel)
def s11_T : Nat := 0xeeeaeac8eeeaeac8eeeaeac8eeeaeac8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
theorem s11_S0 : SliceN true s11_R s11_T (0xf0f0f0f000000000f0f0f0f,6,[0,1,3,4]) := mkSlice (w:=0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(0xf0f0f0f000000000f0f0f0f,6,[0,1,3,4])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_S0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[])
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGood s11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s11_D6 : List StD := [
([w0,w1,w3,w2,w4],[[500],[500],[500],[500],[500],[500],[500],[500],[500],[500]])]
def s11_D5 : List StD := []
theorem s11_I5 : LevelN true s11_T 5 s11_D5 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s11_C6x0 : levelOK true s11_T s11_t 5 (s11_D5.map Prod.fst) ((s11_D6.drop (0*32)).take 32) = true := by decide +kernel
theorem s11_I6 : LevelN true s11_T 6 s11_D6 := levelStep s11_B s11_W s11_I5 (chunks 32 s11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s11_C6x0
  ))
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_I6 (by decide +kernel)
def s12_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by intro s hs; cases hs
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[(6,4),(3,1),(3,2),(6,2),(9,1),(3,10),(6,10),(6,12),(9,0),(9,12)],[],[])
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGood s12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s12_D3 : List StD := [
([w0,w1,w3,w2],[[0,1],[2,9,3],[2,5,8],[1,0],[0,7,4],[3,6,4]])]
def s12_D2 : List StD := []
theorem s12_I2 : LevelN true s12_T 2 s12_D2 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_C3x0 : levelOK true s12_T s12_t 2 (s12_D2.map Prod.fst) ((s12_D3.drop (0*32)).take 32) = true := by decide +kernel
theorem s12_I3 : LevelN true s12_T 3 s12_D3 := levelStep s12_B s12_W s12_I2 (chunks 32 s12_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s12_C3x0
  ))
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_I3 (by decide +kernel)
def s13_T : Nat := 0xeac8e000eac8e000eac8e000eac8e000
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
theorem s13_S0 : SliceN true s13_R s13_T (0xffff000000000000ffff0000,4,[0,1,2,3]) := mkSlice (w:=16) s13_B s12_B s12_L (by decide +kernel)
theorem s13_S1 : SliceN true s13_R s13_T (0xff00ff0000000000ff00ff00,4,[0,2,1,4]) := mkSlice (w:=8) s13_B s12_B s12_L (by decide +kernel)
theorem s13_S2 : SliceN true s13_R s13_T (0xf0f0f0f000000000f0f0f0f0,4,[1,3,0,4]) := mkSlice (w:=4) s13_B s12_B s12_L (by decide +kernel)
theorem s13_S3 : SliceN true s13_R s13_T (0xcccccccc00000000cccccccc,4,[2,4,0,3]) := mkSlice (w:=2) s13_B s12_B s12_L (by decide +kernel)
theorem s13_S4 : SliceN true s13_R s13_T (0xaaaaaaaa00000000aaaaaaaa,4,[3,4,1,2]) := mkSlice (w:=1) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(0xffff000000000000ffff0000,4,[0,1,2,3]),(0xff00ff0000000000ff00ff00,4,[0,2,1,4]),(0xf0f0f0f000000000f0f0f0f0,4,[1,3,0,4]),(0xcccccccc00000000cccccccc,4,[2,4,0,3]),(0xaaaaaaaa00000000aaaaaaaa,4,[3,4,1,2])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_S0,s13_S1,s13_S2,s13_S3,s13_S4,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[]),(4,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[(14,10),(14,12),(22,6),(14,6),(19,17),(13,12),(19,3),(19,18),(25,9),(13,9),(13,5),(25,17),(22,18),(14,7),(15,7),(15,11),(22,21)],[],[[1,2,3,0,2,1],[0,2,3,1],[1,3],[0,1,2,3,1,2,0,1],[0,2]])
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGood s13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s13_D6 : List StD := [
([w0,w1,w3,w2,w4],[[1,5,500,4,504],[5002,0,7,503,9,504],[3,7,502,10,504],[5002,2,5,501,6,504],[5004,9,4,503,0,500],[5001,10,4,502,3,500],[5001,8,1,501,2,500],[5000,11,12,502,3,503],[5000,6,0,501,2,503],[5003,2,3,501,8,502]])]
noncomputable def s13_D5 : List StD := [
([w6,w0,w1,w3,w2,w4],[[7],[4],[0,15],[3,14],[2,6],[16,1,5],[0,5,9],[3,5,10],[5,6,2],[9,1,0],[10,1,3],[1,2,8],[11,0,3],[0,2,6],[3,8,2]]),
([w12,w0,w1,w3,w2,w4],[[5],[1,500,5000],[0,9],[10],[2,8],[1,4],[0,9],[13,3,7],[2,7,6],[4,1],[4,1],[1,4],[12,0],[0,2,6],[3,8,2]])]
noncomputable def s13_D4 : List StD := [
([w136,w0,w1,w3,w2],[[5,7],[1,4],[0,2,6],[3,8,2],[1,4],[0,5,7],[7,5],[4,1],[4,1],[11,0,3]])]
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
def s14_T : Nat := 0xa8808880a8808880a8808880a8808880
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
theorem s14_S0 : SliceN true s14_R s14_T (0xffff000000000000ffff0000,5,[0,1,2,3]) := mkSlice (w:=16) s14_B s6_B s6_L (by decide +kernel)
def s14_Z : List SliceD := [(0xffff000000000000ffff0000,5,[0,1,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_S0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[(11,9),(7,3),(7,5),(11,3),(29,21),(29,25),(29,13)],[],[])
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGood s14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s14_D5 : List StD := [
([w0,w1,w3,w2,w4],[[500],[500],[500],[500],[5,0,1,2],[4,2,3,0],[6,0,500],[3,1,4,5],[500],[500]])]
def s14_D4 : List StD := []
theorem s14_I4 : LevelN true s14_T 4 s14_D4 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s14_C5x0 : levelOK true s14_T s14_t 4 (s14_D4.map Prod.fst) ((s14_D5.drop (0*32)).take 32) = true := by decide +kernel
theorem s14_I5 : LevelN true s14_T 5 s14_D5 := levelStep s14_B s14_W s14_I4 (chunks 32 s14_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s14_C5x0
  ))
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_I5 (by decide +kernel)
def s15_T : Nat := 0xeee0eae0eee0eae0eee0eae0eee0eae0
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,10,26)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by intro s hs; cases hs
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[(5,4),(6,2),(6,4),(9,1),(5,0),(5,1),(5,12),(5,17),(5,20),(6,10),(6,12),(6,20),(9,0),(9,10),(9,17),(21,1),(21,4),(22,4),(25,1)],[],[])
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGood s15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s15_D4 : List StD := [
([w0,w1,w3,w2,w4],[[0,13,2],[1,0,4],[0,6,12],[0,8,16],[5,2,1],[2,10,3],[2,11,17],[1,9,3],[1,7,15],[3,14,18]])]
def s15_D3 : List StD := []
theorem s15_I3 : LevelN true s15_T 3 s15_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s15_C4x0 : levelOK true s15_T s15_t 3 (s15_D3.map Prod.fst) ((s15_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s15_I4 : LevelN true s15_T 4 s15_D4 := levelStep s15_B s15_W s15_I3 (chunks 32 s15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s15_C4x0
  ))
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_I4 (by decide +kernel)
def s16_T : Nat := 0xa888a080a888a080a888a080a888a080
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by intro s hs; cases hs
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[(7,5),(13,12),(13,9),(19,18),(13,5),(19,3),(7,1),(7,3),(7,4),(7,21),(13,21),(13,25),(19,1),(19,25)],[],[])
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGood s16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def s16_D4 : List StD := [
([w0,w1,w3,w2,w4],[[1,0,8],[3,1],[3,1],[1,3],[2,0,6],[0,13,4],[0,9,12],[7,2],[2,11,5],[4,10,5]])]
def s16_D3 : List StD := []
theorem s16_I3 : LevelN true s16_T 3 s16_D3 := by intro s h; cases h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s16_C4x0 : levelOK true s16_T s16_t 3 (s16_D3.map Prod.fst) ((s16_D4.drop (0*32)).take 32) = true := by decide +kernel
theorem s16_I4 : LevelN true s16_T 4 s16_D4 := levelStep s16_B s16_W s16_I3 (chunks 32 s16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact s16_C4x0
  ))
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_I4 (by decide +kernel)
def stopT : Nat := 0xeee0e8a0eec0a080eee0e8a0eec0a080
def stopR : List Nat := [0,1,2,3,4,5]
def stopE : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,6,22),(5,5,37)]
theorem stopB : baseOK stopT stopR stopE = true := by decide +kernel
theorem stopS0 : SliceN true stopR stopT (0xffff0000ffff0000ffff0000ffff,9,[0,2,1,3,5]) := mkSlice (w:=0) stopB s4_B s4_L (by decide +kernel)
theorem stopS1 : SliceN true stopR stopT (0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4]) := mkSlice (w:=32) stopB s7_B s7_L (by decide +kernel)
theorem stopS2 : SliceN true stopR stopT (0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,4,2,5]) := mkSlice (w:=8) stopB s10_B s10_L (by decide +kernel)
theorem stopS3 : SliceN true stopR stopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,4,3,5]) := mkSlice (w:=4) stopB s11_B s11_L (by decide +kernel)
theorem stopS4 : SliceN true stopR stopT (0xcccccccccccccccccccccccccccccccc,7,[2,3,4,0,5]) := mkSlice (w:=2) stopB s10_B s10_L (by decide +kernel)
theorem stopS5 : SliceN true stopR stopT (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,3,4,1,5]) := mkSlice (w:=1) stopB s11_B s11_L (by decide +kernel)
theorem stopS6 : SliceN true stopR stopT (0xffffffff00000000ffffffff,7,[0,1,4,3,2]) := mkSlice (w:=0) stopB s13_B s13_L (by decide +kernel)
theorem stopS7 : SliceN true stopR stopT (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[3,4,0,1,5]) := mkSlice (w:=0) stopB s14_B s14_L (by decide +kernel)
theorem stopS8 : SliceN true stopR stopT (0x55555555555555555555555555555555,6,[1,4,2,3,5]) := mkSlice (w:=0) stopB s14_B s14_L (by decide +kernel)
theorem stopS9 : SliceN true stopR stopT (0xaaaa0000aaaa0000aaaa0000aaaa,6,[2,1,3,5]) := mkSlice (w:=1) stopB s1_B s1_L (by decide +kernel)
theorem stopS10 : SliceN true stopR stopT (0xff00ff0000000000ff00ff0000000000,5,[0,1,2,4]) := mkSlice (w:=40) stopB s5_B s5_L (by decide +kernel)
theorem stopS11 : SliceN true stopR stopT (0xff000000ff000000ff000000ff00,5,[0,2,1,5]) := mkSlice (w:=8) stopB s3_B s3_L (by decide +kernel)
theorem stopS12 : SliceN true stopR stopT (0xf0f0f0f000000000f0f0f0f00000000,5,[3,0,1,4]) := mkSlice (w:=32) stopB s6_B s6_L (by decide +kernel)
theorem stopS13 : SliceN true stopR stopT (0xf000f000f000f000f000f000f000f00,5,[4,0,1,5]) := mkSlice (w:=8) stopB s8_B s8_L (by decide +kernel)
theorem stopS14 : SliceN true stopR stopT (0xcccccccc00000000cccccccc00000000,5,[2,3,0,4]) := mkSlice (w:=34) stopB s5_B s5_L (by decide +kernel)
theorem stopS15 : SliceN true stopR stopT (0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[4,0,2,5]) := mkSlice (w:=10) stopB s9_B s9_L (by decide +kernel)
theorem stopS16 : SliceN true stopR stopT (0x55555555000000005555555500000000,5,[1,2,3,4]) := mkSlice (w:=32) stopB s6_B s6_L (by decide +kernel)
theorem stopS17 : SliceN true stopR stopT (0x44444444444444444444444444444444,5,[4,2,3,5]) := mkSlice (w:=2) stopB s8_B s8_L (by decide +kernel)
theorem stopS18 : SliceN true stopR stopT (0xffff0000ffff0000ffff0000ffff0000,5,[1,0,3,2,5]) := mkSlice (w:=16) stopB s15_B s15_L (by decide +kernel)
theorem stopS19 : SliceN true stopR stopT (0xff00ff00ff00ff00ff00ff00ff00ff,5,[2,0,1,4,5]) := mkSlice (w:=0) stopB s16_B s16_L (by decide +kernel)
theorem stopS20 : SliceN true stopR stopT (0x33333333333333333333333333333333,5,[0,2,3,4,5]) := mkSlice (w:=0) stopB s16_B s16_L (by decide +kernel)
theorem stopS21 : SliceN true stopR stopT (0xff00000000000000ff0000000000,4,[0,1,2]) := mkSlice (w:=40) stopB s2_B s2_L (by decide +kernel)
theorem stopS22 : SliceN true stopR stopT (0xf000f00000000000f000f0000000000,4,[0,1,4]) := mkSlice (w:=40) stopB s2_B s2_L (by decide +kernel)
theorem stopS23 : SliceN true stopR stopT (0xcc000000cc000000cc000000cc00,4,[0,2,5]) := mkSlice (w:=10) stopB s2_B s2_L (by decide +kernel)
theorem stopS24 : SliceN true stopR stopT (0x44444444000000004444444400000000,4,[2,3,4]) := mkSlice (w:=34) stopB s2_B s2_L (by decide +kernel)
theorem stopS25 : SliceN true stopR stopT (0xffff000000000000ffff0000,4,[1,3,0,2]) := mkSlice (w:=16) stopB s12_B s12_L (by decide +kernel)
theorem stopS26 : SliceN true stopR stopT (0xff00ff0000000000ff00ff00,4,[0,4,1,2]) := mkSlice (w:=8) stopB s12_B s12_L (by decide +kernel)
theorem stopS27 : SliceN true stopR stopT (0xf0f0f0f000000000f0f0f0f0,4,[0,1,4,3]) := mkSlice (w:=4) stopB s12_B s12_L (by decide +kernel)
theorem stopS28 : SliceN true stopR stopT (0xf000f000f000f000f000f000f000f0,4,[0,1,4,5]) := mkSlice (w:=4) stopB s12_B s12_L (by decide +kernel)
theorem stopS29 : SliceN true stopR stopT (0xcccccccc00000000cccccccc,4,[2,4,3,0]) := mkSlice (w:=2) stopB s12_B s12_L (by decide +kernel)
theorem stopS30 : SliceN true stopR stopT (0xaaaaaaaa00000000aaaaaaaa,4,[2,3,4,1]) := mkSlice (w:=1) stopB s12_B s12_L (by decide +kernel)
theorem stopS31 : SliceN true stopR stopT (0x22222222222222222222222222222222,4,[2,3,4,5]) := mkSlice (w:=1) stopB s12_B s12_L (by decide +kernel)
def stopZ : List SliceD := [(0xffff0000ffff0000ffff0000ffff,9,[0,2,1,3,5]),(0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,4,2,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,4,3,5]),(0xcccccccccccccccccccccccccccccccc,7,[2,3,4,0,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,3,4,1,5]),(0xffffffff00000000ffffffff,7,[0,1,4,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[3,4,0,1,5]),(0x55555555555555555555555555555555,6,[1,4,2,3,5]),(0xaaaa0000aaaa0000aaaa0000aaaa,6,[2,1,3,5]),(0xff00ff0000000000ff00ff0000000000,5,[0,1,2,4]),(0xff000000ff000000ff000000ff00,5,[0,2,1,5]),(0xf0f0f0f000000000f0f0f0f00000000,5,[3,0,1,4]),(0xf000f000f000f000f000f000f000f00,5,[4,0,1,5]),(0xcccccccc00000000cccccccc00000000,5,[2,3,0,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[4,0,2,5]),(0x55555555000000005555555500000000,5,[1,2,3,4]),(0x44444444444444444444444444444444,5,[4,2,3,5]),(0xffff0000ffff0000ffff0000ffff0000,5,[1,0,3,2,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[2,0,1,4,5]),(0x33333333333333333333333333333333,5,[0,2,3,4,5]),(0xff00000000000000ff0000000000,4,[0,1,2]),(0xf000f00000000000f000f0000000000,4,[0,1,4]),(0xcc000000cc000000cc000000cc00,4,[0,2,5]),(0x44444444000000004444444400000000,4,[2,3,4]),(0xffff000000000000ffff0000,4,[1,3,0,2]),(0xff00ff0000000000ff00ff00,4,[0,4,1,2]),(0xf0f0f0f000000000f0f0f0f0,4,[0,1,4,3]),(0xf000f000f000f000f000f000f000f0,4,[0,1,4,5]),(0xcccccccc00000000cccccccc,4,[2,4,3,0]),(0xaaaaaaaa00000000aaaaaaaa,4,[2,3,4,1]),(0x22222222222222222222222222222222,4,[2,3,4,5])]
theorem stopY : ∀ s ∈ stopZ, SliceN true stopR stopT s := by
  unfold stopZ
  simp only [List.forall_mem_cons]
  exact ⟨stopS0,stopS1,stopS2,stopS3,stopS4,stopS5,stopS6,stopS7,stopS8,stopS9,stopS10,stopS11,stopS12,stopS13,stopS14,stopS15,stopS16,stopS17,stopS18,stopS19,stopS20,stopS21,stopS22,stopS23,stopS24,stopS25,stopS26,stopS27,stopS28,stopS29,stopS30,stopS31,by simp⟩
def stopC : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(8,[]),(4,[]),(7,[]),(3,[]),(5,[]),(13,[]),(17,[]),(6,[]),(15,[]),(1,[]),(2,[(0,0,1)]),(19,[]),(20,[]),(2,[(3,3,1)]),(3,[(0,1,3)]),(16,[]),(2,[(0,1,4)]),(3,[(0,0,1)]),(3,[(0,0,3)]),(5,[(3,0,3)]),(1,[(0,0,1)]),(2,[(0,0,4)]),(22,[]),(24,[]),(3,[(2,1,3)]),(12,[]),(3,[(0,1,4)]),(5,[(0,3,1)]),(1,[(3,2,1)]),(6,[(0,0,1)]),(1,[(0,0,3)]),(2,[(3,0,1)]),(4,[(3,0,1)]),(6,[(0,1,3)]),(1,[(0,1,3)]),(2,[(2,0,3)]),(2,[(1,0,3)]),(3,[(0,0,4)]),(4,[(0,0,1)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(3,[(0,3,4)]),(3,[(3,0,1)]),(5,[(3,0,1)]),(6,[(3,4,1)]),(3,[(3,3,4)]),(2,[(2,1,3)]),(6,[(0,0,3)]),(2,[(3,0,4)]),(3,[(3,0,3)]),(8,[(0,0,3)]),(3,[(3,3,1)]),(4,[(0,1,4)]),(5,[(3,1,3)]),(6,[(2,1,3)]),(10,[]),(1,[(2,1,3)]),(4,[(0,3,1)]),(6,[(0,0,4),(1,5,2)]),(1,[(0,0,2),(1,5,4)]),(1,[(1,2,3),(0,5,1)]),(3,[(1,0,1),(2,5,2)]),(3,[(1,0,2)]),(4,[(1,3,0)]),(5,[(2,0,1)]),(3,[(1,0,1),(0,5,3)]),(4,[(0,0,4)]),(4,[(3,0,4)]),(0,[(0,0,1)]),(1,[(2,0,2)]),(3,[(1,0,1)]),(3,[(3,0,4)]),(2,[(1,0,3),(0,5,4)]),(5,[(2,3,1)]),(31,[]),(0,[(1,1,2)]),(0,[(1,2,3)]),(1,[(1,0,1),(2,5,4)]),(2,[(0,1,3)]),(3,[(1,1,3)]),(6,[(2,4,3)]),(6,[(3,4,3)]),(14,[]),(3,[(0,3,1)]),(3,[(1,0,3)]),(3,[(2,1,3),(3,5,4)]),(5,[(0,3,4)]),(5,[(1,0,2)]),(6,[(1,4,3),(0,5,1)]),(8,[(2,0,3)]),(28,[]),(0,[(0,0,2),(0,5,1)]),(0,[(0,0,3),(0,2,3)]),(0,[(1,1,3),(0,5,0)]),(0,[(1,1,3),(0,5,2)]),(1,[(1,0,2)]),(2,[(2,0,1)]),(3,[(3,1,3)]),(5,[(3,1,4)]),(7,[(0,2,0)]),(8,[(3,2,0)]),(11,[]),(18,[]),(0,[(0,1,2),(3,5,0)]),(0,[(0,1,3),(3,5,2)]),(2,[(0,0,3)]),(2,[(1,3,0)]),(3,[(2,0,3),(1,5,2)]),(4,[(0,3,0),(1,5,2)]),(5,[(0,0,1)]),(5,[(0,1,4)]),(5,[(0,3,0)]),(6,[(2,0,4)]),(0,[(0,1,3),(3,5,0)]),(0,[(1,0,2)]),(1,[(1,2,3)]),(1,[(3,3,1)]),(2,[(1,0,1)]),(3,[(2,0,3)]),(4,[(2,0,1)]),(4,[(2,3,1)]),(4,[(3,3,4)]),(5,[(0,0,1),(3,5,3)]),(5,[(0,1,3)]),(5,[(3,0,4)]),(0,[(0,1,2),(3,5,3)]),(0,[(2,0,3)]),(1,[(0,2,3),(3,5,1)]),(1,[(0,3,1)]),(2,[(0,0,3),(1,5,2)]),(2,[(0,3,4)]),(2,[(1,0,1),(2,5,2)]),(2,[(1,1,3)]),(3,[(0,0,4),(3,5,1)]),(3,[(3,1,0)]),(3,[(3,3,0)]),(4,[(0,3,4)]),(4,[(1,0,1)]),(4,[(3,1,4)]),(5,[(0,0,4)]),(6,[(1,0,1),(2,5,2)]),(6,[(1,0,4)]),(0,[(0,0,1),(0,2,5)]),(0,[(0,0,1),(3,5,2)]),(0,[(0,0,2),(0,5,3)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,2,3)]),(0,[(0,1,4),(3,5,0)]),(0,[(0,1,4),(3,5,2)]),(0,[(0,1,4),(3,5,3)]),(0,[(0,2,3)]),(0,[(0,2,3),(2,0,5)]),(0,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(3,5,0)]),(0,[(0,3,4),(3,5,2)]),(0,[(1,0,1),(0,2,5)]),(0,[(2,0,3),(0,2,3)]),(0,[(3,0,3),(3,5,2)]),(0,[(3,1,3),(3,5,0)]),(1,[(0,0,1),(1,5,2)]),(1,[(0,1,0)]),(1,[(0,2,0)]),(1,[(0,3,0)]),(1,[(1,0,1)]),(1,[(3,0,3),(3,5,1)]),(2,[(3,3,0)]),(3,[(0,0,3),(3,5,1)]),(4,[(2,3,0)]),(4,[(3,3,1)]),(5,[(0,0,4),(3,5,3)]),(6,[(1,4,3)]),(8,[(0,0,2)]),(0,[(0,0,1),(0,0,3)]),(0,[(0,0,2)]),(0,[(0,0,4)]),(0,[(0,1,0),(3,1,2)]),(0,[(0,1,3),(0,5,0),(3,6,2)]),(0,[(0,2,4)]),(0,[(1,0,1)]),(0,[(1,0,3),(0,5,2)]),(0,[(1,1,2),(0,0,5)]),(0,[(1,2,3),(0,0,5)]),(0,[(2,0,1)]),(0,[(2,0,1),(0,2,1)]),(0,[(2,0,3),(3,5,2)]),(0,[(2,1,0),(3,5,2)]),(0,[(2,1,0),(3,5,3)]),(0,[(2,1,2),(3,5,0)]),(0,[(2,1,3)]),(0,[(2,1,3),(3,5,0)]),(0,[(2,1,3),(3,5,2)]),(0,[(2,2,3)]),(0,[(2,2,3),(3,5,0)]),(0,[(2,3,2),(3,5,0)]),(0,[(3,0,2),(3,5,3)]),(0,[(3,0,3),(3,5,1)]),(0,[(3,0,4),(3,5,2)]),(0,[(3,0,4),(3,5,3)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(0,[(3,1,4)]),(0,[(3,1,4),(3,5,0)]),(0,[(3,2,4),(3,5,0)]),(0,[(3,3,4)]),(0,[(3,3,4),(3,5,0)]),(0,[(3,3,4),(3,5,2)]),(1,[(0,2,1),(1,5,0)]),(1,[(1,0,2),(0,1,5)]),(1,[(1,0,3)]),(1,[(3,0,1)]),(1,[(3,2,0)]),(1,[(3,3,0)]),(2,[(3,3,4)]),(4,[(0,3,0)]),(4,[(1,3,0),(0,5,4)]),(4,[(1,3,1)]),(4,[(3,0,3)]),(5,[(1,0,1),(0,5,3)]),(5,[(1,3,1)]),(5,[(2,3,0)]),(6,[(2,1,4)]),(8,[(2,0,2)]),(0,[]),(0,[(1,0,1),(0,5,4)]),(0,[(1,0,2),(0,5,4)]),(0,[(1,0,2),(2,5,1)]),(0,[(1,0,2),(2,5,3)]),(0,[(1,1,2),(0,5,4)]),(0,[(2,1,3),(0,0,4)]),(0,[(2,3,2),(3,5,4)]),(1,[(0,0,2)]),(1,[(0,0,3),(0,1,3)]),(1,[(1,0,1),(0,5,3)]),(1,[(1,0,1),(2,5,2)]),(1,[(2,0,3),(1,5,4)]),(1,[(2,1,3),(1,5,0)]),(1,[(3,2,3),(0,1,3)]),(2,[(0,3,1)]),(3,[(1,0,1),(0,5,4)]),(3,[(1,0,3),(0,5,4)]),(3,[(1,1,3),(2,5,2)]),(3,[(1,3,1),(2,5,2)]),(3,[(3,1,3),(3,5,4)]),(4,[(2,0,3)]),(5,[(1,0,1)]),(6,[(0,4,1)]),(6,[(3,0,1)]),(0,[(0,0,2),(2,1,3)]),(0,[(0,0,2),(3,3,4)]),(0,[(0,0,4),(2,2,3)]),(0,[(1,1,3),(0,0,4)]),(0,[(2,0,1),(3,3,4)]),(0,[(2,1,3),(0,2,4)]),(0,[(3,1,3),(0,0,4)]),(1,[(1,0,1),(3,2,5)]),(1,[(1,1,3)]),(1,[(1,2,0)]),(1,[(2,2,3),(3,5,1)]),(1,[(3,2,1),(1,5,0)]),(3,[(0,1,0)]),(3,[(0,3,0)]),(3,[(2,3,1),(3,5,4)]),(3,[(3,4,0)]),(3,[(3,4,1)]),(4,[(1,0,3)]),(5,[(0,0,3)]),(5,[(1,0,3)]),(5,[(2,1,2)]),(6,[(1,0,3)]),(6,[(3,3,1)]),(7,[(0,3,0)]),(26,[]),(27,[]),(0,[(0,0,1),(0,2,3)]),(0,[(0,0,2),(0,1,4)]),(0,[(0,0,2),(0,2,1)]),(0,[(0,0,2),(0,2,3)]),(0,[(0,0,2),(1,1,3)]),(0,[(0,0,2),(2,2,3)]),(0,[(0,0,2),(3,1,3)]),(0,[(0,0,3),(0,1,4)]),(0,[(0,0,3),(0,3,4)]),(0,[(0,0,3),(1,5,1)]),(0,[(0,0,4),(0,2,3)]),(0,[(0,1,2),(3,5,3),(0,2,3)]),(0,[(0,2,3),(0,0,5)]),(0,[(0,2,3),(0,2,4)]),(0,[(1,0,2),(3,1,3)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,1,0),(3,3,4)]),(0,[(1,1,3),(0,2,4)]),(0,[(2,0,1),(0,2,3)]),(0,[(2,0,1),(2,2,3)]),(0,[(2,1,3),(3,0,2)]),(0,[(2,1,3),(3,0,4)]),(0,[(2,2,3),(0,2,4)]),(0,[(3,0,2),(3,3,2)]),(0,[(3,0,2),(3,3,4)]),(0,[(3,1,2),(0,0,4)]),(0,[(3,1,2),(3,3,4)]),(0,[(3,1,3),(0,0,3)]),(0,[(3,1,3),(0,2,4)]),(1,[(0,0,2),(3,5,1)]),(1,[(0,0,3),(2,1,3)]),(1,[(1,2,0),(0,3,5)]),(1,[(2,0,1)]),(1,[(2,0,3)]),(1,[(2,0,3),(3,5,1)]),(1,[(2,1,2)]),(1,[(2,2,0),(3,5,1)]),(1,[(2,2,3),(1,5,0)]),(1,[(3,0,1),(3,2,1)]),(1,[(3,2,3),(0,5,1)]),(2,[(1,0,1),(3,3,5)]),(2,[(2,3,0)]),(2,[(3,0,3)]),(3,[(1,0,1),(3,3,5)]),(3,[(3,1,4),(3,5,3)]),(5,[(1,1,3)]),(5,[(2,1,3)]),(5,[(2,3,1),(3,5,4)]),(6,[(0,1,4)]),(6,[(2,3,4)]),(7,[(0,0,3)]),(8,[(0,0,2),(0,0,3)]),(8,[(0,2,0)]),(9,[]),(29,[]),(0,[(0,0,1),(0,5,4)]),(0,[(0,0,1),(2,2,5)]),(0,[(0,0,1),(3,1,2)]),(0,[(0,0,2),(0,1,3)]),(0,[(0,0,2),(0,1,4),(1,5,6)]),(0,[(0,0,2),(0,3,4)]),(0,[(0,0,2),(1,5,1)]),(0,[(0,0,2),(1,5,3)]),(0,[(0,0,2),(2,2,1)]),(0,[(0,0,2),(3,1,4)]),(0,[(0,0,2),(3,3,4),(1,6,5)]),(0,[(0,0,3),(0,2,1)]),(0,[(0,0,3),(2,2,1)]),(0,[(0,0,3),(3,1,2)]),(0,[(0,0,3),(3,1,4)]),(0,[(0,0,4),(2,2,3),(1,6,5)]),(0,[(0,1,2),(0,0,4),(1,5,6)]),(0,[(0,1,2),(0,0,5)]),(0,[(0,1,2),(0,2,3)]),(0,[(0,1,2),(2,0,3)]),(0,[(0,1,3)]),(0,[(0,1,3),(0,0,2)]),(0,[(0,1,3),(0,0,4)]),(0,[(0,1,3),(0,2,4)]),(0,[(0,1,3),(0,5,2),(3,6,2)]),(0,[(0,1,3),(1,0,2)]),(0,[(0,1,3),(3,0,2)]),(0,[(0,1,3),(3,0,4)]),(0,[(0,1,3),(3,5,2),(1,0,2)]),(0,[(0,1,4),(1,0,2)]),(0,[(0,2,3),(0,5,4)]),(0,[(0,3,2),(3,1,5)]),(0,[(1,0,1),(0,2,3)]),(0,[(1,0,1),(0,2,4)]),(0,[(1,0,1),(1,2,3)]),(0,[(1,0,1),(2,2,3)]),(0,[(1,0,1),(3,2,4),(3,6,5)]),(0,[(1,0,2),(0,1,4),(3,6,2)]),(0,[(1,0,2),(0,1,4),(3,6,5)]),(0,[(1,0,3)]),(0,[(1,0,3),(0,2,4)]),(0,[(1,0,3),(3,1,2)]),(0,[(1,1,3),(0,5,2),(0,0,4)]),(0,[(1,2,3),(2,2,3)]),(0,[(2,0,1),(0,3,4)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,0,1),(3,1,2)]),(0,[(2,0,1),(3,3,4),(1,6,5)]),(0,[(2,0,3),(2,2,1)]),(0,[(2,2,3),(0,2,3)]),(0,[(3,0,1),(1,2,3)]),(0,[(3,0,2),(3,1,2)]),(0,[(3,0,4),(3,3,2)]),(0,[(3,1,2),(0,0,4),(1,5,6)]),(0,[(3,1,2),(0,2,3)]),(0,[(3,1,2),(0,2,4)]),(0,[(3,1,2),(0,3,4)]),(0,[(3,1,2),(2,2,3)]),(0,[(3,1,2),(3,0,3)]),(0,[(3,1,2),(3,0,4)]),(0,[(3,1,2),(3,3,4),(1,6,5)]),(0,[(3,1,3),(0,2,3)]),(0,[(3,1,3),(3,0,2)]),(0,[(3,1,3),(3,0,4)]),(0,[(3,1,4),(0,2,3)]),(0,[(3,2,3),(0,2,3)]),(0,[(3,2,3),(2,2,3)]),(1,[(0,0,1),(0,2,3)]),(1,[(0,0,1),(2,3,5)]),(1,[(0,0,2),(0,0,3)]),(1,[(0,1,2)]),(1,[(0,2,0),(1,5,4)]),(1,[(0,2,0),(3,2,1)]),(1,[(0,2,1),(3,5,0)]),(1,[(0,2,3)]),(1,[(0,2,3),(3,5,0)]),(1,[(1,0,1),(3,2,3)]),(1,[(1,1,2)]),(1,[(1,1,3),(2,5,4)]),(1,[(1,2,1)]),(1,[(1,2,3),(0,5,0)]),(1,[(2,0,2),(0,1,2)]),(1,[(2,0,2),(2,3,5)]),(1,[(2,0,2),(3,5,3)]),(1,[(2,0,3),(0,1,3)]),(1,[(3,2,1),(2,3,5)]),(1,[(3,2,1),(3,5,3)]),(1,[(3,2,3),(3,0,1)]),(2,[(0,0,3),(3,5,1)]),(2,[(1,0,1),(0,5,4)]),(2,[(1,0,1),(2,5,3)]),(2,[(1,2,3)]),(2,[(1,3,2)]),(2,[(2,3,4)]),(2,[(3,2,3)]),(2,[(3,4,1)]),(3,[(0,0,1),(1,5,2)]),(3,[(0,0,1),(1,5,3)]),(3,[(1,0,1),(3,4,5)]),(3,[(2,3,1)]),(3,[(3,1,4)]),(3,[(3,4,3)]),(4,[(0,0,3)]),(4,[(0,1,3)]),(4,[(1,0,1),(0,5,4)]),(5,[(0,0,1),(1,3,5)]),(5,[(0,3,0),(1,5,2)]),(5,[(1,0,1),(0,5,4)]),(5,[(1,1,0)]),(5,[(1,1,0),(0,5,4)]),(5,[(1,3,0)]),(5,[(1,3,0),(0,5,4)]),(5,[(2,3,1),(1,5,4)]),(6,[(0,3,1)]),(6,[(0,3,4)]),(6,[(0,4,3)]),(6,[(1,0,1)]),(6,[(1,0,1),(0,5,3)]),(6,[(1,1,3)]),(6,[(1,4,0)]),(6,[(2,0,3),(1,5,2)]),(7,[(0,2,0),(0,3,0)]),(8,[(0,2,4)]),(8,[(3,3,0)]),(16,[(0,0,2)]),(17,[(0,1,3)]),(17,[(0,2,3)]),(21,[]),(23,[]),(0,[(0,0,1),(0,1,2)]),(0,[(0,0,1),(0,1,2),(0,2,3)]),(0,[(0,0,1),(0,2,5),(0,3,5)]),(0,[(0,0,1),(0,3,4)]),(0,[(0,0,1),(2,2,3)]),(0,[(0,0,1),(3,3,4)]),(0,[(0,0,1),(3,5,2),(0,6,3)]),(0,[(0,0,2),(0,1,3),(1,5,6)]),(0,[(0,0,2),(1,1,3),(0,2,6)]),(0,[(0,0,2),(1,1,3),(0,6,4)]),(0,[(0,0,2),(1,5,1),(0,6,4)]),(0,[(0,0,2),(2,1,3),(1,6,5)]),(0,[(0,0,2),(2,2,3),(3,6,4)]),(0,[(0,0,2),(3,1,2)]),(0,[(0,0,3),(0,2,1),(1,5,6)]),(0,[(0,0,3),(0,2,5)]),(0,[(0,0,3),(1,5,1),(0,6,4)]),(0,[(0,0,3),(2,2,1),(1,6,5)]),(0,[(0,0,3),(3,1,2),(0,0,1)]),(0,[(0,0,3),(3,5,1),(3,6,2)]),(0,[(0,0,3),(3,5,2),(3,1,2)]),(0,[(0,0,4),(2,1,3)]),(0,[(0,0,4),(3,1,2)]),(0,[(0,0,4),(3,1,3)]),(0,[(0,0,4),(3,5,1),(3,6,2)]),(0,[(0,0,4),(3,5,3),(3,6,2)]),(0,[(0,1,0),(0,3,5),(2,2,5)]),(0,[(0,1,0),(0,3,5),(3,6,4)]),(0,[(0,1,2)]),(0,[(0,1,2),(0,0,1)]),(0,[(0,1,2),(0,0,2)]),(0,[(0,1,2),(0,0,3)]),(0,[(0,1,2),(0,0,4)]),(0,[(0,1,2),(0,2,4)]),(0,[(0,1,2),(0,3,4)]),(0,[(0,1,2),(1,0,3)]),(0,[(0,1,2),(2,2,3)]),(0,[(0,1,2),(3,0,2)]),(0,[(0,1,2),(3,0,3)]),(0,[(0,1,2),(3,0,3),(0,0,1)]),(0,[(0,1,2),(3,0,4)]),(0,[(0,1,2),(3,3,4)]),(0,[(0,1,3),(0,0,3)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,1,3),(1,0,2),(3,5,6)]),(0,[(0,1,3),(2,0,3)]),(0,[(0,1,3),(3,5,2),(0,2,3)]),(0,[(0,1,4),(0,0,2)]),(0,[(0,1,4),(0,0,3)]),(0,[(0,1,4),(0,2,3)]),(0,[(0,1,4),(3,5,3),(0,2,3)]),(0,[(0,1,4),(3,5,3),(0,6,2)]),(0,[(0,2,3),(0,0,2)]),(0,[(0,2,3),(0,0,3)]),(0,[(0,2,3),(0,0,4)]),(0,[(0,2,3),(1,0,1)]),(0,[(0,2,3),(2,0,1)]),(0,[(0,2,3),(3,0,2)]),(0,[(0,2,3),(3,0,4)]),(0,[(0,2,3),(3,1,2)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(1,0,1)]),(0,[(0,3,4),(2,0,1)]),(0,[(0,3,4),(2,1,5),(3,6,2)]),(0,[(0,3,4),(3,0,2)]),(0,[(0,3,4),(3,1,2)]),(0,[(1,0,1),(0,0,2)]),(0,[(1,0,1),(0,1,2)]),(0,[(1,0,1),(0,1,3)]),(0,[(1,0,1),(0,2,3),(0,5,4)]),(0,[(1,0,1),(0,2,5),(0,2,3)]),(0,[(1,0,1),(0,2,5),(0,6,3)]),(0,[(1,0,1),(1,2,3),(0,5,4)]),(0,[(1,0,1),(1,2,3),(0,5,6)]),(0,[(1,0,1),(2,0,3)]),(0,[(1,0,1),(2,2,3),(0,5,4)]),(0,[(1,0,2),(0,0,1)]),(0,[(1,0,2),(0,1,2)]),(0,[(1,0,2),(0,1,4),(3,6,3)]),(0,[(1,0,2),(0,3,4),(2,1,6)]),(0,[(1,0,2),(0,5,3),(3,1,3)]),(0,[(1,0,2),(0,5,3),(3,1,4)]),(0,[(1,0,2),(0,5,3),(3,1,6)]),(0,[(1,0,2),(0,5,4),(3,1,3)]),(0,[(1,0,2),(2,5,1),(0,3,4)]),(0,[(1,0,3),(0,0,2)]),(0,[(1,0,3),(0,1,3)]),(0,[(1,0,3),(0,1,5),(3,1,2)]),(0,[(1,0,3),(0,1,5),(3,6,2)]),(0,[(1,0,3),(3,0,3)]),(0,[(1,0,3),(3,1,2),(0,5,4)]),(0,[(1,0,4),(0,0,1)]),(0,[(1,1,0),(0,3,5),(3,3,2)]),(0,[(1,1,0),(0,3,5),(3,6,2)]),(0,[(1,1,0),(2,3,2),(3,6,4)]),(0,[(1,1,0),(2,3,2),(3,6,5)]),(0,[(1,1,2),(0,0,1)]),(0,[(1,1,2),(0,0,2)]),(0,[(1,1,2),(0,1,3)]),(0,[(1,1,2),(3,0,3),(3,6,5)]),(0,[(1,1,2),(3,1,2)]),(0,[(1,1,3)]),(0,[(1,1,3),(0,0,3)]),(0,[(1,1,3),(0,5,2),(0,0,6)]),(0,[(1,1,3),(0,5,2),(0,2,4)]),(0,[(1,1,3),(0,5,2),(0,6,4)]),(0,[(1,1,3),(3,0,4),(3,6,2)]),(0,[(1,1,4),(0,0,1)]),(0,[(1,2,3),(0,0,2)]),(0,[(1,2,3),(0,1,3)]),(0,[(1,3,2),(2,5,1)]),(0,[(2,0,1),(0,1,2)]),(0,[(2,0,1),(0,1,3)]),(0,[(2,0,1),(0,2,4)]),(0,[(2,0,1),(2,2,3),(1,6,5)]),(0,[(2,0,1),(2,2,3),(3,6,4)]),(0,[(2,0,1),(3,5,3),(3,6,2)]),(0,[(2,0,2),(0,1,2)]),(0,[(2,0,2),(3,1,3)]),(0,[(2,0,2),(3,1,4)]),(0,[(2,0,3),(0,1,3)]),(0,[(2,0,3),(0,2,4)]),(0,[(2,0,3),(1,1,5)]),(0,[(2,0,3),(2,2,1),(1,5,6)]),(0,[(2,0,3),(2,2,3)]),(0,[(2,0,3),(3,0,3)]),(0,[(2,0,3),(3,1,2)]),(0,[(2,0,3),(3,5,1),(3,6,2)]),(0,[(2,1,0),(0,3,0)]),(0,[(2,1,0),(0,3,0),(1,5,6)]),(0,[(2,1,0),(3,5,3),(0,2,3)]),(0,[(2,1,0),(3,5,3),(0,6,2)]),(0,[(2,1,2)]),(0,[(2,1,2),(0,0,2)]),(0,[(2,1,2),(0,2,3)]),(0,[(2,1,2),(3,1,2)]),(0,[(2,1,3),(0,0,2)]),(0,[(2,1,3),(0,0,3)]),(0,[(2,1,3),(0,0,4),(1,5,6)]),(0,[(2,2,3),(0,0,3)]),(0,[(2,2,3),(0,1,3)]),(0,[(2,2,3),(1,0,1)]),(0,[(3,0,1)]),(0,[(3,0,1),(0,0,2)]),(0,[(3,0,1),(0,0,3)]),(0,[(3,0,1),(0,2,3)]),(0,[(3,0,1),(0,2,4)]),(0,[(3,0,1),(2,0,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1),(3,3,4)]),(0,[(3,0,2)]),(0,[(3,0,2),(0,0,1)]),(0,[(3,0,2),(3,1,3)]),(0,[(3,0,2),(3,1,4)]),(0,[(3,0,3),(0,0,2)]),(0,[(3,0,3),(0,2,4)]),(0,[(3,0,3),(3,1,2)]),(0,[(3,0,3),(3,5,1),(2,2,1)]),(0,[(3,0,3),(3,5,1),(3,6,2)]),(0,[(3,0,3),(3,5,2),(0,2,3)]),(0,[(3,0,4),(0,0,1)]),(0,[(3,1,2),(0,0,1)]),(0,[(3,1,2),(0,0,4),(3,6,2)]),(0,[(3,1,2),(0,1,3)]),(0,[(3,1,2),(1,2,3)]),(0,[(3,1,2),(2,2,3),(3,6,4)]),(0,[(3,1,2),(3,0,3),(1,5,6)]),(0,[(3,1,3),(0,0,2)]),(0,[(3,1,3),(1,2,3)]),(0,[(3,1,3),(3,2,3),(3,6,4)]),(0,[(3,1,3),(3,2,4),(3,6,3)]),(0,[(3,1,4),(0,0,1)]),(0,[(3,1,4),(3,5,3),(3,6,2)]),(0,[(3,2,3)]),(0,[(3,2,3),(0,0,2)]),(0,[(3,2,3),(1,0,1)]),(0,[(3,3,4),(3,5,1),(3,6,2)]),(1,[(0,0,1),(0,1,2)]),(1,[(0,0,1),(0,1,3)]),(1,[(0,0,1),(1,2,3)]),(1,[(0,0,1),(1,2,3),(0,1,6)]),(1,[(0,0,1),(1,5,3)]),(1,[(0,0,1),(2,1,2)]),(1,[(0,0,1),(2,1,3)]),(1,[(0,0,1),(2,2,3)]),(1,[(0,0,1),(3,2,3)]),(1,[(0,0,2),(0,1,3)]),(1,[(0,0,3),(0,1,2)]),(1,[(0,0,3),(1,5,2)]),(1,[(0,0,3),(2,1,2)]),(1,[(0,1,3),(0,0,5)]),(1,[(0,2,1)]),(1,[(0,2,1),(3,5,3)]),(1,[(0,2,3),(1,0,1),(2,6,4)]),(1,[(0,3,1),(3,2,5)]),(1,[(0,3,2),(3,5,1)]),(1,[(1,0,1),(2,2,3)]),(1,[(1,0,1),(2,5,3)]),(1,[(1,0,1),(3,2,1)]),(1,[(1,0,2),(0,1,3)]),(1,[(1,0,2),(1,1,3)]),(1,[(1,0,2),(2,1,3)]),(1,[(1,0,3),(0,5,1)]),(1,[(1,0,3),(3,2,1)]),(1,[(1,1,3),(0,0,5)]),(1,[(1,2,3),(0,0,1)]),(1,[(1,3,1),(2,5,4)]),(1,[(2,0,2),(0,1,3)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,3),(2,1,2)]),(1,[(2,1,3),(3,5,0)]),(1,[(2,2,0),(3,5,3)]),(1,[(2,2,1),(3,5,0)]),(1,[(2,2,3),(3,0,1)]),(1,[(2,2,3),(3,5,0)]),(1,[(3,0,1),(2,1,2)]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1),(3,3,1)]),(1,[(3,0,1),(3,5,3)]),(1,[(3,0,2)]),(1,[(3,0,2),(3,5,1)]),(1,[(3,0,3)]),(1,[(3,1,2)]),(1,[(3,1,3)]),(1,[(3,2,1),(0,1,3)]),(1,[(3,2,1),(2,1,3)]),(1,[(3,2,1),(3,0,1)]),(1,[(3,2,1),(3,0,3)]),(1,[(3,2,3),(0,0,3)]),(2,[(0,1,0)]),(2,[(0,3,0),(3,5,1)]),(2,[(1,3,0),(0,1,4)]),(2,[(2,2,3)]),(2,[(3,1,3)]),(2,[(3,1,4)]),(2,[(3,4,0)]),(3,[(0,0,1),(1,5,4)]),(3,[(0,0,1),(2,3,5)]),(3,[(0,0,1),(3,5,3)]),(3,[(0,0,3),(1,5,1)]),(3,[(0,0,4),(1,1,5)]),(3,[(0,0,4),(2,3,5)]),(3,[(0,3,0),(3,5,1)]),(3,[(1,0,2),(0,1,5)]),(3,[(1,0,2),(2,1,5)]),(3,[(2,0,1),(1,0,2)]),(3,[(2,3,4)]),(4,[(0,3,0),(3,5,1)]),(4,[(1,2,0)]),(4,[(1,3,1),(0,5,4)]),(4,[(2,3,0),(0,1,4)]),(4,[(2,3,1),(1,5,2)]),(5,[(0,0,3),(1,5,4)]),(5,[(0,0,3),(3,5,1)]),(5,[(0,0,4),(1,3,5)]),(5,[(0,0,4),(3,5,1)]),(5,[(0,1,0),(3,5,3)]),(5,[(0,3,0),(1,1,5)]),(5,[(1,1,3),(2,5,2)]),(5,[(1,3,1),(2,5,2)]),(5,[(2,0,3)]),(5,[(2,1,3),(3,5,4)]),(5,[(3,1,4),(1,5,3)]),(5,[(3,3,4)]),(5,[(3,4,1),(3,5,3)]),(6,[(0,0,3),(3,5,1)]),(6,[(0,0,4)]),(6,[(0,4,0),(1,5,2)]),(6,[(0,4,1),(3,5,3)]),(6,[(1,3,1),(2,5,2)]),(6,[(1,3,4)]),(6,[(2,0,1)]),(6,[(2,0,3)]),(6,[(2,4,0),(3,5,3)]),(6,[(3,0,3)]),(6,[(3,0,3),(3,5,4)]),(6,[(3,3,4)]),(7,[(0,0,2)]),(9,[(0,0,2)]),(9,[(0,0,3)]),(9,[(0,2,3)]),(9,[(3,0,2)]),(9,[(3,0,3)]),(13,[(0,2,3)]),(13,[(3,0,3)]),(16,[(2,0,2)]),(25,[]),(30,[])]
def stopt : Tabs := (stopC.map (mkCut true stopZ),[(25,9),(46,14),(22,6),(13,12),(22,18),(22,20),(26,18),(13,5),(37,5),(13,9),(7,6),(25,24),(43,11),(7,3),(26,24),(7,5),(46,44),(54,38),(37,36),(46,42),(37,33),(46,38),(43,41),(43,42),(27,19),(43,35),(53,21),(25,17),(27,11),(54,52),(53,49),(57,49),(13,14),(57,41),(53,52),(15,11),(30,28),(29,28),(13,1),(23,19),(15,14),(26,10),(22,28),(22,19),(29,21),(30,14),(7,1),(7,11),(39,35),(7,14),(45,44),(23,21),(39,38),(58,56),(15,5),(45,41),(7,4),(58,50),(7,2),(13,4),(57,56),(54,50),(22,14),(7,38),(13,11),(25,11),(27,17),(25,49),(43,9),(7,35),(15,3),(22,4),(22,21),(25,19),(25,21),(25,28),(26,19),(30,20),(37,1),(43,3),(46,12),(58,42)],[],[[1,2,0,1]])
theorem stopW : TabsP true stopR stopT stopt := ⟨cutsGood stopY (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
noncomputable def stopD10 : List StD := [
([w0,w1,w3,w2,w4,w5],[[5,3,15,10,5000],[4,11,13,3,5000],[6,10,5000,7,3],[723,0,2],[1,3,510,8,5000],[5000,9,14,4,5],[7,5,6,14,5000],[723,2,0],[8,5,510,1,5000],[5000,6,4,7,9],[723,2,0],[5000,12,4,510,1],[723,0,2],[5000,8,6,510,1],[723,17,0]])]
noncomputable def stopD9 : List StD := [
([w6,w0,w1,w3,w2,w4,w5],[[502],[505],[501,4,13,504,5000],[501,6,24,500,5000],[674,28,0],[501,508,1,521,12,516],[502,505,32,5,3],[501,11,505,3],[501,18,505,3],[674,0,2],[501,3,521,8,1,505],[9,14,502,5],[7,5,502,14],[674,2,0],[524,8,5,1,16],[6,4,7,9],[674,2,0],[12,4,521,1],[674,0,2],[8,6,521,1],[674,17,0]]),
([w0,w1,w26,w3,w2,w4,w5],[[502,505,32],[502,1108],[505,23,10],[505,10,23],[615,0,2],[505,10,23],[502,5],[502,22,15],[502,15,22],[615,2,0],[502,15,22],[502,5000,504],[502,5000,500],[615,0,502],[502,508,510],[5000,6,4,509,7],[615,2,0],[5000,12,4,664,1],[615,0,2],[5000,8,6,664,1,509],[615,17,0]]),
([w23,w0,w1,w3,w2,w4,w5],[[500,505,10],[500,502,5],[500,849],[500,7],[689,2,0],[500,510,508,8],[5,3,509,15],[503,19,504,9],[500,6,24],[689,0,2],[1,3,540,8],[503,9,504,19],[500,27,6],[689,2,0],[8,5,540,1,509],[500,6,504,38],[689,2,0],[503,9,540,1,12,504],[689,0,2],[500,6,25],[689,17,0]]),
([w11,w0,w1,w3,w2,w4,w5],[[504,505,11],[504,502,14,5000],[500],[504,849],[700,0,2],[504,510,508,12],[5,3,15,10,5000],[504,4,13],[21,10,500,7,5000],[700,0,2],[1,3,541,8],[504,20,4],[7,5,500,21,5000],[700,2,0],[8,5,541,1,5000],[504,4,500,38],[700,2,0],[504,4,20],[700,0,2],[523,8,7,1,21],[700,17,0]]),
([w8,w0,w1,w3,w2,w4,w5],[[504],[503,5,507,15,502],[505],[503,5000,6,506,7,500],[569,0],[503,508,1,731,8,526],[501,11,505,23],[504,505,43,4,11],[501,6,505,11,5000,7],[569,0,2],[501,11,731,8,1,505],[503,5000,14,504,4,5],[7,5,506,6,507],[569,2,0],[524,8,5,1,16],[503,4,504,19],[569,2,0],[503,4,731,1,12,504],[569,0,2],[523,8,6,1,25],[569,17,0]]),
([w0,w1,w3,w27,w2,w4,w5],[[505,3,10],[504,505,43],[504,1100],[505,10,3],[679,0,2],[505,3,18],[504,9,13],[504,14,502],[7,5,6,14,5000],[679,2,0],[8,5,596,1,5000],[504,4],[504,13,9],[679,2,0],[504,13,20],[504,5000,6,500],[679,0,41],[504,508,510],[679,0,2],[5000,8,6,596,1],[679,17,0]]),
([w28,w0,w1,w3,w2,w4,w5],[[504,569],[504,502,22,5000],[504,13],[504,500,24,5000],[683,0,2],[504,510,508,12],[501,3,505,10],[504,4,505,58],[501,10,505,3],[683,0,2],[501,3,570,8,1,505],[504,14,4],[7,5,507,14],[683,2,0],[524,8,5,1,16],[504,4,19],[683,2,0],[504,4,19],[683,0,2],[8,6,570,1],[683,17,0]]),
([w12,w0,w1,w3,w2,w4,w5],[[500],[501,5,507,22,502,5000],[501,5000,4,9,504],[505],[646,0,2],[501,508,1,531,12,516],[501,18,505,10],[501,4,505,10,5000,13],[500,505,49,6,10],[646,0,2],[501,10,531,8,1,505],[9,14,507,5],[5,500,6,14,507],[646,2,0],[524,8,5,1,16],[5000,6,4,500,21],[646,2,0],[12,4,531,1],[646,0,2],[8,6,531,1,500],[646,17,0]]),
([w0,w1,w3,w71,w2,w4,w5],[[502,5,15],[504,4,13],[504,11,505],[507,10,509,7,3,5000],[576,0,2],[507,3,908,8,1,524],[504,502,64],[504,1090],[502,5,16],[576,2,0],[502,5,16],[504,9],[504,4,19],[576,2,0],[504,4,19],[504,5000,27,500],[576,2,0],[504,508,510],[576,0,2],[5000,8,6,908,1,509],[576,17,0]]),
([w49,w0,w1,w3,w2,w4,w5],[[500,646],[500,502,15],[500,504,13,5000],[500,7],[627,500],[500,510,508,8],[501,3,505,23],[501,11,505,3],[500,6,505,59],[627,0,2],[501,3,807,8,1,505],[506,9,509,5,4],[500,5,6],[627,2,0],[524,8,5,1,16],[500,6,21],[627,2,0],[506,4,807,1,12,523],[627,0,2],[500,6,21],[627,17,0]]),
([w9,w0,w1,w3,w2,w4,w5],[[504,505,23,5000],[504,986],[504,4],[504,500,6,5000],[699,28,0],[504,510,508,12],[5,3,502,15],[504,11,9],[6,10,7,3],[699,0,2],[1,3,529,8],[504,9,502,46],[7,5,502,16],[699,2,0],[8,5,529,1,502],[504,20,9],[699,2,0],[504,9,20],[699,0,2],[8,6,529,1],[699,17,0]]),
([w17,w0,w1,w3,w2,w4,w5],[[510],[508,502,22,5000],[508,504,20,5000],[508,500,25,5000],[675,33,0],[510,505],[501,3,505,10],[501,11,505,3],[501,10,505,3],[675,0,2],[510,505,3],[5000,9,14,507,5],[7,5,507,14],[675,2,0],[510,508],[5000,6,4,7,9],[675,2,0],[510,508],[675,0,2],[510,508],[675,17,0]]),
([w29,w0,w1,w3,w2,w4,w5],[[504,505,23],[504,502,22,5000],[510],[504,500,25,5000],[701,33,0],[510,504,12],[5,3,15,10,5000],[504,4,13],[6,10,523,7,5000],[701,0,2],[510,1,8],[504,9,4],[7,5,523,6,5000],[701,2,0],[510,8,1],[504,4,9],[701,2,0],[510,504,4],[701,0,2],[510,8,1],[701,17,0]]),
([w0,w7,w1,w3,w2,w4,w5],[[3,509,505,23,5000],[5,3,502,15,5000],[4,11,13,3,5000],[10,500,7,3,5000],[651,0,2],[1,3,535,8,5000],[500],[5000,4,509,504,19],[502],[651,28,0],[8,508,535,1,509],[5000,9,502,5,4],[500,502,42,7,5],[651,2,0],[8,5,535,1,502],[5000,27,4,500,7],[651,2,0],[5000,12,4,535,1],[651,0,2],[5000,8,7,535,1,500],[651,17,0]]),
([w0,w1,w3,w2,w73,w4,w5],[[502,14,22],[506,4,13,3,507],[500,6,24],[500,18,505],[577,0,2],[507,3,756,8,1,524],[502,14,16],[500,502,42],[500,1131],[577,2,0],[502,14,16],[500,6,21],[500,5000,20,504],[577,2,0],[506,4,756,1,12,523],[500,7],[577,0,2],[500,6,25],[577,0,500],[500,508,8,510],[577,17,0]]),
([w13,w0,w1,w3,w2,w4,w5],[[500,505,10],[500,651],[500,504,4,5000],[500,6],[692,2,0],[500,510,508,5000],[14,3,502,22],[506,4,13,3],[500,10,7],[692,0,2],[1,3,557,8],[506,9,502,16,4],[500,7,502,54],[692,2,0],[8,14,557,1,502],[500,27,7],[692,2,0],[506,4,557,1,12,523],[692,0,2],[500,7,31],[692,17,0]]),
([w0,w20,w1,w3,w2,w4,w5],[[508,505,23,5000],[524,5,3,15,10],[524,11,13,3,5000],[524,10,7,3,5000],[678,0,2],[510,508],[510],[508,504,19,5000],[508,500,25,5000],[678,17,0],[510,502],[5000,9,14,502,5],[7,5,502,14],[678,2,0],[510,502,5],[5000,6,4,7,9],[678,2,0],[510,508],[678,0,2],[510,8,508],[678,17,0]]),
([w36,w0,w1,w3,w2,w4,w5],[[500,505,18],[500,502,29],[500,504,20,5000],[510],[704,17,0],[510,500,8],[5,3,509,15],[506,4,13,3],[500,6,7],[704,0,2],[510,1,12],[506,9,509,5,4],[500,7,6],[704,2,0],[510,508],[500,6,7],[704,2,0],[510,12,1],[704,0,2],[510,500,6],[704,17,0]])]
noncomputable def stopD8 : List StD := [
([w19,w0,w1,w3,w2,w4,w5],[[503,501,10],[503,507,15],[503,13],[503,500,506,5000],[592,503],[503,510,508],[592,714,22,5,612,3],[643,518,9,4,612,11],[501,3,18],[592,0,2],[501,18,3],[846,518,4,9,714,14],[506,7,6],[592,2,0],[526,8,1],[503,9,4],[592,2,0],[503,19,4],[592,0,2],[526,8,1],[592,17,0]]),
([w6,w0,w1,w3,w46,w2,w4,w5],[[564],[939],[501,518,13],[501,518,503],[6,501,24,591],[0,835,28],[1,501,660,12,516],[939,564,32,5,3],[501,3,11],[502,11,1024,3,1101],[6,18,7,3],[2,3,0,11],[1,3,8,18],[507,14,5],[505,14,1055,5,1091],[7,5,6,14],[0,16,2,5],[8,5,1,16],[518,4],[6,13,7,35],[0,13,2,39],[12,13,1,48],[6,7,511,518],[0,835,2],[518,530,521],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w50,w0,w1,w10,w3,w2,w4,w5],[[503],[5,15,539,5000],[610],[4,500,13,1026,1070],[6,504,24,1044,1078],[2,614,0],[1,944,8,903],[5,3,15,40],[503,610,3],[4,503,13],[6,506,24],[2,3,0,37],[1,3,8,50],[503,507,16],[20,14,4,5],[27,5,6,14],[0,15,2,5],[8,5,1,16],[666],[636],[0,614,45],[8,503,904,1,526],[636,666,47,6,4],[0,13,2,4],[12,4,1,20],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w50,w0,w1,w3,w2,w4,w5],[[503],[501,502,507,15],[666,636,13,4,503],[636,666,24,6,501,504],[614,0,2],[501,510,508],[501,40,3],[503,4,636,13],[501,3,24],[614,0,2],[501,50,3],[503,20,636,4],[507,5,14],[614,2,0],[516,8,1],[614,666,21,6,636,4],[614,2,0],[503,4,904,1,12,636],[614,0,2],[516,8,1],[614,17,0]]),
([w88,w0,w1,w3,w2,w4,w5],[[501,23],[501,507,22],[501,504,503,35],[501,5000,24],[645,28,0],[501,510,508],[645,558,15,5,528,3],[501,3,11],[973,511,7,6,528,10],[645,0,2],[501,18,3],[507,14,5],[786,511,6,7,558,5],[645,2,0],[516,8,1],[512,6,511,7],[645,2,0],[516,12,1],[645,0,2],[516,8,1],[645,17,0]]),
([w6,w0,w1,w3,w2,w58,w4,w5],[[716],[719],[4,501,13,506],[501,511,24],[501,511,5000],[0,836,28],[1,501,1139,12,516],[719,716,32,5,3],[4,11,13,3],[501,3,18],[502,18,1043,3,1112],[2,3,0,11],[1,3,8,18],[9,14,4,5],[509,5,14],[505,5,1066,14,1132],[0,16,2,5],[8,5,1,16],[24,4,511],[4,511,518],[0,13,2,4],[12,4,1,19],[511,6],[2,25,0,24],[8,24,1,25],[2,836,0],[8,530,1,521],[1,0,26,17]]),
([w14,w0,w1,w10,w3,w2,w4,w5],[[3,10,610,5000],[503],[539],[20,500,4,1056,1121],[27,504,6,1067,1098],[0,605,2],[1,944,12,903],[16,3,10],[503,575,3],[4,11,13,3],[6,10,24,3],[2,3,0,11],[1,3,8,18],[503,539,16],[20,503,4],[27,506,6],[0,16,2,36],[8,36,1,16],[514],[552],[0,605,45],[8,503,628,1,526],[552,514,47,6,4],[0,13,2,4],[12,4,1,20],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w14,w0,w1,w3,w2,w4,w5],[[513,501,3,575,10,505],[503],[514,552,4,9,503],[552,514,6,7,504],[605,2,0],[513,508,628,12,1],[513,16,539,10,3],[503,4,552,13],[6,10,514,7,575],[605,0,2],[1,3,628,8,575],[503,9,552,4],[509,7,6,16,5000],[605,2,0],[513,36,628,1,8,539],[605,514,7,6,552,4],[605,2,0],[503,4,628,1,12,552],[605,0,2],[523,8,6,1,25],[605,17,0]]),
([w6,w0,w15,w1,w3,w2,w4,w5],[[502],[501,503,505,504],[612],[9,503,507,504],[6,507,579,24,5000],[0,776,28],[1,822,12,1135],[501,3,505,513],[502,612,3],[672,11,9,3],[6,18,7,3],[2,3,0,11],[1,3,8,18],[518],[502],[6,513,511,21],[0,776,2],[8,530,1,521],[502,518,9],[7,513,14,502],[0,776,2],[8,14,1,53],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w9,w6,w0,w1,w3,w2,w4,w5],[[518,505,501],[3,518,505,501],[518,988],[518,4],[7,518,511,6],[0,837,28],[1,518,521,530,12],[502],[720],[9,518,507,5000],[6,507,547,24,591],[0,837,28],[1,721,12,1140],[502,720,3],[722,11,9,3],[6,18,7,3],[2,3,0,11],[1,3,8,18],[9,518,502],[7,5,6,16],[0,16,2,5],[8,5,1,16],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w6,w0,w7,w1,w3,w2,w4,w5],[[502],[501,509,505],[528],[4,506,13,515],[7,509,507,5000],[0,777,28],[1,534,12,1136],[501,3,505,509],[502,528,3],[4,11,13,3],[551,18,7,3],[2,3,0,11],[1,3,8,18],[511],[4,513,518,19,509],[502],[0,777,28],[8,530,1,521],[9,513,5,502],[502,511,7],[0,777,2],[8,5,1,29],[27,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w13,w6,w0,w1,w3,w2,w4,w5],[[511,505,501],[3,511,505,501],[511,1010],[9,511,518,4],[511,6],[0,779,2],[1,511,521,530],[502],[574],[4,506,13,525],[7,511,507],[0,779,28],[1,555,12,1141],[502,574,3],[4,11,13,3],[590,18,7,3],[2,3,0,11],[1,3,8,18],[9,14,4,16],[7,511,502],[0,16,2,14],[8,14,1,16],[27,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w6,w0,w1,w10,w3,w2,w4,w5],[[539],[610],[501,503,5000],[4,503,13,504],[6,512,24,500],[0,832,28],[1,943,12,896],[610,539,32,5,3],[501,11,505,3],[4,11,13,3],[6,18,24,3],[2,3,0,11],[1,3,8,18],[513,5,502,16],[20,14,4,5],[27,5,6,14],[0,16,2,5],[8,5,1,16],[511],[518],[0,832,45],[8,530,1,521],[518,511,47,6,4],[0,13,2,4],[12,4,1,20],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w6,w0,w1,w3,w2,w21,w4,w5],[[638],[745],[9,518,35],[7,511,5000],[501,511,5000],[0,778,28],[1,1228,12,1137],[745,638,32,5,3],[19,11,9,3],[21,18,7,3],[501,511,505],[2,3,0,11],[1,3,8,18],[9,14,19,5],[7,5,21,14],[509,5,502],[0,16,2,5],[8,5,1,16],[518,511,47],[1125,511],[0,9,2,778],[12,9,1,19],[1094,511],[2,7,0,44],[8,7,1,21],[778,0,511,5000],[511,530,521],[1,0,26,17]]),
([w23,w6,w0,w1,w3,w2,w4,w5],[[511,501],[3,511,505,501],[14,511,502,509,5],[511,850],[511,7],[0,748,2],[1,511,521,530,8],[620],[565],[9,503,35,504],[6,511,24],[0,748,28],[1,1234,12,1142],[565,620,32,5,3],[19,11,9,3],[6,18,24,3],[2,3,0,11],[1,3,8,18],[9,14,19,5],[27,5,6,14],[0,16,2,5],[8,5,1,16],[6,511,518,38],[0,9,2,748],[12,9,1,19],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w11,w6,w0,w1,w3,w2,w4,w5],[[518,506,501],[3,518,505,501],[5,518,502,513,14],[511],[518,850],[2,780,0],[1,518,521,530,12],[533],[544],[4,518,13],[7,512,500,5000],[0,780,28],[1,823,12,1143],[544,533,32,5,3],[4,11,13,3],[21,18,7,3],[2,3,0,11],[1,3,8,18],[20,14,4,5],[7,5,21,14],[0,16,2,5],[8,5,1,16],[518,4,511,38],[0,13,2,4],[12,4,1,20],[2,7,0,44],[8,7,1,21],[1,0,26,17]]),
([w6,w0,w1,w55,w3,w2,w4,w5],[[567],[640],[530,516],[4,503,13,504],[6,516,631,24,5000],[0,775,28],[530,12,521],[640,567,32,5,3],[530,505,501],[4,11,13,3],[6,18,7,3],[2,3,0,11],[530,12,521],[530,502,513,16],[9,14,4,5],[7,5,6,14],[0,16,2,5],[530,12,521],[521],[6,530,511,21],[0,775,17],[518],[6,4,7,9],[0,13,2,4],[521,518,4],[2,7,0,6],[530,12,521],[12,0,775,17]]),
([w29,w6,w0,w1,w3,w2,w4,w5],[[518,516,526],[3,518,505,501],[5,518,502,513,53],[521],[6,518,511,25],[0,838,33],[518,1005],[568],[625],[4,518,13],[6,516,713,24,591],[0,838,28],[1,521,530],[625,568,32,5,3],[4,11,13,3],[6,18,7,3],[2,3,0,11],[1,3,8,18],[9,14,4,5],[7,5,6,14],[0,16,2,5],[8,5,1,16],[6,4,7,9],[0,13,2,4],[518,4,521],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w6,w0,w1,w3,w34,w2,w4,w5],[[553],[611],[4,526,13,542],[530,516,556],[6,516,500,512,24],[0,834,28],[8,521,530],[611,553,32,5,3],[4,11,13,3],[530,505,501],[6,18,7,3],[2,3,0,11],[530,8,521],[9,14,4,5],[530,502,513,16],[7,5,6,14],[0,16,2,5],[8,5,521,553],[530,518,19],[6,4,7,9],[0,13,2,4],[530,8,521],[521],[0,834,33],[511],[2,7,0,6],[521,511,6],[8,0,26,17]]),
([w36,w6,w0,w1,w3,w2,w4,w5],[[511,516],[3,511,505,501],[5,511,502,509,29],[4,511,518,20],[521],[0,749,17],[511,1018],[639],[599],[4,526,13,546],[6,511,24],[0,749,28],[1,521,12],[599,639,32,5,3],[4,11,13,3],[6,18,7,3],[2,3,0,11],[1,3,12,18],[9,14,4,5],[7,5,6,14],[0,16,2,5],[530,1,521],[6,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,6],[511,6,521],[1,0,749,17]]),
([w40,w0,w1,w3,w2,w4,w5],[[500],[501,502,507,15],[504,4,9],[500,6,7],[594,0,2],[501,510,508],[501,509,15,507],[504,4,9],[500,6,7],[594,0,2],[501,909,8,516],[504,9,4],[500,7,6],[594,2,0],[516,8,1],[500,6,7],[594,2,0],[504,4,19],[594,0,2],[500,6,21],[594,17,0]]),
([w40,w1,w3,w2,w4,w5],[[501,3,509,15,5,507],[504,4,9],[500,6,7],[594,0,2],[501,3,909,8,1,516],[504,9,4],[500,7,6],[594,2,0],[524,8,5,1,16],[500,6,7],[594,2,0],[504,4,19],[594,0,2],[500,6,21],[594,17,0]]),
([w83,w0,w1,w2,w4,w5],[[504,13,4],[504,4,9],[504,9,4],[726,0,2],[504,19,4],[502,5,15],[505,10,3],[726,0,2],[505,3,18],[502,5,16],[726,2,0],[502,5,16],[726,0,2],[8,6,734,1,509],[726,17,0]]),
([w0,w33,w1,w3,w2,w4,w5],[[509,501,3,505],[509,3,5000],[504,19,9],[500,21,7],[595,0,2],[1,3,561,8,575],[500],[504,9,19],[500,7,21],[595,2,0],[509,508,510],[504,9,19],[500,7,21],[595,2,0],[509,8,561],[500,27,7],[595,2,0],[504,9,19],[595,0,2],[500,7,21],[595,17,0]]),
([w0,w33,w3,w2,w4,w5],[[5,3,509,15,5000],[504,19,9],[500,21,7],[595,0,2],[1,3,561,8,5000],[504,9,19],[500,7,21],[595,2,0],[8,5,561,1,509],[500,27,7],[595,2,0],[504,9,19],[595,0,2],[500,7,21],[595,17,0]]),
([w79,w0,w1,w3,w4,w5],[[500,7,6],[500,6,7],[500,7,6],[727,2,0],[500,25,6],[502,14,15],[505,11,3],[727,0,2],[505,3,23],[502,14,15],[727,2,0],[502,15,16],[727,2,0],[506,4,1155,1,12,523],[727,17,0]]),
([w22,w0,w1,w3,w2,w5],[[615,505],[615,502],[827,0,2],[827,2,0],[827,0,17],[502,5,15],[505,11,10],[505,10,11],[505,10,23],[502,14,5],[502,5,14],[502,5,22],[6,4,509,7],[12,4,578,1],[8,6,578,1,509]]),
([w0,w1,w97,w3,w2,w4],[[502,5,15],[505,3,23],[505,11,3],[505,10,3],[725,0,2],[502,5,22],[502,14,5],[502,5,14],[725,2,0],[508,1,12],[508,1,8],[725,17,0],[5000,6,4,509,7],[725,2,0],[725,0,2]]),
([w11,w0,w1,w26,w3,w2,w4,w5],[[10,571,544,23],[15,571,533,22],[571,533,506],[618],[571,854],[2,788,0],[1,571,664,945,12],[544,533,32],[1110,533],[4,23,13,10],[21,10,7,23],[2,10,0,788],[1,10,8,23],[1076,533],[20,22,4,15],[7,15,21,22],[0,15,2,51],[8,15,1,22],[533,571,506],[533,509,500],[788,0,533],[533,823,905,541],[571,4,618,38],[0,13,2,4],[12,4,1,20],[2,7,0,44],[8,7,1,21],[1,0,26,17]]),
([w17,w0,w1,w3,w2,w21,w4,w5],[[616],[5,671,638,22,5000],[9,538,55],[7,522,671,5000],[671,522,5000],[0,751,33],[745],[5,3,15,10],[19,11,9,3],[21,10,7,3],[501,522,505],[2,3,0,11],[616,745,3],[9,14,19,5],[7,5,21,14],[522,637,507],[0,15,2,5],[671,1,616],[538,522,47],[754,522],[0,9,2,751],[538,9,19],[729,522],[2,7,0,44],[522,7,21],[751,0,522,5000],[522,616,508],[1,0,751,17]]),
([w29,w0,w1,w26,w3,w2,w4,w5],[[10,571,625,23],[15,571,568,22],[571,568,526],[664],[6,571,618,25,5000],[0,789,33],[571,858],[625,568,32],[1111,568],[4,23,13,10],[6,10,7,23],[2,10,0,789],[1,10,8,23],[1077,568],[9,22,4,15],[7,15,6,22],[0,15,2,51],[8,15,1,22],[568,571,526],[568,591,713,523],[789,0,568],[568,664,508],[6,4,7,9],[0,13,2,4],[571,4,664],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w0,w20,w1,w3,w2,w21,w4,w5],[[671,745,23,5000],[5,3,15,10],[19,11,9,3],[21,10,7,3],[516,517,524,587,5000],[2,3,0,11],[671,8,616],[616],[9,527,19],[7,517,21],[671,517,583],[0,791,17],[638],[9,14,19,5],[7,5,21,14],[509,5,502],[0,15,2,5],[616,638,5],[527,517,47],[802,517],[0,9,2,791],[527,9,19],[753,517],[2,7,0,44],[8,7,616,517],[791,0,517,5000],[517,616,508],[8,0,26,17]]),
([w185,w0,w1,w3,w2,w4,w5],[[500],[501,502,507,22],[503,4,761,9],[500,6,24],[690,0,2],[501,510,508],[501,10,18],[503,4,761,9],[500,6,24],[690,0,2],[501,18,10],[503,9,761,4],[500,27,6],[690,2,0],[516,8,1],[500,6,21],[690,2,0],[503,4,1172,1,12,761],[690,0,2],[500,6,25],[690,17,0]]),
([w0,w96,w1,w3,w2,w4,w5],[[509,501,3,505],[509,5,15],[503,19,584,9],[500,6,7],[691,0,2],[1,3,758,8,575],[500],[503,9,584,19],[500,7,6],[691,28,0],[509,508,510],[503,9,584,19],[500,7,6],[691,2,0],[509,5,29],[500,6,7],[691,2,0],[503,9,758,1,12,584],[691,0,2],[500,6,25],[691,17,0]]),
([w23,w18,w0,w1,w3,w2,w4,w5],[[532,565,507],[3,532,565,18],[22,532,502,509,15],[532,855],[532,7],[0,794,2],[1,532,1171,8,747],[620],[565,748],[9,565,504,503],[24,532,6],[0,794,2],[8,565,540,581,1],[565,3,620,56],[19,11,9,3],[6,18,24,3],[2,3,0,11],[1,3,8,18],[9,22,19,15],[27,15,6,22],[0,15,2,51],[8,15,1,22],[6,532,543,38],[0,9,2,794],[12,9,1,19],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w23,w17,w0,w1,w3,w2,w4,w5],[[522,581],[3,522,505,501],[14,522,637,5],[522,851],[522,7],[0,729,2],[1,540,522,508],[540],[5,581,620,22],[9,581,504,503],[6,522,25],[0,729,33],[565],[5,3,15,10],[19,11,9,3],[6,10,24,3],[2,3,0,11],[540,565,3],[9,14,19,5],[27,5,6,14],[0,15,2,5],[581,1,540],[6,522,538,38],[0,9,2,729],[581,1,540],[2,25,0,6],[522,6,25],[1,0,729,17]]),
([w23,w51,w0,w1,w3,w2,w4,w5],[[549,565,516],[3,549,565,10],[14,549,622,5,575],[549,856],[549,7],[0,795,2],[12,540,8],[540],[5,565,620,16],[9,565,504,503],[6,549,57],[0,795,17],[565,979],[5,3,15,10],[19,11,9,3],[6,10,24,3],[2,3,0,11],[565,3,540],[9,14,19,5],[27,5,6,14],[0,15,2,5],[8,5,12,16],[6,549,572,38],[0,9,2,795],[12,9,8,19],[2,25,0,6],[8,6,12,25],[8,0,26,17]]),
([w23,w0,w20,w1,w3,w2,w4,w5],[[3,517,587,10,516],[517,581,583],[14,517,502,509,5],[517,852],[517,7],[0,753,2],[517,540,8],[581,565,23],[5,3,15,10],[19,11,9,3],[6,10,24,3],[2,3,0,11],[581,8,540],[540],[9,581,504,503],[6,517,25],[0,753,17],[620],[9,14,19,5],[27,5,6,14],[0,15,2,5],[540,620,5],[6,517,527,38],[0,9,2,753],[581,8,540],[2,25,0,6],[8,6,540,517],[8,0,26,17]]),
([w178,w0,w1,w3,w2,w4,w5],[[504],[501,502,507,15],[504,4,13],[501,868,506,7],[659,501],[501,510,508],[501,23,11],[504,4,13],[501,11,506,7],[659,0,2],[501,23,11],[504,20,4],[506,7,6],[659,2,0],[516,8,1],[504,4,19],[659,2,0],[504,4,19],[659,0,2],[506,6,21],[659,17,0]]),
([w0,w194,w1,w3,w2,w4,w5],[[505,10,3],[505,3,10],[505,11,3],[505,10,3],[695,0,2],[505,3,18],[507,5,14,22],[507,504,503,9],[505],[695,0,2],[507,510,508],[507,22,5],[509,507,5,22],[695,2,0],[507,5,22],[512,6,532,21],[695,2,0],[524,12,1],[695,0,2],[512,6,1176,1,8,532],[695,17,0]]),
([w11,w18,w0,w1,w3,w2,w4,w5],[[543,544,506],[3,543,544,11],[15,543,502,513,22],[532],[543,855],[2,891,0],[1,543,916,12,747],[533],[544,780],[13,543,4],[7,544,500,512,21],[0,891,2],[8,544,541,582,1],[544,3,533,56],[4,11,13,3],[21,18,7,3],[2,3,0,11],[1,3,8,18],[20,22,4,15],[7,15,21,22],[0,15,2,51],[8,15,1,22],[543,4,532,38],[0,13,2,4],[12,4,1,20],[2,7,0,44],[8,7,1,21],[1,0,26,17]]),
([w11,w12,w0,w1,w3,w2,w4,w5],[[519,505,501],[10,519,505,501],[5,519,932,14,506],[500],[519,1000],[2,801,0],[1,519,1186,12,548],[500],[5,512,533,22],[4,519,506],[544],[2,801,0],[1,582,12,541],[5,18,15,10],[4,519,13],[500,544,10],[2,10,0,34],[1,10,8,18],[20,14,4,5],[512,21,500],[0,15,2,5],[8,5,1,16],[519,4,500],[0,13,2,4],[12,4,1,20],[2,21,0,801],[8,512,21,500],[1,0,26,17]]),
([w9,w18,w0,w1,w3,w2,w4,w5],[[543,520,507],[3,543,520,507],[543,995],[543,4],[7,543,532,6,5000],[0,880,28],[1,543,710,747,12],[502],[520,971],[9,543,520,507],[7,520,547,6,507],[0,880,2],[8,520,812,1,721],[520,3,502],[520,11,3],[6,18,7,3],[2,3,0,11],[1,3,8,18],[9,543,502],[7,15,6,502,513],[0,15,2,51],[8,15,1,812],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w11,w17,w0,w1,w3,w2,w4,w5],[[538,582,506],[3,538,505,501],[5,538,637,14,523],[522],[538,851],[2,754,0],[1,541,538,508],[541],[5,582,533,22],[4,538,20],[7,582,500,512,5000],[0,754,33],[544],[5,3,15,10],[4,11,13,3],[21,10,7,3],[2,3,0,11],[541,544,3],[20,14,4,5],[7,5,21,14],[0,15,2,5],[582,1,541],[538,4,522,38],[0,13,2,4],[538,4,20],[2,7,0,44],[582,1,541],[1,0,754,17]]),
([w11,w51,w0,w1,w3,w2,w4,w5],[[572,544,506],[3,572,544,11],[5,572,622,14,523],[549],[572,856],[2,892,0],[8,541,12],[541],[5,544,533,16],[4,572,61],[7,544,500,512,21],[0,892,17],[544,981],[5,3,15,10],[4,11,13,3],[21,10,7,3],[2,3,0,11],[544,3,541],[20,14,4,5],[7,5,21,14],[0,15,2,5],[8,5,12,16],[572,4,549,38],[0,13,2,4],[12,4,8,20],[2,7,0,44],[8,7,12,21],[8,0,26,17]]),
([w11,w0,w7,w1,w3,w2,w4,w5],[[3,515,624,11,506],[515,502,506],[5,515,502,506],[500],[515,1001],[2,890,0],[1,515,737,12,534],[512,544,23,509],[5,3,15,10],[4,11,13,3],[512,7,500],[2,3,0,11],[1,3,8,18],[500],[4,515,506],[533],[0,890,28],[8,582,1,541],[20,515,4],[500,533,5],[0,15,2,5],[8,5,1,29],[515,4,500],[0,13,2,4],[12,4,1,20],[2,7,0,44],[8,7,1,737],[1,0,26,17]]),
([w13,w18,w0,w1,w3,w2,w4,w5],[[532,554,507],[3,532,554,507],[532,1015],[9,532,543,4,5000],[532,6],[0,797,2],[1,532,710,747,5000],[502],[554,779],[13,554,525,4,506],[7,532,554,507],[0,797,2],[8,554,1175,1,555],[554,3,502],[4,11,13,3],[554,18,3],[2,3,0,11],[1,3,8,18],[9,22,4,502,513],[7,532,502],[0,22,2,797],[8,513,22,502],[27,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w11,w0,w20,w1,w3,w2,w4,w5],[[3,527,587,11,516],[527,582,506],[5,527,502,513,14],[517],[527,852],[2,802,0],[8,541,527,508],[582,544,23,5000],[5,3,15,10],[4,11,13,3],[21,10,7,3],[2,3,0,11],[582,8,541],[541],[4,527,48],[7,582,500,512,21],[0,802,17],[533],[20,14,4,5],[7,5,21,14],[0,15,2,5],[541,533,5],[527,4,517,38],[0,13,2,4],[527,4,20],[2,7,0,44],[8,7,541,517],[8,0,26,17]]),
([w36,w18,w0,w1,w3,w2,w4,w5],[[532,599,507],[3,532,599,18],[15,532,502,509,5000],[4,532,543,20,5000],[710],[0,798,17],[532,1022],[639],[599,749],[13,599,546,4,526],[7,532,6],[0,798,2],[12,710,1],[599,3,639,56],[4,11,13,3],[6,18,7,3],[2,3,0,11],[1,3,12,18],[9,22,4,15],[7,15,6,22],[0,15,2,51],[747,1,710],[6,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,6],[532,6,710],[1,0,798,17]]),
([w148,w0,w1,w3,w2,w4,w5],[[543,714,520,3,501,23],[503],[520,543,4,9,503],[507,7,500],[644,2,0],[507,508,510],[501,3,714,15,23,520],[644,543,9,4,520,11],[501,18,520,3],[644,0,2],[501,3,803,8,1,520],[503,9,543,4],[507,15,506,7],[644,2,0],[507,15,803,8],[503,4,543,9],[644,2,0],[503,4,803,1,12,543],[644,0,2],[523,8,6,1,25],[644,17,0]]),
([w8,w0,w1,w3,w2,w16,w5],[[563],[503,507,15],[588],[503,506,7],[569],[503,560,8,526],[501,23,11],[563,588,43,4,11],[501,11,506,7],[569,563],[501,23,11],[503,4,507,5],[506,7,6],[507,16,5],[526,8,1],[503,19,4],[569,588],[503,19,4],[506,25,6],[526,8,1],[526,1,8]]),
([w0,w1,w3,w2,w16,w5],[[501,11,588,23],[569,563,39,4,588,11],[501,34,588,11],[569,563],[501,11,560,8,1,588],[503,30,563,4],[7,5,506,6,507],[0,16,507,5],[524,8,5,1,16],[503,4,563,19],[569,588],[503,4,560,1,12,563],[5000,2,25,506,6],[523,8,6,1,25],[1,0,560,8]]),
([w8,w12,w1,w3,w2,w4,w5],[[600,10,501,500],[600,18,501,10],[505],[600,10,606,501,49],[673,501,34],[600,10,898,8,1,501],[501,23,11],[600,4,519,501,75,11],[505],[673,0,2],[501,23,11],[600,506,4,507,5],[506,507,5],[673,2,0],[516,8,1],[600,4,606,21,6,519],[673,2,0],[600,4,898,1,12,519],[673,0,2],[506,6,21],[673,17,0]]),
([w9,w8,w0,w1,w2,w4,w5],[[504,507,13],[504,505,4],[504,987],[504,19,4],[676,28,0],[504,19,4],[504],[503,9,931,15,5,507],[503,20,506,7,9],[676,507,30],[503,9,901,8,1,526],[601,11,931,15,5,520],[601,507,11,7],[676,0,2],[601,11,901,8,1,520],[507,5,16],[676,2,0],[507,5,16],[676,0,2],[523,8,6,1,25],[676,17,0]]),
([w8,w0,w7,w1,w3,w2,w4,w5],[[515],[503,506,509,512],[5,506,502,507,15],[528],[27,506,7],[0,774,506],[1,534,8,1144],[501,11,505,23],[5,11,15,23],[528,515,43,4,11],[551,506,507,7],[2,23,0,11],[1,11,8,23],[606],[4,503,19,504],[714],[0,774,28],[8,1224,1,731],[506,4,507,5],[714,606,42,7,5],[0,15,2,5],[8,5,1,29],[27,4,7,19],[0,19,2,4],[12,4,1,19],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w0,w38,w1,w3,w2,w4,w5],[[505,3,10],[505,3,10],[504,505,11],[505,10,3],[656,0,2],[505,3,18],[504],[504,9,13],[513,6,24,500,5000],[656,2,0],[513,508,708,1,8,5000],[504,9,13],[513,7,564,14,5000,6],[656,2,0],[513,14,708,1,8,564],[504,13,9],[656,2,0],[504,13,20],[656,0,2],[8,6,708,1],[656,17,0]]),
([w0,w7,w1,w3,w27,w2,w4,w5],[[528,3,40],[5,3,15,10],[528,515,43],[1103,515],[528,10,3],[2,3,0,37],[1,3,8,18],[537],[13,515,35],[512,515,509],[564],[0,861,28],[8,642,1,596],[9,515,13],[513,515,502],[564,537,42,7,5],[0,15,2,5],[8,5,1,29],[792,515],[27,13,7,9],[0,13,2,39],[12,13,1,20],[515,512,5000,500],[41,861,0],[515,534,1157,535],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w0,w1,w3,w27,w2,w73,w4,w5],[[14,3,22,10],[719,580,43],[879,580],[6,10,24,3],[719,18,3],[2,3,0,37],[1,3,8,18],[9,14,13,16],[564,14,16],[564,537,42],[1133,537],[0,16,2,14],[8,14,1,16],[874,580],[6,13,21,9],[580,20,13],[0,13,2,39],[12,13,1,20],[6,537,24],[580,537],[41,863,0],[580,947,1158,756],[1099,537],[2,25,0,6],[8,6,1,25],[863,0,537],[8,642,1,596],[1,0,26,17]]),
([w13,w0,w1,w3,w27,w2,w4,w5],[[3,537,574,10],[537,1013],[9,537,525,13],[537,525,5000],[537,6],[0,864,2],[1,537,596,642,5000],[14,3,22,10],[574,525,43],[1106,525],[574,10,3],[2,3,0,37],[1,3,8,18],[9,14,13,16],[513,14,525,502],[7,537,564,54],[0,16,2,14],[8,14,1,16],[793,525],[27,13,7,9],[0,13,2,39],[12,13,1,20],[525,537],[41,864,0],[525,555,1159,557],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w0,w20,w1,w3,w27,w2,w4,w5],[[587,3,52],[5,3,15,10],[587,527,43],[1104,527],[6,10,7,3],[2,3,0,37],[587,3,18],[596],[13,527,48],[642,527,583],[6,642,537,25,524],[0,862,17],[564],[9,14,13,5],[513,14,527,502],[7,5,6,14],[0,15,2,5],[596,564,5],[1071,527],[6,13,7,9],[0,13,2,39],[527,13,20],[6,5000,7,517,527],[41,862,0],[527,596,508],[2,7,0,6],[8,6,596,642],[8,0,26,17]]),
([w36,w0,w1,w3,w27,w2,w4,w5],[[3,607,599,18],[5,607,765,29,575],[13,607,546,20],[607,546,5000],[757],[0,790,17],[607,1019],[5,3,15,10],[599,546,43],[1107,546],[6,10,7,3],[2,3,0,37],[1,3,12,18],[9,14,13,5],[14,546,639],[7,5,6,14],[0,15,2,5],[948,1,757],[752,546],[6,13,7,9],[0,13,2,39],[12,13,1,20],[6,607,7],[41,790,0],[546,757,508],[2,7,0,6],[607,6,757],[1,0,790,17]]),
([w0,w1,w3,w47,w2,w4],[[505,3,10],[504,4,13],[505,3,18],[505,10,3],[724,0,2],[504,9,4],[508,1,8],[7,5,6,14,5000],[724,2,0],[504,4,20],[504,4,9],[724,2,0],[508,1,8],[724,17,0],[724,0,2]]),
([w0,w94,w1,w3,w2,w4,w5],[[505,10,11],[505,11,10],[505,11,10],[505,10,11],[687,0,2],[505,10,18],[506,5,502],[503,4,815,519,9],[505],[687,0,2],[506,508,510],[503,9,519,4],[506,5,21],[687,2,0],[523,8,1],[503,4,815,21,9,519],[687,2,0],[503,4,1169,1,12,519],[687,0,2],[506,523,8],[687,17,0]]),
([w172,w0,w1,w3,w2,w4,w5],[[505,3,23],[505],[503,9,518,13],[513,7,506,6,5000],[686,28,0],[513,508,810,12,1,5000],[505,3,23],[505,11,3],[505,18,3],[686,0,2],[505,3,18],[503,9,518,13],[513,5,744,16],[686,2,0],[513,5,810,1,8,744],[503,13,518,9],[686,2,0],[503,13,810,1,12,518],[686,0,2],[523,8,6,1,25],[686,17,0]]),
([w28,w0,w15,w1,w2,w4,w5],[[504,958],[504,5000,13],[504,502,9],[504,9,20],[684,0,2],[504,20,9],[503,4,612,10,672,3],[672,3,668,22,10,612],[672,10,612,3],[684,0,2],[672,3,910,8,1,612],[504],[503,4,506,21,19],[684,2,0],[503,4,910,1,8,526],[507,7,14],[684,2,0],[507,14,22],[684,0,2],[523,8,6,1,25],[684,17,0]]),
([w28,w0,w7,w1,w3,w2,w4,w5],[[515,774],[515,509,512,5000],[5,515,502,507,5000],[515,13],[7,515,500,512,27],[2,792,0],[1,515,1165,12,534],[501,3,505,40],[5,3,15,10],[4,515,528,58],[551,10,7,3],[2,3,0,37],[1,3,8,18],[536],[4,515,19],[668],[0,792,28],[8,613,1,570],[507,515],[668,536,42,7,5],[0,15,2,5],[8,5,1,29],[27,4,7,19],[0,19,2,4],[12,4,1,19],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w13,w28,w0,w1,w3,w2,w4,w5],[[536,525],[3,536,505,501],[536,1014],[19,536,525,4],[536,6],[0,793,2],[1,536,570,613],[525,962],[14,525,502,507,22],[525,13],[7,536,27],[2,793,0],[1,525,1166,12,555],[14,3,22,10],[4,525,574,58],[590,10,7,3],[2,3,0,37],[1,3,8,18],[506,4,525],[7,536,668,54],[0,16,2,14],[8,14,1,16],[27,4,7,19],[0,19,2,4],[12,4,1,19],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w28,w0,w1,w3,w34,w2,w4,w5],[[542,961],[5,542,553,22,524],[542,13],[542,613,556],[6,542,500,512,24],[2,873,0],[8,570,542,508],[5,3,15,10],[4,542,611,58],[613,505,501],[6,10,7,3],[2,3,0,37],[613,8,570],[523,4,542],[613,668,16,523],[7,5,6,14],[0,15,2,5],[8,5,570,613],[542,4,19],[6,4,7,19],[0,19,2,4],[542,4,19],[570],[0,873,33],[536],[2,7,0,6],[570,536,6],[8,0,26,17]]),
([w36,w28,w0,w1,w3,w2,w4,w5],[[536,546],[3,536,505,501],[5,536,668,29,524],[4,536,546,61],[570],[0,752,17],[536,1020],[546,963],[5,546,639,22,524],[546,13],[6,536,24],[2,752,0],[1,570,12],[5,3,15,10],[4,546,599,58],[6,10,7,3],[2,3,0,37],[1,3,12,18],[506,4,546],[7,5,6,14],[0,15,2,5],[613,1,570],[6,4,7,19],[0,19,2,4],[12,4,1,19],[2,7,0,6],[536,6,570],[1,0,752,17]]),
([w61,w0,w1,w3,w2,w4,w5],[[506,501,10,505],[598,738,533,5,506],[533,738,598,4,503,9],[503],[626,0,2],[506,508,510],[5,3,533,15,5000],[503,4,598,13],[506,21,5000,10],[626,0,2],[523,1,8],[626,598,4,9,533,14],[506,5,21],[626,2,0],[523,8,1],[503,4,738,21,9,598],[626,2,0],[503,4,1150,1,12,598],[626,0,2],[506,523,8],[626,17,0]]),
([w12,w0,w1,w3,w227,w2,w4,w5],[[537],[5,501,507,22],[501,519,9],[501,519,503],[937],[2,783,0],[1,501,1146,12,516],[5,18,15,10],[501,10,519,9],[500,519,1102],[937,537,49,6,10],[2,10,0,34],[1,10,8,18],[9,14,35,5],[507,14,5],[507,5,14],[0,15,2,5],[8,5,1,16],[519,4],[6,512,21,9],[0,9,2,783],[12,9,1,55],[6,505,21,1060,1095],[41,783,0],[519,548,531],[2,21,0,6],[8,6,1,21],[1,0,26,17]]),
([w86,w0,w15,w1,w3,w2,w4,w5],[[503],[766],[14,504,22,1035,1075],[717,9,1025,826,1069,502],[6,506,7],[2,604,0],[1,746,8,1149],[503,766,10],[14,507,10,22],[503,9,826,10],[6,10,7,40],[2,10,0,604],[1,10,8,52],[635],[717],[6,503,506,21],[0,604,2],[8,503,902,1,526],[717,635,64,9,14],[7,506,6],[0,22,2,14],[8,14,1,22],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w86,w0,w1,w3,w2,w4,w5],[[503],[635,717,22,5,501,504],[717,635,9,4,503],[501,500,5000,7],[604,0,2],[501,510,508],[501,10,507,22],[503,4,635,9],[501,40,10],[604,0,2],[501,52,10],[604,635,4,9,717,14],[507,5,14],[604,2,0],[516,8,1],[503,4,635,9],[604,2,0],[503,4,902,1,12,635],[604,0,2],[516,8,1],[604,17,0]]),
([w12,w0,w15,w1,w3,w2,w4,w5],[[579],[501,503,507,506],[14,507,22],[20,503,9,504],[612],[2,840,0],[1,822,12,1145],[501,18,505,10],[14,18,22,10],[672,600,506,9,10],[612,579,49,6,10],[2,10,0,34],[1,10,8,18],[519],[558],[6,506,21],[0,840,2],[8,548,1,531],[558,519,64,9,14],[507,506],[0,22,2,14],[8,14,1,22],[6,20,21,9],[0,9,2,30],[12,9,1,20],[2,21,0,6],[8,6,1,21],[1,0,26,17]]),
([w9,w12,w0,w1,w3,w2,w4,w5],[[519,507],[10,519,505,501],[519,989],[519,4],[21,519,500,512,6],[0,841,28],[1,519,531,548,12],[547],[5,507,502],[20,519,9],[720],[2,841,0],[1,721,12,1147],[5,18,15,10],[722,519,507,9],[720,547,49,6,10],[2,10,0,34],[1,10,8,18],[9,519,558,46],[507,5,16],[0,15,2,5],[8,5,1,16],[6,20,21,9],[0,9,2,30],[12,9,1,20],[2,21,0,6],[8,6,1,21],[1,0,26,17]]),
([w12,w0,w7,w1,w3,w2,w4,w5],[[500],[501,509,505],[5,509,507,5000],[4,506,9,515],[528],[2,593,0],[1,534,12,732],[501,10,505,509],[5,18,15,10],[4,506,13,10],[500,528,10],[2,10,0,34],[1,10,8,18],[500],[4,506,19,519],[558],[0,593,28],[8,548,1,531],[9,506,4,5],[500,558,5],[0,15,2,5],[8,5,1,29],[512,500],[0,13,2,4],[12,4,1,19],[2,593,0],[8,512,732,1,500],[1,0,26,17]]),
([w12,w0,w7,w1,w3,w4,w5],[[500],[551,7,509,505,6,528],[551,7,558,507,73,5],[551,27,507,7],[593,0,2],[551,7,732,12,1,953],[551,10,528,509,49,6],[551,18,558,15,5,528],[551,507,10,5000,13],[593,0,2],[551,10,732,8,1,528],[500],[512,6,509,21],[593,28,0],[512,6,732,1,8,509],[507,9,5],[593,2,0],[507,5,29],[593,2,0],[524,12,1],[593,17,0]]),
([w13,w12,w0,w1,w3,w4,w5],[[500,507,24],[500,505,6],[500,1011],[500,21,6],[647,2,0],[500,21,6],[500],[590,7,558,22,14,507],[590,27,507,7],[647,0,2],[590,7,804,12,1,1243],[590,18,558,22,10,574],[590,506,4,574,10,13],[647,0,2],[590,10,804,8,1,574],[506,9,558,16,507],[647,2,0],[507,14,16],[647,2,0],[506,4,804,1,12,523],[647,17,0]]),
([w12,w0,w1,w55,w3,w2,w4,w5],[[631],[5,516,567,22,524],[548,516,5000],[4,503,9,504],[640],[2,781,0],[548,12,531],[5,18,15,10],[548,505,501],[4,600,13,10],[640,631,49,6,10],[2,10,0,34],[548,12,531],[548,558,16,524],[9,14,4,5],[524,5,14],[0,15,2,5],[548,12,531],[531],[6,548,500,506,21],[0,781,17],[519],[6,4,21,9],[0,13,2,4],[531,519,4],[2,21,0,6],[548,12,531],[12,0,781,17]]),
([w29,w12,w0,w1,w3,w2,w4,w5],[[519,516,526],[10,519,505,501],[5,519,558,22,523],[531],[6,519,500,512,57],[0,843,33],[519,1006],[713],[5,516,568,22,524],[4,519,9],[625],[2,843,0],[1,531,548],[5,18,15,10],[4,519,13],[625,713,49,6,10],[2,10,0,34],[1,10,8,18],[9,14,4,5],[524,5,14],[0,15,2,5],[8,5,1,16],[6,4,21,9],[0,13,2,4],[519,4,531],[2,21,0,6],[8,6,1,21],[1,0,26,17]]),
([w12,w0,w1,w3,w34,w2,w4,w5],[[500],[5,516,553,22,524],[4,526,9,542],[531,505,1179],[611],[2,782,0],[8,531,548],[5,18,15,10],[4,506,13,10],[531,505,548,501],[500,611,10],[2,10,0,34],[548,8,531],[9,14,4,5],[548,558,16,556],[512,6,500],[0,15,2,5],[8,5,531,548],[548,519,19,556],[6,4,500,512],[0,13,2,4],[548,8,531],[531],[0,782,33],[500],[2,782,0],[531,500],[8,0,26,17]]),
([w181,w0,w1,w3,w2,w4,w5],[[504],[502,5,15],[504,4,13],[501,500,5000,7],[681,28,0],[501,510,508],[502,5,15],[504,4,13],[501,11,5000,7],[681,0,2],[501,60,11],[504,502,14],[502,5,14],[681,2,0],[502,5,16],[504,4,19],[681,2,0],[504,4,19],[681,0,2],[516,8,1],[681,17,0]]),
([w9,w0,w1,w3,w2,w106,w4,w5],[[3,585,520,23],[585,993],[585,4],[7,514,24],[585,514,5000],[0,870,28],[1,585,709,769,12],[5,3,15,23],[520,11,3],[520,514,49],[1114,514],[2,3,0,11],[1,3,8,23],[9,585,716,46],[7,5,24,16],[509,5,15],[0,15,2,5],[8,5,1,16],[24,20,7,9],[585,514],[0,9,2,30],[12,9,1,20],[1084,514],[2,7,0,24],[8,7,1,25],[2,870,0],[514,721,1161,809],[1,0,26,17]]),
([w0,w209,w1,w3,w2,w4,w5],[[505,3,23],[505,3,23],[505,11,3],[500,505,18],[680,0,2],[505,3,18],[500],[506,4,509,504],[500,7,24],[680,28,0],[509,508,510],[506,9,716,5,509],[500,7,24],[680,2,0],[509,5,29],[500,24,7],[680,2,0],[506,4,1160,1,12,523],[680,0,2],[500,7,25],[680,17,0]]),
([w0,w1,w3,w230,w2,w4],[[502,5,15],[504,4,13],[508,8,1],[507,10,509,7,3,5000],[728,0,2],[504,9,4],[502,5,16],[502,5,14],[728,2,0],[504,4,19],[504,4,9],[728,2,0],[508,1,8],[728,17,0],[728,0,2]]),
([w0,w20,w1,w3,w2,w106,w4,w5],[[587,3,23],[5,3,15,23],[4,11,13,3],[587,517,49],[1113,517],[2,3,0,11],[587,3,23],[709],[4,769,585,19,506],[7,517,25],[769,517,583],[0,869,17],[716],[9,14,4,5],[7,5,24,14],[509,5,15],[0,15,2,5],[709,716,5],[24,4,7,9],[526,4,517,527],[0,13,2,4],[769,8,709],[1079,517],[2,7,0,24],[8,7,709,517],[2,869,0],[517,709,508],[8,0,26,17]]),
([w0,w208,w1,w3,w2,w4,w5],[[501,3,621,23,624],[501,3,621,15,23,624],[501,11,624,3],[500,6,7],[685,0,2],[501,3,808,8,1,624],[500],[506,13,509,504],[500,7,6],[685,2,0],[509,508,510],[506,9,621,15,509],[500,7,6],[685,2,0],[509,15,808,8],[500,6,7],[685,2,0],[506,4,808,1,12,523],[685,0,2],[500,6,21],[685,17,0]]),
([w168,w0,w1,w3,w2,w4,w5],[[502],[502,5,22],[503,4,760,13],[501,500,5000,24],[688,0,2],[501,510,508],[502,5,22],[503,4,760,13],[501,3,18],[688,0,2],[501,18,3],[502,14,5],[502,5,14],[688,2,0],[502,5,16],[503,4,760,19],[688,2,0],[503,4,1170,1,12,760],[688,0,2],[516,8,1],[688,17,0]]),
([w0,w1,w3,w2,w74,w5],[[501,3,768,23],[501,11,768,3],[500,6,24],[627,501,11],[501,3,735,8,1,768],[506,9,509,5,4],[500,27,6],[602,0,509,5,957,2],[524,8,5,1,16],[500,6,21],[602,0,2,4,506],[506,4,735,1,12,523],[627,500],[500,6,21],[602,0,735,8,1,956]]),
([w49,w9,w0,w1,w3,w2,w4,w5],[[547,619],[547,842],[5,547,502,509,15],[9,547,619,20],[547,7],[0,877,547],[1,547,1167,8,721],[3,619,505,501],[619,848],[619,4],[21,547,6],[0,877,28],[1,619,807,1230,12],[5,3,15,23],[722,11,9,3],[6,547,720,59],[2,3,0,11],[1,3,8,23],[9,619,621,46],[509,5,6,16],[0,15,2,5],[8,5,1,16],[6,20,21,9],[0,9,2,30],[12,9,1,20],[2,21,0,6],[8,6,1,21],[1,0,26,17]]),
([w49,w0,w7,w1,w3,w4,w5],[[500,593],[500,509,24],[500,502,7],[500,7,27],[657,500,27],[500,31,7],[551,3,528,23],[551,3,621,15,5,528],[551,11,528,3],[657,0,2],[551,3,913,8,1,528],[500],[506,4,509,21],[657,28,0],[509,6,21],[506,9,621,5,509],[657,2,0],[509,5,29],[657,2,0],[506,4,913,1,12,523],[657,17,0]]),
([w93,w0,w1,w3,w2,w4,w5],[[505,11,10],[503,502,5],[505],[503,1059,506,7],[696,2,0],[503,510,508],[505,11,10],[505,11,10],[505,10,11],[696,0,2],[505,10,18],[503,19,5],[506,7,6],[696,2,0],[526,8,1],[503,19,506,7],[696,2,0],[503,19,526,1],[696,0,2],[526,8,1],[696,17,0]]),
([w25,w0,w1,w3,w2,w4,w5],[[505,3,10],[505],[513,503,9,4,504,5000],[507,511,7,5000,24],[658,2,0],[513,508,665,12,1,5000],[505,3,10],[505,11,3],[505,10,3],[658,0,2],[505,3,18],[513,14,669,16],[509,7,24,14,5000],[658,2,0],[513,14,665,1,8,669],[5000,24,4,511,7],[658,2,0],[12,4,665,1],[658,0,2],[8,7,665,1,511],[658,17,0]]),
([w9,w64,w0,w1,w3,w2,w4,w5],[[550,520],[10,550,520,5000],[550,996],[550,4],[7,550,500,512,24],[0,887,28],[1,550,1185,12,1232],[514],[5,520,502,513,16],[9,550,520],[520,842],[0,887,41],[8,520,529,545,1],[5,18,15,10],[520,550],[520,10,514,59],[2,10,0,34],[1,10,8,18],[9,550,669,46],[7,5,24,16],[0,15,2,5],[8,5,1,16],[24,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,24],[8,7,1,25],[1,0,26,17]]),
([w9,w17,w0,w1,w3,w2,w4,w5],[[538,545],[3,538,505,501],[538,990],[538,4],[7,538,522,6,5000],[0,799,28],[1,529,538,508],[529],[5,545,502,507],[9,538,20],[6,545,514,25,591],[0,799,33],[520],[5,3,15,10],[601,11,9,3],[6,10,7,3],[2,3,0,11],[529,520,3],[9,538,637,46],[7,5,6,16],[0,15,2,5],[545,1,529],[6,20,7,9],[0,9,2,30],[538,9,20],[2,7,0,6],[545,1,529],[1,0,799,17]]),
([w9,w51,w0,w1,w3,w2,w4,w5],[[572,520,516],[3,572,520,516],[572,998],[572,4],[7,572,549,6,5000],[0,888,28],[8,529,12],[529],[5,520,502,513,16],[9,572,520,524],[6,520,514,21,524],[0,888,17],[520,980],[5,3,15,10],[520,11,3],[6,10,7,3],[2,3,0,11],[520,3,529],[9,572,622,46],[7,5,6,16],[0,15,2,5],[8,5,12,16],[6,20,7,9],[0,9,2,30],[12,9,8,20],[2,7,0,6],[8,6,12,25],[8,0,26,17]]),
([w9,w0,w7,w1,w3,w2,w4,w5],[[3,515,624,23,507],[515,500,506],[515,847],[515,4],[7,515,500,509,5000],[0,883,28],[1,515,1182,12,534],[507,3,520,23],[5,3,15,10],[507,11,9,3],[507,10,7,3],[2,3,0,11],[1,3,8,18],[514],[9,515,509],[502],[0,883,28],[8,545,1,529],[9,515,502],[502,514,7],[0,15,2,5],[8,5,1,29],[27,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w13,w9,w0,w1,w3,w2,w4,w5],[[514,525],[3,514,520,10,507],[514,1017],[9,514,525],[514,6],[0,886,2],[1,514,529,545],[3,525,554,23,507],[525,994],[525,4],[7,514,525],[0,886,28],[1,525,1183,12,555],[16,3,502,513],[506,9,525],[507,10,7,3],[2,3,0,11],[1,3,8,18],[9,525,502],[7,514,502],[0,16,2,36],[8,36,1,16],[27,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w9,w0,w20,w1,w3,w2,w4,w5],[[3,527,587,23,516],[529,527,899],[527,991],[527,4],[7,527,517,6,5000],[0,884,28],[8,529,527,508],[545,520,23,583],[5,3,15,10],[507,11,9,3],[6,10,7,3],[2,3,0,11],[545,8,529],[529],[9,527,545,583],[6,545,514,25,583],[0,884,17],[502],[9,527,502],[7,5,6,36],[0,15,2,5],[529,502],[6,20,7,9],[0,9,2,30],[527,9,20],[2,7,0,6],[8,6,529,545],[8,0,26,17]]),
([w9,w0,w1,w3,w34,w2,w4,w5],[[3,542,611,23,516],[542,992],[542,4],[542,545,556],[7,542,500,512,6],[0,885,28],[8,529,542,508],[5,3,15,10],[523,9,542],[545,520,23,507],[6,10,7,3],[2,3,0,11],[545,8,529],[9,542,553,46],[545,502,513,16],[7,5,6,16],[0,15,2,5],[8,5,529,553],[542,9,55],[6,20,7,9],[0,9,2,30],[542,9,20],[529],[0,885,33],[514],[2,7,0,6],[529,514,6],[8,0,26,17]]),
([w36,w9,w0,w1,w3,w2,w4,w5],[[514,546],[3,514,520,18,507],[5,514,502,509,29],[9,514,546,20],[529],[0,800,17],[514,1023],[3,546,599,23,516],[546,999],[546,4],[7,514,6],[0,800,28],[1,529,12],[5,3,15,10],[506,9,546],[6,10,7,3],[2,3,0,11],[1,3,12,18],[9,546,639,46],[7,5,6,16],[0,15,2,5],[545,1,529],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[514,6,529],[1,0,800,17]]),
([w39,w0,w1,w3,w2,w4,w5],[[506,501,10,505],[506,5,502],[541,631],[508],[650,0,2],[541,8,12],[5,3,15,10,5000],[503,4,930,13],[506,21,5000,10],[650,0,2],[541,508],[503,9,930,4],[506,5,21],[650,2,0],[541,8,12],[503,4,631,21,9,541],[650,2,0],[650,541,8],[650,0,2],[541,8,12],[650,17,0]]),
([w119,w0,w1,w3,w2,w4,w5],[[508],[501,502,507,15],[711,763,13],[501,500,5000,7],[648,0,2],[711,1,12],[501,52,18],[503,4,763,13],[501,50,18],[648,0,2],[711,1,12],[503,9,763,4],[507,5,14],[648,2,0],[711,508],[503,4,763,9],[648,2,0],[648,711,1],[648,0,2],[711,508],[648,17,0]]),
([w60,w0,w1,w3,w2,w4,w5],[[513,501,3,828,505,10],[508],[529,764,4],[513,7,506,6,828,5000],[649,2,0],[529,8,12],[513,16,567,10,3],[503,4,764,13],[524,10,506,7,3,575],[649,0,2],[529,508],[503,9,764,4],[513,29,567,16],[649,2,0],[529,8,12],[503,4,764,9],[649,2,0],[649,529,8],[649,0,2],[529,8,12],[649,17,0]]),
([w17,w0,w7,w1,w3,w2,w4,w5],[[535],[534,509,512,5000],[5,534,502,507,5000],[4,534,515,20,506],[7,534,500,512,31],[0,784,33],[528],[501,3,505,40],[5,3,15,10],[4,11,13,3],[551,10,7,3],[2,3,0,11],[535,528,3],[522],[4,526,19,538],[637],[0,784,28],[534,1,535],[9,523,4,5],[637,522,42,7,5],[0,15,2,5],[534,1,535],[27,4,7,9],[0,13,2,4],[534,1,535],[2,7,0,27],[534,1,535],[1,0,784,17]]),
([w13,w17,w0,w1,w3,w2,w4,w5],[[522,555],[3,522,505,501],[522,1012],[9,522,538,4,526],[522,6],[0,750,2],[1,557,522,508],[557],[14,555,502,507,22],[4,555,525,20,506],[7,522,31],[0,750,33],[574],[14,3,22,10],[4,11,13,3],[590,10,7,3],[2,3,0,11],[557,574,3],[9,14,4,16],[7,522,637,54],[0,16,2,14],[555,1,557],[27,4,7,9],[0,13,2,4],[555,1,557],[2,7,0,27],[522,7,31],[1,0,750,17]]),
([w177,w0,w1,w3,w2,w4,w5],[[504],[501,502,507,15],[662,504,13],[501,500,523,7],[702,0,2],[662,1,8],[501,23,60],[662,504,13],[501,23,523,7],[702,0,2],[662,1,8],[504,9,4],[507,5,14],[702,2,0],[662,8,1],[504,4,9],[702,2,0],[662,504,4],[702,0,2],[662,8,1],[702,17,0]]),
([w184,w0,w1,w3,w2,w4,w5],[[531,549],[516,502,524,14],[516,504,503,9],[505],[698,0,2],[531,8,12],[505,3,10],[505,11,3],[531,549,505,3],[698,0,2],[531,505,3],[523,9,524,5],[512,524,5,14],[698,2,0],[531,8,12],[512,57,549,21],[698,2,0],[531,12,8],[698,0,2],[531,8,12],[698,17,0]]),
([w52,w0,w1,w3,w2,w4,w5],[[521,622],[505],[516,504,503,4],[516,500,5000,6],[697,2,0],[521,8,12],[521,622,505,10],[505,11,3],[505,10,3],[697,0,2],[521,505,3],[513,53,622,16],[513,29,622,16],[697,2,0],[521,8,12],[5000,6,4,7,9],[697,2,0],[521,12,8],[697,0,2],[521,8,12],[697,17,0]]),
([w29,w0,w7,w1,w3,w2,w4,w5],[[3,515,624,23,507],[515,509,512,526],[5,515,502,513,523],[535],[7,515,500,512,31],[0,893,33],[515,1007],[516,3,625,23],[5,3,15,10],[4,11,13,3],[524,10,7,3],[2,3,0,11],[1,3,8,18],[713],[4,515,35],[568],[0,893,28],[8,535,1],[9,515,4],[568,713,42,7,5],[0,15,2,5],[8,5,1,29],[27,4,7,9],[0,13,2,4],[515,4,535],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w13,w51,w0,w1,w3,w2,w4,w5],[[549,554,516],[3,549,554,10],[549,1016],[9,549,572,4,526],[549,6],[0,881,2],[8,617,549,508],[617],[14,554,502,513,16],[4,554,525,19,506],[7,549,554,524],[0,881,17],[554,750],[14,3,22,10],[4,11,13,3],[554,10,3],[2,3,0,11],[554,3,617],[9,14,4,16],[7,549,622,54],[0,16,2,14],[8,14,12,16],[27,4,7,9],[0,13,2,4],[12,4,8,19],[2,7,0,27],[8,7,12,31],[8,0,26,17]]),
([w88,w0,w7,w1,w3,w2,w4,w5],[[509],[528],[507,5000],[4,506,35,515],[507,509,5000],[0,786,28],[1,534,12,535],[528,509,3],[5,3,15,10],[4,11,13,3],[551,10,7,3],[2,3,0,11],[1,3,8,18],[511],[4,512,509],[558],[0,786,28],[8,512,1148,1,509],[9,513,5,509],[558,511,42,7,5],[0,15,2,5],[8,5,1,29],[27,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w140,w0,w1,w3,w2,w4,w5],[[501,3],[597,621,15,5,501,500],[501,504,503,13],[621,597,7,6,501,502],[652,0,2],[501,510,508],[501,23,509,15],[501,40,23],[501,23,509,7],[652,0,2],[501,23,40],[509,14,5],[652,597,6,7,621,5],[652,2,0],[509,5,16],[509,6,7],[652,2,0],[516,12,1],[652,0,2],[509,6,21],[652,17,0]]),
([w124,w0,w7,w1,w3,w2,w4,w5],[[3,584,624,23,507],[584,506],[584,506],[584,19],[584,509,5000],[0,860,28],[1,584,629,942,12],[512,509],[5,3,15,10],[4,11,13,3],[512,7,509],[2,3,0,11],[1,3,8,18],[514],[4,584,509],[533],[0,860,28],[8,512,1152,1,509],[9,584,4],[533,514,42,7,5],[0,15,2,5],[8,5,1,29],[27,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w0,w204,w7,w1,w3,w2,w4,w5],[[534,528,23,507],[512,509],[5,3,15,10],[4,11,13,3],[512,7,509],[2,3,0,11],[534,8,535],[535],[534,556],[4,534,515,19,506],[534,583],[0,859,81],[534,1],[517],[4,512,509],[553],[0,859,28],[535,534],[9,513,5,509],[553,517,42,7,5],[0,15,2,5],[8,5,535,553],[27,4,7,9],[0,13,2,4],[534,8,535],[2,7,0,27],[8,7,535,517],[8,0,26,17]]),
([w0,w7,w20,w1,w3,w2,w4,w5],[[516,3,587,23],[534,528,23,583],[5,3,15,10],[4,11,13,3],[507,10,7,3],[2,3,0,11],[534,8,535],[535,500,557],[517],[4,526,19,527],[502],[0,787,28],[8,535,534],[535],[4,534,515,19,506],[7,535,534,500,583],[0,787,17],[502],[9,513,5,502],[502,517,7],[0,15,2,5],[535,502],[27,4,7,9],[0,13,2,4],[534,8,535],[2,7,0,27],[8,7,535,517],[8,0,26,17]]),
([w187,w0,w1,w3,w2,w4,w5],[[500],[502,5,22],[501,504,503,13],[500,6,24],[682,0,2],[501,510,508],[502,5,22],[501,18,506,13],[500,6,24],[682,0,2],[501,18,516,8],[502,14,5],[500,502,5],[682,2,0],[502,5,16],[500,6,21],[682,2,0],[506,4,1162,1,12,516],[682,0,2],[500,6,25],[682,17,0]]),
([w48,w0,w1,w3,w2,w5],[[507,11,602,0,5000,3],[577,502],[506,4,602,2,13],[577,500],[956,8,0,1,17],[502,5,22],[506,4,13,3,507],[500,6,24],[507,3,907,8,1,524],[502,14,5],[500,27,6],[502,5,16],[500,6,21],[506,4,907,1,12,523],[500,6,25]]),
([w186,w0,w1,w3,w2,w4,w5],[[500],[501,615,507,22],[501,504,503,9],[500,6,7],[693,0,2],[501,510,508],[501,10,507,22],[501,10,506,13],[500,6,7],[693,0,2],[501,52,10],[506,9,932,5,507],[500,7,6],[693,2,0],[516,8,1],[500,6,7],[693,2,0],[506,4,1168,1,12,516],[693,0,2],[500,6,21],[693,17,0]]),
([w90,w0,w1,w3,w2,w4,w5],[[502],[502,5,15],[501,504,503,13],[501,868,5000,24],[694,28,0],[501,510,508],[502,5,15],[501,3,11],[501,3,5000,24],[694,0,2],[501,50,3],[502,14,5],[502,5,14],[694,2,0],[502,5,16],[5000,6,4,1187,21],[694,2,0],[516,12,1],[694,0,2],[516,8,1],[694,17,0]]),
([w0,w1,w67,w3,w2,w4],[[502,5,15],[508,8,1],[507,11,13,3,5000],[507,10,517,7,3,5000],[730,0,2],[502,5,29],[502,14,5],[502,5,14],[730,2,0],[508,1,12],[508,1,8],[730,17,0],[5000,6,4,517,7],[730,2,0],[730,0,2]]),
([w13,w0,w20,w1,w3,w2,w4,w5],[[3,517,587,10,516],[557,517,535],[517,787],[9,517,527,4,526],[517,6],[0,796,2],[8,557,517,508],[555,574,23,583],[14,3,502,513],[4,11,13,3],[507,10,7,3],[2,3,0,11],[555,8,557],[557],[4,555,525,19,506],[7,517,555,583],[0,796,17],[502],[9,14,4,36],[7,517,502],[0,796,2],[557,502],[27,4,7,9],[0,13,2,4],[555,8,557],[2,7,0,27],[8,7,557,517],[8,0,26,17]]),
([w43,w0,w1,w3,w2,w4,w5],[[503,505,501,3],[503,502,5],[508],[540,922,7],[653,2,0],[540,12,8],[5,3,15,10,5000],[503,55,19],[556,6,7],[653,0,2],[540,508],[503,19,55],[556,7,6],[653,2,0],[540,8,12],[503,19,556,7],[653,2,0],[540,12,8],[653,0,2],[653,540,12],[653,17,0]]),
([w113,w0,w1,w3,w2,w4,w5],[[508],[501,502,507,15],[501,504,503,13],[712,1193,7],[654,0,2],[712,1,8],[501,23,50],[501,50,23],[501,23,556,7],[654,0,2],[712,1,8],[507,14,5],[556,7,6],[654,2,0],[712,8,1],[556,6,7],[654,2,0],[712,508],[654,0,2],[654,712,1],[654,17,0]]),
([w114,w0,w1,w3,w2,w4,w5],[[556,505,501,10],[508],[556,504,503,4],[617,924,6],[655,2,0],[617,8,508],[513,16,553,22],[523,13,4],[556,6,7],[655,0,2],[617,508],[513,22,553,16],[556,7,6],[655,2,0],[617,8,553,68],[556,6,7],[655,2,0],[617,508],[655,0,2],[655,617,924,6],[655,17,0]]),
([w183,w0,w1,w3,w2,w4,w5],[[500],[501,502,507,15],[501,504,503,13],[663,500,7],[705,0,2],[663,1,12],[501,52,18],[501,18,506,13],[663,500,7],[705,0,2],[663,1,12],[506,9,509,5,507],[500,7,6],[705,2,0],[663,508],[500,6,7],[705,2,0],[663,12,1],[705,0,2],[663,500,6],[705,17,0]]),
([w0,w205,w1,w3,w2,w4,w5],[[509,501,3,505],[509,29,5000,3],[506,4,575,3,524,11],[500,6,7],[706,0,2],[629,1,8],[500],[506,9,509,504],[629,500,6],[706,2,0],[629,8,1],[506,9,639,29,509],[629,500,6],[706,2,0],[629,8,1],[500,6,7],[706,2,0],[629,12,1],[706,0,2],[629,8,1],[706,17,0]]),
([w89,w0,w1,w3,w2,w4,w5],[[502],[661,502,15],[501,504,503,13],[501,500,5000,7],[703,0,2],[661,1,12],[661,502,15],[501,18,60],[501,50,18],[703,0,2],[661,1,12],[502,14,5],[502,5,14],[703,2,0],[661,502,5],[5000,6,4,509,7],[703,2,0],[661,12,1],[703,0,2],[661,508],[703,17,0]])]
noncomputable def stopD7 : List StD := [
([w149,w0,w3,w2,w4,w5],[[501,10,3],[503,4,9],[506,7,6],[677,2,0],[526,8,1],[503,13,4],[501,3,10],[677,0,2],[501,18,3],[677,1188,7,6,1200,4],[677,2,0],[503,19,4],[677,0,2],[526,8,1],[677,17,0]]),
([w0,w1,w3,w2,w59,w5],[[592,609,22,5,935,3],[643,925,9,4,935,11],[501,3,18],[592,501],[501,18,3],[846,925,4,9,609,14],[506,7,6],[592,507,5],[526,8,1],[503,9,4],[592,503],[503,19,4],[506,7,6],[526,8,1],[526,1,26]]),
([w0,w1,w3,w46,w2,w58,w4,w5],[[5,32,3],[11,3],[11,3],[18,3],[18,3],[3,11],[3,8,1],[14,5],[14,5],[5,14],[5,14],[0,5,2],[5,1,8],[4],[13,35],[5000,13,504],[13,2,0],[13,1,12],[5000,24,500],[500,504],[0,2],[772,1,556],[6],[2,0],[8,1],[2,0],[8,1],[0,17]]),
([w6,w0,w1,w3,w69,w2,w4,w5],[[10],[15],[4,13],[511,503],[6,5000,512],[0,28],[1,12],[32,5,3],[4,3,11],[11,3],[6,3,18],[3,11],[3,8,1],[14,5],[5,16],[5,6,14],[0,5,2],[5,1,8],[4,35],[4,35],[13,4],[4,1,12],[7],[0,28],[8,1],[2,6,0],[6,1,8],[0,17]]),
([w6,w0,w1,w3,w218,w2,w4],[[715],[940],[4,518,13],[1,530,12],[6,951,772,24,591],[0,968,28],[940,715,32,5,3],[4,11,13,3],[1,3,8,18],[6,18,7,3],[2,3,0,11],[9,14,4,5],[8,5,1,16],[7,5,6,14],[0,16,2,5],[12,4,1,48],[6,4,7,9],[0,13,2,4],[6,8,25,1],[0,1,17,26],[2,7,0,6]]),
([w117,w0,w1,w10,w3,w2,w4,w5],[[10],[15],[],[4,13],[6,24],[0,28],[1,12],[5,32,3],[11,3],[4,3,11],[6,3,24],[3,11],[3,8,1],[5,16],[14,5],[5,6,14],[0,5,2],[5,1,8],[9],[7],[0,45],[8,1],[47,6,4],[13,4],[4,1,12],[2,6,0],[6,1,8],[0,17]]),
([w6,w173,w0,w1,w3,w2,w4,w5],[[511,518],[10],[15],[4,13],[7,506,512],[0,28],[1,12],[3,11],[5,14],[4,9,35],[6],[2,0],[1,12],[32,5,3],[4,3,11],[18,3],[3,11],[3,8,1],[14,5],[5,14],[0,5,2],[5,1,8],[4,7,38],[13,4],[4,1,12],[7,0,2],[7,1,8],[0,17]]),
([w50,w14,w0,w1,w3,w2,w4,w5],[[501,539,505],[10],[16,539,513],[4,13],[6,7,24],[2,0],[1,8],[3,610,501],[5],[19,20,4],[27,6],[0,2],[1,12],[3,32,16],[4,3,13],[6,3,24],[3,0,2],[3,8,1],[20,4],[27,6],[0,2],[8,1],[4,47,6],[13,4],[4,1,12],[2,6,0],[6,1,8],[0,17]]),
([w50,w64,w1,w3,w2,w4,w5],[[501,606],[5,18,15,10],[4,666,13,10],[59,10,24,1047,1083],[2,10,0,34],[1,10,8,18],[5,3,14,40],[4,610,3,503],[610,666,6],[0,3,41,37],[8,3,1,50],[20,14,4,5],[27,5,24,14],[0,15,2,5],[8,5,1,16],[24,4,59,19],[0,13,2,4],[12,4,1,19],[2,25,0,24],[8,24,1,25],[1,0,26,17]]),
([w14,w0,w1,w3,w2,w4,w5],[[3,501,10,505],[853],[9,547,4,576],[7,547,6],[0,853,2],[1,508,12,510],[16,3,539,513],[4,11,13,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[9,525,4],[7,547,6],[0,16,2,36],[8,36,1,16],[6,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w11,w6,w0,w1,w3,w58,w4,w5],[[926,24,501],[3,11],[5,14],[9],[6],[2,0],[1,12],[23],[22],[4,13],[512],[0,28],[1,12],[32,5,3],[4,3,11],[18,3],[3,11],[3,8,1],[14,5],[5,14],[0,5,2],[5,1,8],[4,13],[13,4],[4,1,12],[7,0,2],[7,1,8],[0,17]]),
([w6,w0,w1,w102,w3,w2,w4,w5],[[23],[22],[518,503],[4,5000,503],[6,24],[0,28],[1,12],[32,5,3],[11,3],[4,3,11],[6,3,24],[3,11],[3,8,1],[5,16],[14,5],[5,6,14],[0,5,2],[5,1,8],[13],[6,511,7],[0,45],[8,1],[4,74,6],[0,4,2],[4,1,12],[2,6,0],[6,1,8],[0,17]]),
([w163,w6,w0,w1,w3,w2,w4,w5],[[518,511],[3,18],[14,5],[4],[6,7,501],[0,2],[1,8],[10],[15],[9,591,503],[6,24],[0,28],[1,12],[32,5,3],[11,3],[6,3,24],[3,11],[3,8,1],[9,5,14],[5,6,14],[0,5,2],[5,1,8],[6,9,38],[0,2],[9,1,12],[2,6,0],[6,1,8],[0,17]]),
([w14,w0,w26,w10,w3,w2,w4,w5],[[32,15,10],[5],[539],[22,15],[15,6,22],[15,2,0],[15,12,1],[3],[10,32],[4,10,13],[10,24,6],[10,0,2],[10,8,1],[503,16],[503,4,16],[512,6,16],[16,0,36],[36,1,16],[9],[7],[0,45],[8,1],[47,6,4],[13,4],[4,1,12],[2,6,0],[6,1,8],[0,17]]),
([w14,w18,w0,w10,w3,w2,w4,w5],[[15,503,5],[3,15,56],[502],[22,15],[15,6,22],[15,2,0],[15,12,1],[10],[623,16,503],[13,4],[24,6],[0,2],[8,1],[11,3],[4,3,11],[6,3,24],[3,11],[3,8,1],[9],[7],[0,45],[8,1],[47,6,4],[13,4],[4,1,12],[2,6,0],[6,1,8],[0,17]]),
([w14,w0,w1,w3,w45,w2,w4,w5],[[3,10],[5],[9,4],[577],[552,6],[0,2],[1,12],[3,10],[4,3,11],[10,3],[10,3],[3,11],[3,8,1],[9,4],[503,16,514],[512,6,16],[0,2],[8,1],[4,9],[4,9],[13,4],[4,1,12],[7],[2,0],[8,1],[2,6,0],[6,1,8],[0,17]]),
([w14,w0,w1,w3,w217,w2,w4,w5],[[3,10],[5],[9,4],[628],[7,6],[0,2],[508,12,628],[3,10],[4,3,11],[3,18],[10,3],[3,11],[3,12,18],[9,4],[36,16],[7,6],[0,2],[36,12,16],[4,20],[4,7,6],[13,4],[4,20],[6,31],[0,33],[1],[7,6],[6,12,25],[0,17]]),
([w14,w0,w26,w3,w2,w4,w5],[[32,623,10],[575,5],[9,22,4,15],[7,15,6,22],[0,15,2,51],[1,15,12,22],[623,3],[4,23,13,10],[6,10,7,32],[2,10,0,857],[1,10,8,23],[539,503,16],[539,509,16],[857,0,539,36],[539,36,16],[6,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w14,w18,w0,w3,w2,w4,w5],[[16,15,503,623],[3,623,513,56],[9,22,4,15],[7,15,6,22],[0,15,2,51],[1,15,12,22],[539],[13,623,16,503],[7,623,16,512,6],[0,16,2,36],[8,36,1,16],[4,11,13,3],[6,18,7,3],[2,3,0,11],[1,3,8,18],[6,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w14,w12,w0,w1,w3,w2,w4,w5],[[504,819,552,519],[18,10],[5],[9,4],[21,1097,6],[0,2],[1,12],[3],[16,539,513],[4,9],[7],[2,0],[1,12],[18,10],[4,10,13],[76,6,10],[10,0,2],[10,8,1],[9,4],[512,6,16],[0,2],[8,1],[4,9],[13,4],[4,1,12],[2,6,0],[6,1,8],[0,17]]),
([w14,w17,w0,w1,w3,w2,w4,w5],[[508,513],[3,10],[5],[9,4],[7,6],[0,2],[1,510,508],[18],[16,539,513],[4,20],[6,25],[0,33],[8],[3,10],[4,3,11],[10,3],[3,11],[63,1,3],[9,4],[7,6],[0,2],[36,1,16],[4,7,6],[13,4],[4,1,20],[7,6],[6,1,25],[0,17]]),
([w14,w0,w7,w3,w2,w4,w5],[[3,5,10,15],[16,5,605,1004,878,503],[9,514,4,5],[7,5,514,512],[0,15,2,5],[1,5,12,29],[16,3,623,23],[4,11,13,3],[512,7,514],[2,3,0,11],[1,3,8,18],[4,503,509,16],[539],[0,16,28,36],[8,36,1,16],[27,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w13,w154,w0,w1,w3,w4,w5],[[511,507],[3,511,24,501],[511,669,5],[9,24,4,1196],[0,25,2,24],[1,24,511,25],[10,597,3,511],[54,7,14,872,895],[4,27,9,7],[2,7,0,27],[8,7,1,31],[14,3,54,10],[4,11,13,3],[2,3,0,11],[1,3,8,18],[9,14,4,16],[0,16,2,14],[8,14,1,16],[0,13,2,4],[12,4,1,19],[1,0,26,17]]),
([w61,w6,w0,w1,w3,w2,w4,w5],[[504,819,598,518],[18,3],[5,14],[4,9],[6],[2,0],[1,12],[10],[15],[4,13],[21,579,512],[0,28],[1,12],[72,5,3],[4,3,11],[18,3],[3,11],[3,8,1],[9,5,4],[5,14],[0,5,2],[5,1,8],[4,9],[13,4],[4,1,12],[2,0],[8,1],[0,17]]),
([w6,w0,w1,w3,w45,w2,w4,w5],[[10],[15],[4,13],[503,819,501,820],[6,24],[0,28],[1,12],[32,5,3],[4,3,11],[18,3],[6,3,24],[3,11],[3,8,1],[9,5,4],[5,14,16],[5,6,16],[0,5,2],[5,1,8],[4,9],[4,9],[13,4],[4,1,12],[7],[2,0],[8,1],[2,6,0],[6,1,8],[0,17]]),
([w6,w0,w1,w101,w3,w2,w4,w5],[[10],[22],[503,767,501],[4,13],[6,24],[0,28],[1,12],[32,14,3],[11,3],[4,3,11],[6,3,7],[3,11],[3,8,1],[5,16,14],[14,4,16],[7,6],[0,2],[8,1],[9],[6,7],[0,45],[12,1],[4,7,6],[13,4],[4,1,12],[7,6],[6,1,8],[0,17]]),
([w6,w0,w1,w3,w2,w72,w4],[[553],[821],[4,506,13,773],[6,511,24],[1,530,12],[0,970,28],[553,821,3],[4,11,13,3],[6,18,7,3],[1,3,8,18],[2,3,0,11],[9,14,4,5],[7,5,6,14],[8,5,1,16],[0,16,2,5],[6,4,7,9],[12,4,1,19],[0,13,2,4],[8,6,1,31],[2,7,0,6],[0,1,33,26]]),
([w6,w0,w1,w3,w70,w2,w4,w5],[[40],[934],[4,13],[503],[6,24],[0,28],[1,12],[32,5,3],[4,3,11],[11,3],[6,3,24],[3,11],[3,8,1],[14,5],[5,16],[5,6,14],[0,5,2],[5,1,8],[4,13],[4,35],[13,4],[4,1,12],[6,24],[0,28],[8,1],[2,6,0],[6,1,8],[0,17]]),
([w0,w1,w3,w70,w2,w4,w5],[[5,3,934,40],[4,11,13,3],[502,11,537,3,816],[6,18,24,3],[2,3,0,11],[1,3,8,18],[20,14,4,5],[505,5,633,16,1191],[27,5,6,14],[0,16,2,5],[8,5,1,16],[500,4,504,13],[6,4,926,35],[0,13,2,4],[12,4,1,20],[6,504,24,500],[0,965,28],[8,508,1,510],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w84,w0,w1,w10,w3,w2,w4,w5],[[3,10],[16,15],[539],[500,4,504],[504,6,500],[45,0],[1,8],[3,15,10],[10,3],[4,3,13],[10,3],[3,0,2],[3,8,1],[15,16],[22,15],[15,6,16],[15,2,0],[15,1,8],[814],[817],[0,45],[8,1],[47,6,4],[13,4],[4,1,12],[2,6,0],[6,1,8],[0,17]]),
([w84,w0,w1,w3,w2,w4,w5],[[3,536,10,610],[16,547,15,539],[814,4,504,539],[817,6,500,539],[45,1002,0],[1,508,8,510],[16,3,15,10],[4,23,13,3],[6,10,24,3],[2,3,0,37],[1,3,8,23],[20,22,4,15],[27,15,6,16],[0,15,2,36],[8,15,1,16],[6,4,817,814,47],[0,13,2,4],[12,4,1,20],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w6,w0,w33,w3,w2,w4,w5],[[638],[5,511,505,532],[9,518,35],[7,511,513,5000],[0,966,28],[1,513,1138,12,772],[5,3,505,509],[19,11,9,3],[21,18,7,3],[2,3,0,11],[1,3,8,18],[9,14,19,5],[7,5,21,14],[0,16,2,5],[8,5,1,16],[27,20,7,9],[0,9,2,30],[12,9,1,19],[2,7,0,27],[8,7,1,21],[1,0,26,17]]),
([w22,w0,w1,w10,w3,w2,w5],[[11,2,10,0],[5,0,15,2],[1236,0,45],[4,0,13,2],[6,2,25,0],[26,0,1,17],[5,11,15,10],[610,10,40],[4,11,13,10],[6,10,24,11],[1,10,8,23],[539,5,36],[20,14,4,5],[27,5,6,14],[8,5,1,22],[632],[562],[8,1244,1,1151],[562,632,47,6,4],[12,4,1,20],[8,6,1,25]]),
([w6,w0,w1,w3,w2,w235,w4],[[933],[936],[4,518,13],[6,511,24],[1,530,12],[0,967,28],[936,933,32,5,3],[4,11,13,3],[6,18,7,3],[1,3,8,18],[2,3,0,11],[9,14,4,5],[7,5,6,14],[8,5,1,16],[0,16,2,5],[6,4,7,9],[12,4,1,19],[0,13,2,4],[8,6,1,21],[2,7,0,6],[0,1,17,26]]),
([w6,w91,w0,w1,w3,w2,w4,w5],[[511],[10],[15],[9,13],[6,24],[0,28],[1,12],[3,18],[14,5],[9,13],[6,7,24],[0,2],[1,8],[32,5,3],[11,3],[6,3,24],[3,11],[3,8,1],[9,5,13],[5,6,14],[0,5,2],[5,1,8],[13,9],[13,2,0],[13,1,12],[2,6,0],[6,1,8],[0,17]]),
([w91,w0,w1,w3,w2,w4,w5],[[3,511,10,597],[14,511,5,532],[9,503,13,504],[6,511,24],[0,969,2],[1,508,8,510],[5,3,15,10],[19,11,13,3],[6,10,24,3],[2,3,0,11],[1,3,8,18],[9,14,13,5],[27,5,6,14],[0,15,2,5],[8,5,1,16],[6,13,511,1195],[0,13,2,39],[12,13,1,19],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w6,w174,w0,w1,w3,w2,w4,w5],[[518],[23],[22],[4,13],[7,24],[0,28],[1,12],[3,11],[5,14],[4,13],[7,24],[2,0],[1,12],[32,5,3],[4,3,11],[18,3],[3,11],[3,8,1],[14,5],[5,14],[0,5,2],[5,1,8],[4,7,24],[13,4],[4,1,12],[7,0,2],[7,1,8],[0,17]]),
([w0,w1,w3,w219,w2,w4,w5],[[5,3,1212,52],[4,11,13,3],[502,3,596,18,1177],[6,18,7,3],[2,3,0,11],[530,12,660],[9,14,4,5],[505,5,906,16,1180],[7,5,6,14],[0,16,2,5],[530,12,660],[510,4,660,504],[6,4,7,9],[0,13,2,4],[12,4,660,1194],[6,512,24,500],[0,833,17],[530,12,660],[2,7,0,6],[530,12,660],[12,0,833,17]]),
([w39,w6,w0,w1,w3,w2,w4,w5],[[501,506,512],[18,3],[5,14],[4,9],[6],[2,0],[1,8,12],[10],[15],[4,13],[21,631,512],[0,28],[8,12],[32,5,3],[4,3,11],[18,3],[3,11],[3,8,18],[9,5,4],[5,14],[0,5,2],[5,12,8],[4,9],[13,4],[4,8,12],[2,0],[8,12],[0,17]]),
([w6,w0,w1,w99,w3,w2,w4,w5],[[10],[15],[501,772,526],[4,13],[31,25],[0,28],[1,896,508],[32,5,3],[18,3],[4,3,11],[18,3],[3,11],[3,8,1],[5,14],[9,5,4],[5,14],[0,5,2],[5,1,8],[4,9],[6],[2,0],[8,1],[4,9],[13,4],[4,1,20],[2,0],[8,1],[0,17]]),
([w43,w6,w0,w1,w3,w2,w4,w5],[[503,773],[11,3],[14,5],[4],[6,7],[0,2],[1,12,8],[10],[15],[19,542,503],[6,24],[0,28],[8,12],[32,5,3],[11,3],[6,3,7],[3,11],[3,8,18],[14,5],[5,6,7],[0,5,2],[5,12,8],[6,7],[0,2],[12,8],[7,6],[6,12,8],[0,17]]),
([w167,w0,w1,w3,w2,w4,w5],[[3,511,18,597],[5,511,29,532],[4,503,13,504],[6,511,24],[0,839,17],[1,897,12],[5,3,1220,52],[4,11,13,3],[6,18,7,3],[2,3,0,11],[1,3,12,18],[9,14,4,5],[7,5,6,14],[0,16,2,5],[530,1,897],[6,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,6],[511,6,25],[1,0,839,17]]),
([w6,w0,w1,w214,w3,w2,w4,w5],[[10],[15],[503,773],[20,48],[6,24],[0,28],[1,12],[32,5,3],[11,3],[11,3],[6,3,7],[3,11],[3,12,1],[14,5],[14,5],[5,6,7],[0,5,2],[5,1,16],[4],[6,7],[0,2],[8,12,1],[6,7],[0,2],[12,1],[7,6],[6,1,25],[0,17]]),
([w83,w0,w1,w34,w2,w4,w5],[[3,4,23,13],[5,9,22,4],[542,19,4],[7,4,6,9],[2,13,0,4],[8,4,734,542],[5,3,15,10],[611,3,23],[6,10,7,3],[2,3,0,37],[611,3,18],[553,5,16],[7,5,6,16],[0,15,2,5],[8,5,734,553],[734],[0,1042,33],[919],[2,7,0,6],[734,919,6],[8,0,26,17]]),
([w11,w0,w1,w54,w3,w4,w5],[[10,566,544,23],[5,566,533,22],[7,566,502,539],[618],[2,1038,0],[1,566,733,946,12],[5,18,15,10],[21,10,7,23],[4,23,13,10],[2,10,0,34],[1,10,8,18],[7,5,21,22],[20,22,4,5],[0,15,2,5],[8,5,1,22],[4,566,509],[2,7,0,44],[8,7,1,21],[0,13,2,4],[12,4,1,20],[1,0,26,17]]),
([w17,w0,w33,w1,w3,w2,w4,w5],[[18],[508,509,513],[589,638,513],[9,20],[7,31],[0,33],[8],[3,10],[3,10],[11,3],[10,3],[3,11],[63,1,3],[5],[9,19],[7,21],[0,2],[508,1,510],[9,19],[7,21],[0,2],[589,1,561],[27,7],[0,2],[9,1,19],[7,0,2],[7,1,21],[0,17]]),
([w0,w33,w20,w3,w2,w4,w5],[[5,3,15,10],[589,718,23,575],[19,11,9,3],[21,10,7,3],[2,3,0,11],[589,8,561],[561,517],[9,14,19,5],[7,5,21,14],[0,15,2,5],[8,5,561,589],[9,527,19],[7,517,21],[0,1062,17],[638],[27,20,7,9],[0,9,2,30],[527,9,19],[2,7,0,27],[8,7,561,517],[8,0,26,17]]),
([w65,w0,w33,w3,w2,w4,w5],[[509],[718],[9,518,35],[7,511,513,5000],[0,1061,28],[1,589,12,561],[718,509,3],[19,11,9,3],[21,18,7,3],[2,3,0,11],[1,3,8,18],[9,14,19,5],[7,5,21,14],[0,16,2,5],[8,5,1,16],[27,20,7,9],[0,9,2,30],[12,9,1,19],[2,7,0,27],[8,7,1,21],[1,0,26,17]]),
([w133,w0,w1,w54,w3,w4,w5],[[10,566,544,23],[5,566,533,22],[566,539],[566,9],[2,1040,0],[1,566,733,946,12],[5,18,15,10],[21,10,7,23],[4,23,13,10],[2,10,0,34],[1,10,8,18],[7,5,21,22],[20,22,4,5],[0,15,2,5],[8,5,1,22],[4,566,509],[2,7,0,44],[8,7,1,21],[0,13,2,4],[12,4,1,20],[1,0,26,17]]),
([w17,w0,w33,w3,w2,w4,w5],[[561],[5,589,509,513,22],[9,538,20],[7,522,31],[0,871,33],[718],[5,3,15,10],[19,11,9,3],[21,10,7,3],[2,3,0,11],[561,718,3],[9,14,19,5],[7,5,21,14],[0,15,2,5],[589,1,561],[27,20,7,9],[0,9,2,30],[538,9,19],[2,7,0,27],[522,7,21],[1,0,871,17]]),
([w29,w0,w1,w54,w3,w4,w5],[[10,566,625,23],[5,566,568,22],[6,566,509,512,25],[733],[0,1039,33],[566,733,12],[5,18,15,10],[6,10,7,23],[4,23,13,10],[2,10,0,34],[1,10,8,18],[7,5,6,22],[9,22,4,5],[0,15,2,5],[8,5,1,22],[4,6,9,7],[2,7,0,6],[8,6,1,25],[0,13,2,4],[566,4,733],[1,0,26,17]]),
([w0,w210,w33,w3,w2,w4,w5],[[589,718,23,575],[5,3,15,10],[19,11,9,3],[21,10,7,3],[2,3,0,11],[589,8,561],[561],[9,527,19],[7,517,21],[0,1063,17],[589,1],[9,14,19,5],[7,5,21,14],[0,15,2,5],[561,589],[27,20,7,9],[0,9,2,30],[527,9,19],[2,7,0,27],[8,7,561,517],[8,0,26,17]]),
([w22,w11,w0,w1,w3,w2,w5],[[562,1239,0],[11,2,10,0],[5,0,15,2],[4,0,13,2],[44,2,7,0],[26,0,1,17],[10,562,544,11],[5,562,533,14],[632],[562,854],[1,562,578,641,12],[5,11,15,10],[4,11,13,10],[21,10,7,11],[1,10,8,23],[20,14,4,5],[7,5,21,14],[8,5,1,22],[562,4,632,38],[12,4,1,20],[8,7,1,21]]),
([w22,w0,w1,w55,w3,w2,w5],[[11,2,10,0],[5,0,15,2],[641,1237,17],[4,0,13,2],[6,2,7,0],[641,12,578],[5,11,15,10],[640,10,34],[4,11,13,10],[6,10,7,11],[640,10,23],[567,5,29],[9,14,4,5],[7,5,6,14],[567,5,22],[578],[6,641,632,21],[562],[6,4,7,9],[578,562,4],[641,12,578]]),
([w22,w29,w0,w1,w3,w2,w5],[[562,1240,33],[11,2,10,0],[5,0,15,2],[4,0,13,2],[6,2,7,0],[26,0,1,17],[10,562,625,23],[5,562,568,22],[578],[6,562,632,25],[562,858],[5,11,15,10],[4,11,13,10],[6,10,7,11],[1,10,8,23],[9,14,4,5],[7,5,6,14],[8,5,1,22],[6,4,7,9],[562,4,578],[8,6,1,25]]),
([w22,w0,w1,w3,w34,w2,w5],[[11,2,10,0],[5,0,15,2],[4,0,13,2],[641,1238,33],[6,2,7,0],[26,0,8,17],[5,11,15,10],[4,11,13,10],[611,10,23],[6,10,7,11],[611,10,23],[9,14,4,5],[553,5,22],[7,5,6,14],[8,5,578,553],[641,562,19],[6,4,7,9],[641,8,578],[578],[632],[578,632,6]]),
([w11,w0,w1,w97,w3,w2,w4],[[3,739,544,11],[5,739,533,14],[1,739,823,12],[918],[739,539],[2,1041,0],[5,3,15,10],[1,3,8,23],[4,11,13,3],[21,10,7,3],[2,3,0,11],[8,5,1,22],[20,14,4,5],[7,5,21,14],[0,15,2,5],[4,12,20,1],[7,8,21,1],[0,1,17,26],[739,4,918,38],[0,13,2,4],[2,7,0,44]]),
([w39,w0,w1,w26,w3,w2,w4,w5],[[10,23],[15,22],[512,502,506],[4,9],[6],[2,0],[1,8,12],[32,10,15],[3],[4,10,13],[10,23],[10,0,2],[10,8,23],[5],[9,15,4],[15,22],[15,2,0],[15,12,8],[503,4,1204],[512,21,631],[1036,0],[508,8,905],[4,9],[13,4],[4,8,12],[2,0],[8,12],[0,17]]),
([w60,w0,w26,w3,w2,w4,w5],[[52,670,10],[1229,567],[9,22,4,15],[7,15,6,22],[0,15,2,51],[8,15,12,22],[1173,567],[4,23,13,10],[6,10,7,23],[2,10,0,866],[670,10,23],[567,503,16],[567,29,16],[866,0,567,29],[567,1156,508],[6,4,7,9],[0,13,2,4],[12,4,8,20],[2,7,0,6],[8,6,12,25],[8,0,26,17]]),
([w134,w0,w1,w3,w2,w4,w5],[[18,570,10,640],[16,809,15,567],[755,4,504],[21,512,6,500],[17,867,0],[927,12,755],[16,18,15,10],[4,23,13,10],[6,10,7,23],[2,10,0,34],[640,10,18],[9,22,4,15],[7,15,6,16],[0,15,2,29],[567,15,16],[6,4,7,9],[0,13,2,4],[12,4,755,927],[2,7,0,6],[945,12,755],[12,0,867,17]]),
([w52,w0,w1,w3,w2,w21,w4,w5],[[3,10],[5],[9,35],[7,500,591],[516,500,828],[0,2],[1,8,12],[3,10],[11,3],[10,3],[516,3,505],[3,11],[3,8,18],[9,16,19],[7,16,21],[513,16,622],[0,2],[8,12],[47,9,7],[4],[0,2],[9,8,12],[6],[7,0,2],[7,12,8],[1064,0,5000],[508,8,1163],[0,17]]),
([w43,w0,w1,w26,w3,w2,w4,w5],[[23,10],[22,15],[503,502,773],[4],[6,7],[0,2],[1,12,8],[32,10,15],[3],[23,10],[10,7,6],[10,0,2],[10,8,23],[5],[22,15],[15,6,7],[15,2,0],[15,12,8],[503,19,542],[591,6,922],[1037,0],[508,8,1154],[6,7],[0,2],[12,8],[7,6],[6,12,8],[0,17]]),
([w17,w0,w96,w1,w3,w2,w4,w5],[[18],[508,509,513],[5,620,513],[9,20],[6,25],[0,33],[8],[3,40],[5,15],[11,3],[10,3],[3,11],[63,1,3],[14],[4,9,19],[7,6],[0,28],[508,1,510],[9,5,19],[5,6,7],[15,5],[5,1,29],[6,7],[0,2],[9,1,19],[7,6],[6,1,25],[0,17]]),
([w0,w189,w1,w3,w2,w4,w5],[[510,3,811,522],[5,3,15,10],[19,11,9,3],[6,10,24,3],[2,3,0,11],[1,3,8,18],[14,513,5,502],[9,581,20,943],[6,531,25,522],[0,1096,2],[1,811,8],[9,14,19,5],[27,5,6,14],[0,15,2,5],[8,5,1,16],[6,20,522,1199],[0,9,2,30],[581,1,811],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w23,w62,w0,w1,w3,w2,w4,w5],[[500,507,513],[3,10],[22,637,513],[4],[7],[0,2],[1,8],[3,10],[5],[9,19],[27,6],[0,2],[8,1],[3,10],[11,3],[10,3],[3,11],[3,8,1],[9,19],[27,6],[0,2],[8,1],[6,9,38],[0,2],[9,1,19],[2,6,0],[6,1,8],[0,17]]),
([w23,w52,w0,w1,w3,w2,w4,w5],[[500,591],[3,10],[16,29],[4],[7],[0,2],[12,8],[3,10],[5],[9,35],[27,6],[0,2],[1,8,12],[3,10],[11,3],[10,3],[3,11],[3,8,18],[9,16,19],[27,6],[0,2],[8,12],[6,9,38],[0,2],[9,8,12],[2,6,0],[6,12,8],[0,17]]),
([w23,w138,w0,w1,w3,w2,w4,w5],[[500,591],[23,52],[14,5],[4],[7],[0,2],[1,8],[3],[5,15],[19,9],[6,24],[2,0],[1,8],[5,15],[23,9,19],[6,24],[2,0],[1,8],[9,5,14],[5,6,14],[15,5],[5,1,8],[6,9,38],[0,2],[9,1,19],[2,6,0],[6,1,8],[0,17]]),
([w0,w1,w3,w2,w237,w5],[[501,23,11],[563,4,13],[501,11,34],[659,563],[501,23,11],[563,20,4],[506,7,6],[507,16,5],[516,8,1],[563,4,19],[563,19,4],[563,4,19],[506,21,6],[506,6,21],[516,1,8]]),
([w11,w63,w0,w1,w3,w2,w4,w5],[[504,506],[3,11],[667,22],[9],[6],[2,0],[1,12],[3,10],[5],[20,4],[7,21],[0,2],[8,1],[3,10],[4,3,11],[10,3],[3,11],[3,8,1],[22,4,20],[7,22,21],[0,2],[8,1],[4,7,38],[13,4],[4,1,12],[7,0,2],[7,1,8],[0,17]]),
([w11,w25,w0,w1,w3,w2,w4,w5],[[504,506],[3,11],[16,14],[9],[24],[2,0],[1,12],[3,10],[5],[20,4],[7,21,512],[0,2],[1,12],[3,10],[4,3,11],[10,3],[3,11],[3,8,1],[14,4,16],[7,14,77],[0,2],[8,1],[4,7,38],[13,4],[4,1,12],[7,0,2],[7,1,8],[0,17]]),
([w11,w62,w0,w1,w3,w2,w4,w5],[[504,506],[3,11],[634,22],[9],[6],[2,0],[1,916,508],[3,10],[5],[20,4],[7,21],[0,2],[8,1],[3,10],[4,3,11],[10,3],[3,11],[3,8,1],[22,4,20],[7,22,21],[0,2],[8,1],[4,7,38],[13,4],[4,1,20],[7,0,2],[7,1,8],[0,17]]),
([w60,w18,w0,w3,w2,w4,w5],[[16,15,508,670],[3,670,513,56],[9,22,4,15],[7,15,6,22],[0,15,2,51],[8,15,12,22],[567],[13,670,16,503],[7,29,6,16],[0,16,2,29],[8,812,670,80],[4,11,13,3],[6,18,7,3],[2,3,0,11],[670,3,18],[6,4,7,9],[0,13,2,4],[12,4,8,20],[2,7,0,6],[8,6,12,25],[8,0,26,17]]),
([w11,w52,w0,w1,w3,w2,w4,w5],[[504,506],[3,11],[16,53],[9],[6],[2,0],[8,12],[3,10],[5],[20,4],[7,500,512],[0,2],[1,8,12],[3,10],[4,3,11],[10,3],[3,11],[3,8,18],[20,4],[7,16,21],[0,2],[8,12],[4,7,38],[13,4],[4,8,12],[7,0,2],[7,12,8],[0,17]]),
([w11,w90,w0,w1,w3,w2,w4,w5],[[504,506],[3,11],[5,14],[9],[6],[2,0],[1,12],[10],[5,15],[4,13],[7,21,512],[0,28],[1,8],[5,15],[4,3,11],[21,3,59],[3,11],[3,8,1],[14,5],[5,14],[15,5],[5,1,8],[4,21,70],[13,4],[4,1,12],[2,0],[8,1],[0,17]]),
([w11,w0,w1,w67,w3,w2,w4],[[3,743,1241],[5,743,533,14],[1,743,582,12],[517],[743,517,6],[2,1127,0],[5,3,15,10],[1,3,8,18],[4,11,13,3],[21,10,7,3],[2,3,0,11],[8,5,1,29],[20,14,4,5],[7,5,21,14],[0,15,2,5],[4,12,20,1],[7,8,21,1],[0,1,17,26],[743,4,517],[0,13,2,4],[2,7,0,44]]),
([w43,w18,w0,w1,w3,w2,w4,w5],[[505,507],[11,3],[22,15],[4],[6,7],[0,2],[1,12,8],[10],[5],[55,19],[7,6],[0,2],[8,1174,508],[3,15,56],[11,3],[6,3,7],[3,11],[3,8,18],[22,15],[15,6,7],[15,2,0],[15,12,8],[6,7],[0,2],[12,8],[7,6],[6,12,8],[0,17]]),
([w11,w0,w206,w1,w3,w4,w5],[[3,818,31,953,11],[7,31,818,502],[5,31,14,533],[1192],[2,1128,0],[1,737,12],[21,10,7,3],[5,3,15,10],[4,11,13,3],[2,3,0,11],[1,3,8,18],[5,7,14,21],[4,818,509],[2,7,0,44],[8,7,1,21],[20,14,4,5],[0,15,2,5],[8,5,1,29],[0,13,2,4],[12,4,1,20],[1,0,26,17]]),
([w11,w89,w0,w1,w3,w2,w4,w5],[[504,506],[18,60],[5,14],[9],[6],[2,0],[1,12],[3],[5,15],[4,13],[21,7],[2,0],[1,8,12],[5,15],[4,13],[18,7,21],[2,0],[1,12],[14,5],[5,14],[15,5],[5,1,16],[4,7,38],[13,4],[4,1,12],[7,0,2],[7,1,21],[0,17]]),
([w146,w0,w1,w3,w2,w4,w5],[[3,504,23,618,532],[506],[4,505,19,633,547],[507],[0,964,28],[8,508,1,510],[5,3,15,10],[4,11,13,3],[551,10,7,3],[2,3,0,11],[1,3,8,18],[9,771,4,5],[7,5,1205,917,42],[0,15,2,5],[8,5,1,29],[27,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w0,w7,w1,w3,w2,w16,w5],[[501,11,588,23],[5,11,15,23],[4,11,39,37],[551,34,7,11],[2,23,0,11],[1,11,8,23],[630],[4,503,19,563],[609],[0,28,603],[8,559,1,560],[30,771,4,5],[609,630,42,7,5],[0,2,5,507],[8,5,1,29],[27,4,7,19],[0,19,2,4],[12,4,1,19],[2,5000,0,7,506],[8,7,1,31],[1,0,8,17]]),
([w0,w53,w1,w3,w2,w16,w5],[[643,501,507],[16,11,22,23],[4,11,39,37],[6,34,7,11],[643,1201],[1,11,8,23],[603],[19,643,4,503],[7,6,630,5000],[609],[1,559,524,5000],[30,22,4,16],[7,6,16,507],[609,507,603,0],[8,524,1],[6,4,7,19],[0,19,643,4],[12,4,1,19],[25,0,6,5000],[8,6,1,25],[1,0,8,33]]),
([w76,w0,w1,w3,w2,w16,w5],[[11,563,23,1034,1109],[603,507,16],[4,588,19,1054,1119],[6,603,630,25,5000],[609],[8,559,1,560],[5,11,15,23],[4,11,39,37],[6,34,7,11],[830,1202],[1,11,8,23],[30,14,4,5],[7,5,6,14],[0,603,609,71],[8,5,1,29],[6,4,7,19],[0,19,830,4],[12,4,1,19],[25,0,6,603],[8,6,1,25],[1,0,8,33]]),
([w0,w1,w3,w2,w236,w16,w5],[[5,11,15,23],[4,11,39,37],[6,34,7,11],[829,501,34],[2,23,0,11],[1,11,12,23],[30,14,4,5],[7,5,6,14],[559,609,29,524],[0,16,2,5],[559,1,560],[6,4,7,19],[829,503,30],[0,19,2,4],[12,4,1,19],[559,630,31,523],[2,25,0,6],[559,1,560],[560],[559,8],[560,559]]),
([w109,w0,w1,w3,w2,w16,w5],[[11,563,23,1049,1118],[5,559,609,16,524],[4,588,19,1065,1129],[6,559,630,25,523],[560],[559,1],[5,11,15,23],[4,11,39,37],[6,34,7,11],[2,23,0,11],[559,8,560],[30,14,4,5],[7,5,6,14],[0,16,2,5],[8,5,560,559],[6,4,7,19],[0,19,2,4],[559,8,560],[2,25,0,6],[8,6,560,559],[559,8,560]]),
([w9,w64,w8,w1,w2,w4,w5],[[11,4,23,19],[550,767],[550,997],[7,4,24,19],[0,19,28,4],[1,4,12,19],[520,585],[5,11,16,23],[520,976],[0,23,41,11],[8,11,1,23],[5,9,15,10],[24,10,7,9],[0,10,506,30],[1,10,8,18],[7,5,24,16],[0,15,2,5],[8,5,1,16],[2,7,0,24],[8,7,1,25],[1,0,26,17]]),
([w0,w197,w1,w3,w2,w4,w5],[[511,3,528,40],[5,3,15,10],[4,11,13,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[512,525],[4,579,35,515],[512,24],[0,1029,28],[8,508,1,510],[9,14,4,5],[7,5,6,14],[0,15,2,5],[8,5,1,29],[6,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,6],[8,6,1,31],[1,0,26,17]]),
([w0,w38,w1,w3,w2,w234,w4,w5],[[3,10],[3,10],[11,3],[10,3],[18,3],[3,11],[3,8,1],[16],[9,13],[513,24],[598],[0,2],[8,1],[9,13],[513,14,24],[504,14,598],[0,2],[8,1],[13,9],[20,13],[13,2,0],[13,1,12],[6],[2,0],[8,1],[656,0,5000],[8,1],[0,17]]),
([w81,w0,w1,w3,w56,w2,w4,w5],[[3,10],[5],[9,4],[580],[552,6],[0,2],[1,805,5000],[3,10],[4,3,13],[10,3],[10,3],[3,0,2],[3,8,1],[9,4],[512,16],[512,6,16],[0,2],[8,1],[4,9],[4,9],[13,4],[4,1,12],[7],[2,0],[8,1],[2,6,0],[6,1,8],[0,17]]),
([w81,w0,w1,w3,w2,w4,w5],[[3,500,10,554],[512],[9,500,4,552],[7,552,6,577],[0,1051,2],[1,508,513,510],[16,3,22,10],[4,11,13,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[9,22,4,16],[7,512,6,16],[0,16,2,36],[8,36,1,16],[6,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,6],[8,6,1,31],[1,0,26,17]]),
([w116,w0,w1,w3,w56,w2,w4,w5],[[3,18],[5,29],[4,20],[805],[6,57],[0,17],[8],[5,15],[4,3,13],[10,3],[10,3],[3,0,2],[3,12,1],[9,5,4],[5,16],[5,6,14],[15,5],[5,1,16],[4,9],[4,9],[13,4],[4,1,12],[7],[2,0],[508,1,805],[2,6,0],[6,1,57],[0,17]]),
([w0,w38,w7,w3,w2,w4,w5],[[5,3,15,10],[14,3,528,40],[528,11,3],[528,10,3],[2,3,0,11],[1,3,8,18],[14,5,504,500],[9,847,13,5,1092],[7,5,513,500],[0,15,2,5],[8,5,1,29],[13,14,35,515],[564],[0,1028,28],[8,14,1,53],[27,13,7,9],[0,13,2,39],[12,13,1,20],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w13,w0,w1,w3,w56,w4,w5],[[3,6,10,554],[607,515],[9,6,4,552],[607,580],[0,1050,2],[1,6,607,57],[14,3,22,10],[4,552,13],[647,10,7,3,1082],[2,3,0,37],[1,3,8,18],[9,14,4,16],[7,14,502,16],[0,16,2,14],[8,14,1,16],[27,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w0,w38,w1,w3,w34,w2,w4,w5],[[3,10],[3,10],[11,3],[3,50],[10,3],[3,11],[3,8,18],[5],[9,13],[508,556],[6,24],[0,2],[8,510,508],[9,13],[14,53],[7,6],[0,2],[8,53,14],[13,55],[13,7,6],[13,2,0],[13,8,20],[25],[0,33],[1],[7,6],[67,8,6],[0,17]]),
([w36,w0,w38,w1,w3,w2,w4,w5],[[3,18],[500,513],[14,564,513],[13,20],[25],[0,17],[8],[3,10],[3,10],[11,3],[10,3],[3,11],[3,12,1],[5],[9,13],[6,24],[0,2],[508,1,510],[9,13],[7,6],[0,2],[14,1,53],[13,7,6],[13,2,0],[13,1,12],[7,6],[6,1,79],[0,17]]),
([w0,w7,w1,w3,w47,w2,w4],[[528,3,40],[5,3,15,10],[4,11,13,3],[1,3,8,18],[528,10,3],[2,3,0,11],[573],[4,515,35],[8,534,1],[715],[0,1027,28],[9,515,4],[8,5,1,29],[715,573,42,7,5],[0,15,2,5],[12,4,1,20],[27,4,7,9],[0,13,2,4],[7,8,31,1],[0,1,17,26],[2,7,0,27]]),
([w0,w1,w3,w225,w2,w4,w5],[[14,3,22,10],[719,580,43],[500,18,537,816],[6,10,24,3],[2,3,0,37],[1,3,8,18],[9,14,13,16],[504,14,580,598],[564,537,42],[0,16,2,14],[8,14,1,16],[500,20,537,536],[6,13,21,9],[0,13,2,39],[12,13,1,20],[6,537,24],[41,1031,0],[8,508,1,510],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w0,w1,w3,w47,w2,w73,w4],[[14,3,22,10],[4,11,13,3],[1,3,8,18],[6,10,24,3],[719,18,3],[2,3,0,11],[9,14,4,16],[8,14,1,16],[715,573,42],[598,573],[0,16,2,14],[12,4,1,20],[6,4,21,9],[580,20,4],[0,13,2,4],[6,8,25,1],[947,1,8],[0,1,17,26],[573,7],[2,25,0,6],[1030,0,573]]),
([w48,w0,w1,w3,w27,w2,w5],[[18,2,3,0],[5,0,16,2],[20,0,13,2],[603,41,741,602],[6,2,25,0],[8,0,1,17],[5,3,22,10],[1217,741,43],[879,741],[6,10,24,3],[1,3,8,18],[9,14,13,5],[564,14,5],[27,5,6,14],[8,5,1,16],[874,741],[6,13,21,9],[12,13,1,20],[6,537,24],[741,523],[8,6,1,25]]),
([w0,w200,w1,w3,w2,w4,w5],[[511,3,765,744],[5,3,15,10],[820,11,3],[6,10,24,3],[2,3,0,11],[1,3,8,18],[14,504,5,500],[9,579,13,928],[6,515,24,928],[0,1053,2],[591,508,510],[9,14,13,5],[765,5,14],[0,15,2,5],[8,5,1,29],[6,13,21,9],[0,13,2,39],[12,13,1,20],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w0,w1,w67,w3,w27,w2,w4],[[5,3,15,10],[1,3,8,18],[1219,762,43],[744,762],[6,10,7,3],[2,3,0,37],[8,5,1,29],[9,14,13,5],[765,14,5],[7,5,6,14],[0,15,2,5],[13,12,20,1],[948,1,762,583],[6,8,25,1],[0,1,17,26],[762,4],[6,13,7,9],[0,13,2,39],[6,512,7,1189],[41,1052,0],[2,7,0,6]]),
([w13,w0,w1,w3,w47,w2,w4],[[3,573,574,10],[573,515],[9,573,525,4],[1,573,555],[573,6],[0,1033,2],[14,3,22,10],[4,11,13,3],[1,3,8,18],[574,10,3],[2,3,0,11],[9,14,4,16],[8,14,1,16],[7,573,715,54],[0,16,2,14],[12,4,1,20],[27,4,7,9],[0,13,2,4],[7,8,31,1],[0,1,17,26],[2,7,0,27]]),
([w0,w199,w1,w3,w2,w4,w5],[[521,18,564,744],[5,3,15,10],[1221,60,3],[6,10,7,3],[2,3,0,37],[1,3,12,18],[14,708,5,929],[20,899,13,929],[6,512,7,500],[41,865,0],[642,1,708],[9,14,13,5],[7,5,6,14],[0,15,2,5],[564,5,53],[6,13,7,9],[0,13,2,39],[12,13,1,20],[2,7,0,6],[642,1,708],[1,0,865,17]]),
([w169,w0,w1,w3,w2,w4,w5],[[3,511,23,504,597],[506],[4,503,35,633,547],[512,6],[0,1089,28],[1,508,12,510],[5,3,15,10],[4,11,13,3],[21,10,7,3],[2,3,0,11],[1,3,8,18],[9,824,4,5],[7,5,21,16],[0,15,2,5],[8,5,1,16],[27,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,27],[8,7,1,21],[1,0,26,17]]),
([w0,w94,w7,w1,w3,w4,w5],[[593,10,7,11,657],[21,10,528,23],[5,11,15,10],[4,11,13,10],[2,10,0,11],[1,10,8,18],[21,7,505,502],[5,7,506,502],[4,27,9,7],[2,7,0,27],[1,7,12,31],[815],[4,503,35,21],[0,21,28,1088],[8,1231,1,21],[9,771,4,5],[0,15,2,5],[8,5,1,29],[0,13,2,4],[12,4,1,20],[1,0,26,17]]),
([w82,w0,w1,w3,w104,w2,w4,w5],[[3,10],[5],[19,4],[580],[27,24],[0,2],[1,12],[3,10],[4,3,13],[10,3],[10,3],[3,0,2],[3,8,1],[14,4,16],[512,14],[27,14,24],[0,2],[8,1],[4,19],[4,19],[13,4],[4,1,12],[7],[0,41],[8,1],[2,0],[8,1],[0,17]]),
([w82,w0,w1,w3,w2,w4,w5],[[3,501,10,500],[512],[9,500,4,552],[7,552,24,577],[0,1074,2],[1,508,12,510],[14,3,623,10],[4,11,13,3],[952,10,7,3],[2,3,0,11],[1,3,8,18],[9,14,4,16],[7,512,24,14],[0,16,2,14],[8,14,1,16],[24,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,24],[8,7,1,25],[1,0,26,17]]),
([w122,w0,w1,w3,w104,w2,w4,w5],[[3,18],[5,22],[4,20],[912],[24,25],[0,17],[8],[5,15],[4,3,13],[10,3],[10,3],[3,0,2],[3,18],[14,5],[5,14],[5,14],[15,5],[5,1,16],[4,19],[4,19],[13,4],[4,1,19],[6],[0,41],[508,1,912],[2,0],[24,1,25],[0,17]]),
([w12,w1,w3,w223,w2,w4,w5],[[5,3,22,40],[13,1235,9,3],[1086,1087],[505],[2,3,0,37],[1,3,12,50],[9,14,13,5],[18,15,10,5],[507,5,14],[0,15,2,5],[8,5,1,16],[500,13,10,9],[6,13,21,9],[0,13,2,39],[12,13,1,20],[6,10,21,537],[41,10,0,34],[8,10,1,18],[2,21,0,6],[8,6,1,21],[1,0,26,17]]),
([w28,w0,w15,w7,w2,w4,w5],[[515,959],[515,506,13],[14,9,22,509],[7,20,27,9],[2,9,0,30],[1,9,12,20],[5,3,15,10],[14,3,22,40],[825,10,7,3],[2,3,0,37],[1,3,8,18],[14,5,504,19],[7,5,506,19],[0,15,2,5],[8,5,1,19],[668],[0,22,28,14],[8,14,1,22],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w121,w0,w1,w3,w2,w4,w5],[[3,536,10,606],[14,525,22,515],[19,536,4,537],[7,536,24],[41,1072,0],[1,508,12,510],[14,3,22,10],[4,525,13],[590,10,7,3],[2,3,0,37],[1,3,8,18],[506,4,525],[7,536,24],[0,16,2,14],[8,14,1,16],[24,4,7,19],[0,13,2,4],[12,4,1,19],[2,7,0,24],[8,7,1,25],[1,0,26,17]]),
([w28,w0,w1,w3,w2,w72,w4],[[586,606],[5,586,1208,22,955],[586,13],[6,536,24],[1,586,613,12],[2,1073,0],[5,3,15,10],[4,586,821,58],[6,10,7,3],[1,3,8,18],[2,3,0,37],[506,4,586],[7,5,6,14],[8,5,1,16],[0,15,2,5],[6,4,7,19],[12,4,1,19],[0,19,2,4],[8,6,1,31],[2,7,0,6],[0,1,33,26]]),
([w123,w0,w1,w3,w2,w4,w5],[[3,536,18,606],[5,513,22,502],[4,540,20,537,536],[6,536,24],[2,876,0],[1,911,12],[5,3,15,10],[4,546,20],[6,10,7,3],[2,3,0,37],[1,3,12,18],[20,14,4,5],[7,5,6,14],[0,15,2,5],[613,1,911],[6,4,7,19],[0,19,2,4],[12,4,1,19],[2,7,0,6],[536,6,25],[1,0,876,17]]),
([w9,w63,w0,w3,w2,w4,w5],[[5,22,667,501],[3,667,22,501],[667,4],[7,667,22,512,6],[0,22,28,978],[1,667,22,1223,12],[3,5,10,15],[9,667,507],[7,5,6,16],[0,15,2,5],[8,5,1,16],[601,11,9,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[8,6,1,21],[1,0,26,17]]),
([w61,w0,w7,w1,w3,w4,w5],[[10,551,3,7],[21,7,626,785,894,503],[5,7,738,894,506],[4,27,9,7],[2,7,0,27],[1,7,12,31],[21,3,1211,23],[5,3,15,10],[4,11,13,3],[2,3,0,11],[1,3,8,18],[738],[4,503,509,21],[0,21,28,785],[8,1226,1,21],[9,785,4,5,533],[0,15,2,5],[8,5,1,29],[0,13,2,4],[12,4,1,20],[1,0,26,17]]),
([w12,w0,w1,w3,w226,w2,w4],[[573],[5,951,954,22],[4,519,9],[1,548,12],[938],[2,974,0],[5,18,15,10],[4,519,13],[1,10,8,18],[938,573,49,6,10],[2,10,0,34],[9,14,4,5],[8,5,1,16],[954,5,14],[0,15,2,5],[12,4,1,55],[6,4,21,9],[0,13,2,4],[6,8,21,1],[0,1,17,26],[2,21,0,6]]),
([w170,w0,w1,w3,w2,w4,w5],[[3,511,23,504,597],[503],[9,503,35],[7,624,6,500,820],[0,977,28],[1,508,12,510],[5,3,15,10],[503,9,601,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[9,503,35],[7,5,6,16],[0,15,2,5],[8,5,1,16],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w0,w1,w42,w3,w2,w4,w5],[[14,18,22,10],[500,18,571,10,543],[672,600,506,9,10],[6,10,1215,40],[2,10,0,34],[1,10,8,18],[504,14,618,22,597],[9,14,35,1197],[507,506],[0,22,2,14],[8,14,1,22],[20,502,9,537,536],[6,505,21,500],[41,972,0],[8,508,1,510],[6,20,21,9],[0,9,2,30],[12,9,1,20],[2,21,0,6],[8,6,1,21],[1,0,26,17]]),
([w12,w0,w15,w7,w3,w4,w5],[[579],[5,7,507,506],[6,7,22,502],[20,27,9,7],[2,7,0,27],[1,7,12,31],[5,18,15,10],[6,10,22,509],[825,950,506,9,10],[2,10,0,34],[1,10,8,18],[6,5,21,500],[558],[0,15,2,5],[8,5,1,29],[9,6,509,21],[0,22,28,6],[8,6,1,22],[0,9,2,30],[12,9,1,20],[1,0,26,17]]),
([w0,w190,w1,w3,w2,w4,w5],[[500,10,504,23],[5,18,15,10],[722,23,9,10],[6,10,24,23],[2,10,0,34],[1,10,8,18],[5,503,22,618,597],[20,606,9,519],[21,519,6,550],[2,975,0],[1,508,12,510],[9,22,35,5],[507,5,16],[0,15,2,5],[8,5,1,16],[6,20,21,9],[0,9,2,30],[12,9,1,20],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w0,w1,w213,w3,w2,w4,w5],[[14,3,22,10],[510,3,707,543],[826,11,9,3],[6,10,7,3],[2,3,0,11],[1,3,707,1210],[504,14,664,22,806],[9,14,48,1198],[7,523,6],[0,22,2,14],[746,1,707],[9,502,20,596,570],[6,512,25,500],[0,845,2],[746,1,707],[6,20,7,9],[0,9,2,30],[746,1,707],[2,7,0,6],[746,1,707],[1,0,845,17]]),
([w126,w0,w1,w3,w2,w4,w5],[[3,504,23,520],[503],[9,514,4,576],[7,514,6],[0,1046,2],[1,508,12,510],[16,3,15,23],[4,11,9,3],[6,18,7,3],[2,3,0,11],[1,3,8,18],[9,503,4],[7,15,6,16],[0,15,2,36],[8,15,1,16],[6,4,7,9],[0,9,2,4],[12,4,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w9,w0,w1,w215,w2,w4,w5],[[3,4,23,520],[585,579],[585,633],[7,4,6,514],[0,1045,28],[1,4,12,61],[5,3,15,23],[831,11,9,3,875],[6,514,7],[2,3,0,11],[1,3,8,23],[9,5,502,15],[7,5,6,16],[0,15,2,5],[8,5,1,16],[6,20,7,9],[0,9,45,30],[12,9,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w182,w0,w1,w3,w2,w4,w5],[[11,504,10,500],[14,511,5,669],[19,606,4,550],[27,519,7,550],[0,1057,2],[1,508,8,510],[5,11,15,10],[4,11,13,10],[767,10,11],[2,10,0,11],[1,10,8,18],[669,14,5],[7,5,24,14],[0,15,2,5],[8,5,1,16],[24,4,7,19],[0,13,2,4],[12,4,1,19],[2,7,0,24],[8,7,1,25],[1,0,26,17]]),
([w9,w0,w1,w3,w2,w233,w4],[[3,740,520,23],[740,579],[740,4],[7,514,6],[1,740,721,12],[0,1048,28],[5,3,15,10],[520,11,3],[6,10,7,3],[1,3,8,23],[2,3,0,11],[9,740,1207,46],[7,5,6,16],[8,5,1,16],[0,15,2,5],[6,20,7,9],[12,9,1,20],[0,9,2,30],[8,6,1,25],[2,7,0,6],[0,1,33,26]]),
([w127,w0,w1,w3,w2,w4,w5],[[3,501,23,504],[503],[9,514,13,576],[7,514,6],[0,1085,28],[1,508,12,510],[5,3,1214,23],[503,13,601,3],[6,18,7,3],[2,3,0,11],[1,3,8,18],[9,503,13],[7,5,6,16],[0,16,2,5],[8,5,1,16],[6,13,7,9],[0,13,2,39],[12,13,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w9,w0,w1,w3,w2,w74,w5],[[3,608,768,501],[608,848],[608,4],[27,547,6],[0,608,603,28,602],[1,608,735,949,12],[5,3,15,23],[722,11,9,3],[6,34,24,3],[2,3,0,11],[1,3,8,23],[9,608,1209,46],[27,5,6,16],[0,16,2,5],[8,5,1,16],[6,20,21,9],[0,9,2,20],[12,9,1,20],[2,21,0,6],[8,6,1,21],[1,0,8,17]]),
([w0,w1,w3,w2,w74,w239,w5],[[5,3,15,23],[4,11,13,3],[6,34,24,3],[2,3,1080,11],[501,23,1032,3,1105],[1,3,8,23],[20,14,4,5],[27,5,6,14],[602,2,603],[957,22,5],[8,5,1,16],[6,4,21,921],[608,602,4],[1190,608],[12,4,1,20],[2,21,45,6],[1003,608,921],[8,6,1,21],[923,608],[1,2,8,17],[12,949,1,735]]),
([w128,w0,w1,w3,w2,w4,w5],[[3,619,23,519],[5,547,15,579],[9,547,13,633],[21,547,6],[0,1081,28],[1,508,8,510],[5,3,15,23],[722,11,13,3],[6,547,24],[2,3,0,11],[1,3,8,23],[9,619,13],[509,5,6,16],[0,15,2,5],[8,5,1,16],[6,13,21,9],[0,13,2,39],[12,13,1,20],[2,25,0,6],[8,6,1,25],[1,0,26,17]]),
([w147,w0,w1,w3,w2,w4,w5],[[3,504,23,618,532],[503],[9,520,19,576],[7,506,6],[0,1116,28],[8,508,1,510],[5,3,15,10],[19,11,9,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[9,503,19],[7,5,6,917],[0,15,2,5],[8,5,1,29],[6,20,7,9],[0,9,2,30],[12,9,1,19],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w9,w93,w0,w1,w2,w4,w5],[[550,767],[10,19,23,720],[550,766],[7,550,19,506,6],[0,19,28,1115],[1,550,19,1233,12],[11,831,10,9,875],[16,9,5,502],[6,20,7,9],[0,9,2,30],[1,9,8,20],[5,11,15,10],[6,10,7,11],[2,10,0,11],[1,10,8,18],[7,5,6,16],[0,15,2,5],[8,5,1,16],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w25,w0,w1,w3,w222,w2,w4,w5],[[3,10],[5],[513,4],[1218],[7,24],[0,2],[1,12],[3,10],[4,3,11],[11,3],[10,3],[3,11],[3,8,1],[14,4,16],[14,16],[7,14,24],[0,2],[8,1],[9],[4,7,24],[13,4],[4,1,12],[27,7],[0,2],[1,665],[7,0,2],[7,1,8],[0,17]]),
([w118,w0,w1,w3,w45,w2,w4,w5],[[10],[5,15],[4,13],[585],[6,24],[0,28],[1,8],[5,15],[4,3,11],[501,3,512],[6,3,24],[3,11],[3,8,1],[9,5,4],[5,14,16],[5,6,16],[15,5],[5,1,8],[4,9],[4,9],[13,4],[4,1,12],[21],[2,0],[8,1],[2,6,0],[6,1,8],[0,17]]),
([w131,w0,w1,w3,w45,w2,w4,w5],[[3,18],[5,29],[4,20],[915],[6,25],[0,17],[8],[5,15],[4,3,11],[10,3],[10,3],[3,11],[3,18],[9,5,4],[5,14,16],[5,6,16],[15,5],[5,1,16],[4,9],[4,9],[13,4],[4,1,20],[7],[2,0],[508,1,915],[2,6,0],[6,1,25],[0,17]]),
([w25,w0,w7,w3,w2,w4,w5],[[3,5,10,15],[14,5,658,1117,878,528],[9,824,4,5],[7,5,511,512],[0,15,2,5],[1,5,12,29],[14,3,528,509],[4,11,13,3],[528,10,3],[2,3,0,11],[1,3,8,18],[4,14,19,16],[669],[0,16,28,14],[8,14,1,16],[27,4,7,9],[0,13,2,4],[12,4,1,19],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w13,w0,w1,w3,w45,w4,w5],[[3,6,10,24],[514,515],[9,6,4,552],[514,580],[0,25,2,6],[1,6,514,25],[16,3,66,10],[4,11,13,3],[590,10,7,3],[2,3,0,11],[1,3,8,18],[9,66,4,16],[7,66,872,16,895],[0,16,2,36],[8,36,1,16],[27,4,7,9],[0,13,2,4],[12,4,1,20],[2,7,0,27],[8,7,1,31],[1,0,26,17]]),
([w25,w0,w1,w55,w3,w2,w4,w5],[[3,10],[5],[508,513],[9,4],[6,7,24],[0,2],[508,12,510],[3,10],[3,18],[4,3,11],[10,3],[3,11],[3,12,18],[14,16],[9,4],[7,14,24],[0,2],[14,12,16],[19],[7,511],[0,17],[1],[4,7,9],[13,4],[69,12,4],[7,0,2],[7,12,25],[0,17]]),
([w29,w25,w0,w1,w3,w2,w4,w5],[[504,526],[3,60],[14,53],[19],[7,25],[0,33],[12],[3,10],[5],[9,4],[6,7,24],[0,2],[1,510,508],[3,10],[4,3,11],[10,3],[3,11],[3,8,1],[9,4],[7,14,24],[0,2],[8,1],[4,7,9],[13,4],[4,1,78],[7,0,2],[7,1,8],[0,17]]),
([w25,w0,w1,w3,w34,w2,w4,w5],[[3,10],[5],[9,4],[508,756,557],[6,7,24],[0,2],[8,510,508],[3,10],[4,3,11],[3,50],[10,3],[3,11],[3,8,18],[9,4],[14,16],[7,14,24],[0,2],[8,16,14],[4,19],[4,7,9],[13,4],[4,8,19],[25],[0,33],[1],[7,0,2],[67,8,7],[0,17]]),
([w150,w0,w1,w3,w2,w4,w5],[[10,550,23,500],[5,520,14,766],[9,816,19,550],[7,550,6,519],[0,1124,28],[8,508,1,510],[5,18,15,10],[19,23,9,10],[6,10,7,23],[2,10,0,34],[1,10,8,18],[9,14,19,5],[7,5,6,14],[0,15,2,5],[8,5,1,16],[6,20,7,9],[0,9,2,30],[12,9,1,19],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w0,w191,w1,w3,w2,w4,w5],[[510,3,759,538],[5,3,15,10],[601,11,9,3],[6,10,7,3],[2,3,0,11],[1,3,12,23],[5,545,22,822],[9,731,20,538],[7,512,6,500],[0,882,28],[1,759,12],[9,22,48,5],[7,5,6,16],[0,15,2,5],[545,1,759],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[545,1,759],[1,0,882,17]]),
([w9,w62,w0,w3,w2,w4,w5],[[5,22,634,508],[3,634,22,501],[634,4],[7,634,22,5000,6],[0,22,28,1120],[1,1184,634,68],[3,5,10,15],[9,634,507],[7,5,6,16],[0,15,2,5],[8,5,1,16],[601,11,9,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[6,20,7,9],[0,9,2,30],[634,9,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w9,w0,w1,w101,w2,w4,w5],[[3,4,23,13],[525,579],[525,633],[7,4,6,514],[0,13,28,4],[1,4,12,48],[16,3,46,10],[503,9,601,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[9,46,1058,16,1093],[7,46,6,16],[0,16,2,36],[8,46,1,16],[6,20,7,9],[0,9,45,30],[12,9,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w9,w0,w1,w3,w2,w72,w4],[[3,586,1245,23,955],[586,579],[586,4],[7,514,6],[1,586,545,12],[0,1123,28],[5,3,15,10],[506,9,586],[6,10,7,3],[1,3,8,18],[2,3,0,11],[9,586,553],[7,5,6,16],[8,5,1,16],[0,15,2,5],[6,20,7,9],[12,9,1,20],[0,9,2,30],[8,6,1,31],[2,7,0,6],[0,1,33,26]]),
([w132,w0,w1,w3,w2,w4,w5],[[3,501,18,505],[5,514,29,579],[9,540,20,633,514],[7,514,6],[0,889,17],[1,914,12],[5,3,15,10],[61,11,9,3],[6,10,7,3],[2,3,0,11],[1,3,12,18],[9,546,48],[7,5,6,16],[0,15,2,5],[545,1,914],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[514,6,25],[1,0,889,17]]),
([w125,w0,w1,w3,w2,w4,w5],[[3,501,23,505],[506],[4,813,35,633],[512,6],[0,1009,28],[8,813,12],[5,3,15,10],[4,11,13,3],[21,10,7,3],[2,3,0,11],[942,8,813],[9,824,4,5],[7,5,21,16],[0,15,2,5],[8,5,12,16],[27,4,7,9],[0,13,2,4],[12,4,8,20],[2,7,0,27],[8,7,12,21],[8,0,26,17]]),
([w39,w0,w7,w1,w3,w4,w5],[[10,551,3,7],[21,7,508,502],[5,7,506,502],[4,27,9,7],[2,7,0,27],[8,7,12,31],[21,3,1213,23],[5,3,15,10],[4,11,13,3],[2,3,0,11],[534,8,737],[631],[4,503,35,21],[0,21,28,1008],[8,737,12],[9,771,4,5],[0,15,2,5],[8,5,12,29],[0,13,2,4],[12,4,8,20],[8,0,26,17]]),
([w171,w0,w1,w3,w2,w4,w5],[[3,521,23,504,806],[503],[9,545,48,576],[7,506,6],[0,982,28],[1,1178,12],[5,3,15,10],[503,9,601,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[9,503,48],[7,5,6,16],[0,15,2,5],[8,5,1,16],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]]),
([w166,w0,w1,w3,w2,w4,w5],[[3,521,10,500,806],[512],[9,503,4,504],[7,770,25,577],[0,983,2],[1,665,770],[14,3,1222,10],[4,11,13,3],[952,10,7,3],[2,3,0,11],[1,3,8,18],[9,14,4,16],[7,512,25,14],[0,16,2,14],[8,14,1,16],[27,4,7,9],[0,13,2,4],[770,1,665],[2,7,0,27],[8,7,1,25],[1,0,26,17]]),
([w0,w188,w1,w3,w2,w4,w5],[[510,3,736,522],[14,3,22,10],[4,11,13,3],[590,10,7,3],[2,3,0,11],[1,3,736,941],[14,555,22,534],[9,503,4,504],[7,531,25,522],[0,844,2],[1,736,941],[9,14,4,16],[7,522,25],[0,16,2,14],[555,1,736],[27,4,7,9],[0,13,2,4],[555,1,736],[2,7,0,27],[522,7,25],[1,0,844,17]]),
([w129,w0,w1,w3,w2,w4,w5],[[3,501,10,505],[526],[9,500,4,906,809],[7,552,25,577],[0,1130,2],[1,628,770],[14,3,575,10],[4,11,13,3],[57,10,7,3],[2,3,0,11],[1,3,8,18],[9,14,4,16],[7,512,25,14],[0,16,2,14],[8,14,1,16],[27,4,7,9],[0,13,2,4],[552,4,20],[2,7,0,27],[8,7,1,25],[1,0,26,17]]),
([w108,w48,w0,w1,w3,w2,w5],[[742,923],[3,742,1216,23,507],[5,1122,22,1206],[742,13],[6,1126,25,920],[1,742,1164,1227,12],[11,2,3,602,603],[5,1068,2],[4,742,602],[6,2,25,45],[8,2,1,17],[5,3,22,10],[4,11,20,3],[6,10,24,3],[1,3,8,18],[20,14,4,5],[27,5,6,14],[8,5,1,16],[6,4,21,920],[12,4,1,20],[8,6,1,25]]),
([w0,w207,w1,w3,w2,w4,w5],[[501,3,505,23],[5,3,15,10],[19,11,9,3],[6,10,7,3],[2,3,0,11],[545,8,758],[503],[9,545,19,576],[7,535,6,500,1181],[0,1021,28],[8,758,12],[9,503,19],[7,5,6,36],[0,15,2,5],[8,5,12,29],[6,20,7,9],[0,9,2,30],[12,9,8,19],[2,7,0,6],[8,6,12,25],[8,0,26,17]]),
([w130,w0,w1,w3,w2,w4,w5],[[3,501,23,505],[503],[9,514,48,576],[7,514,6],[0,1134,17],[1,1153,12],[5,3,15,10],[61,11,9,3],[6,10,7,3],[2,3,0,11],[1,3,8,18],[9,503,48],[7,5,6,16],[0,15,2,5],[8,5,1,16],[6,20,7,9],[0,9,2,30],[12,9,1,20],[2,7,0,6],[8,6,1,25],[1,0,26,17]])]
noncomputable def stopD6 : List StD := [
([w180,w1,w3,w224,w2,w4,w5],[[5,32,3],[4,3,13],[10],[6,3,7],[3,28,0],[3,12,1],[14,5],[5,16],[5,6,14],[0,5,2],[5,1,8],[4,13],[4,35],[13,4],[4,1,12],[6,11,24],[2,11,0],[11,1,18],[2,6,0],[6,1,8],[0,17]]),
([w0,w198,w3,w229,w2,w4,w5],[[3,32,10],[4,3,11],[5,3,11],[6,3,24],[3,11],[3,8,1],[4,13],[15],[6,24],[0,28],[8,1],[14,5],[4,42,6],[13,4],[4,1,12],[5,6,7],[0,5,2],[5,1,8],[2,6,0],[6,1,8],[0,17]]),
([w0,w1,w3,w70,w2,w4,w5],[[5,32,3],[4,3,11],[11,3],[6,3,24],[3,11],[3,8,1],[14,5],[5,16],[5,6,14],[0,5,2],[5,1,8],[4,13],[4,35],[13,4],[4,1,12],[6,24],[0,28],[8,1],[2,6,0],[6,1,8],[0,17]]),
([w14,w0,w54,w3,w4,w5],[[32,5,10,15],[7,5,6,22],[9,22,4,5],[0,15,2,5],[1,5,12,22],[6,10,7,32],[4,23,13,10],[2,10,0,34],[1,10,8,18],[4,6,9,7],[2,7,0,6],[8,6,1,16],[0,13,2,4],[12,4,1,20],[1,0,26,17]]),
([w0,w192,w1,w3,w2,w4,w5],[[3,10],[3,10],[4,3,11],[10,3],[3,11],[3,12,1],[16,22],[9,4],[7,6],[0,2],[1,12],[9,4],[7,6],[0,2],[36,1,16],[4,7,6],[13,4],[4,1,12],[7,6],[6,1,25],[0,17]]),
([w22,w39,w0,w1,w3,w2,w5],[[2,0],[11,10],[5,15],[4,13],[2,0],[0,8,17],[10,11],[5,14],[4,9],[6],[1,8,12],[5,15],[4,10,11],[10,11],[10,8,23],[9,5,4],[5,14],[5,12,8],[4,9],[4,8,12],[8,12]]),
([w22,w0,w1,w99,w3,w2,w5],[[11,10],[5,15],[2,0],[4,13],[2,0],[0,1,17],[5,15],[10,11],[4,10,11],[10,11],[10,8,1],[5,14],[9,5,4],[5,14],[5,1,8],[4,9],[6],[8,1],[4,9],[4,1,20],[8,1]]),
([w22,w43,w0,w1,w3,w2,w5],[[0,2],[11,10],[5,15],[0,2],[6,7],[0,8,17],[11,10],[14,5],[4],[6,7],[1,12,8],[5,15],[11,10],[10,11],[10,8,23],[14,5],[5,6,7],[5,12,8],[6,7],[12,8],[6,12,8]]),
([w0,w203,w1,w3,w2,w16,w5],[[11,569,501],[5,15],[4,43,11],[21,11,7],[2,11,3],[11,8,1],[14],[4,569,503],[6],[28],[1,560,559],[22,5],[5,16],[0,5,2],[5,1,8],[4,7,19],[0,4,13],[4,1,12],[2,7,0],[7,1,8],[0,8,1]]),
([w145,w0,w1,w3,w2,w16,w5],[[23,11],[14,16,5],[19,4],[6,25,7],[0],[1,8],[5,15],[4,43,11],[21,11,7],[23,11],[11,8,1],[22,5],[5,16],[16,5],[5,1,8],[4,7,19],[28,4,19],[4,1,12],[25,7],[7,1,8],[1,8]]),
([w0,w7,w53,w3,w2,w16,w5],[[11,23],[5,15],[4,43,11],[34,11],[23,11],[11,8,1],[5,630],[4,16,22],[6],[0,65,16],[8,1],[19,5,4],[5,42,7],[2],[5,29],[4,7,19],[0,4,9],[4,1,12],[7,0],[7,1,8],[0,8,1]]),
([w115,w0,w1,w3,w2,w16,w5],[[11,23],[5],[30,4],[6,7,25],[0,2],[8,1],[11,23],[4,43,11],[21,11,7],[2,11,3],[11,8,1],[14,4,36],[7,14,25],[0,2],[8,1],[4,7,19],[0,4,13],[4,1,12],[2,7,0],[7,1,8],[0,8,1]]),
([w80,w0,w1,w3,w57,w2,w16],[[11,8,1],[5,1,8],[4,1,12],[900],[8,1],[2,8,1],[5,15],[4,43,11],[23,11],[21,11,25],[2,11,10],[14,5],[5,14],[5,14],[16,5],[4,985,1242],[4,19],[19,4],[6],[0],[62,2,25]]),
([w80,w0,w1,w3,w2,w16],[[11,1,23,8],[5,8,16,1],[4,12,19,1],[6,8,25,1],[0,1,17,8],[5,11,15,23],[4,11,39,37],[6,34,7,11],[2,23,0,11],[30,14,4,5],[7,5,6,14],[0,16,2,5],[6,4,7,19],[0,19,2,4],[2,25,0,6]]),
([w0,w53,w1,w3,w57,w2,w5],[[11,960,10],[11,23],[4,18,11],[18,11],[18,11],[11,8,1],[5],[19,4],[0,630,2],[2,62,25],[2,17],[22,4,16],[0,65,16],[16,25],[8,1],[4,643,0],[4,19],[4,1,12],[6],[0,33],[8,1]]),
([w76,w0,w1,w3,w57,w2,w5],[[10,11,2],[16],[4,13,19],[28],[2,25,62],[2,1,8],[5,15],[4,18,11],[18,11],[18,11],[11,8,1],[14,5],[5,14],[5,14],[5,1,8],[4,984,0],[4,19],[4,1,12],[6],[0,33],[8,1]]),
([w0,w211,w1,w3,w2,w16,w5],[[11,588,1203],[11,23],[4,43,11],[6,11,7],[2,11,3],[11,8,1],[5],[19,4],[7,6],[0,2],[1,900,1225],[22,4,16],[7,6],[0,2],[8,1],[4,7,6],[0,4,13],[4,1,12],[2,6,0],[6,1,8],[0,8,1]]),
([w112,w0,w1,w3,w56,w2,w5],[[2,3,0],[5,2,15],[4,13],[2,0],[6,0,2],[0,1,8],[5,10,3],[4,3,13],[10,3],[10,3],[3,8,1],[9,5,4],[5,16],[5,6,14],[5,1,8],[4,9],[4,9],[4,1,12],[24],[8,1],[6,1,8]]),
([w0,w38,w201,w1,w3,w2,w4],[[3,10],[3,8,1],[3,10],[11,3],[10,3],[3,11],[8,1],[5],[9,13],[6,24],[0,2],[8,1],[13,1,12],[6,1,8],[0,17],[9,13],[7,6],[0,2],[13,7,6],[13,2,0],[7,6]]),
([w0,w202,w1,w3,w2,w4,w5],[[3,10],[3,10],[11,3],[10,3],[3,11],[3,12,1],[14,29],[9,13],[6,24],[0,2],[508,1,8],[9,13],[7,6],[0,2],[14,1,29],[13,7,6],[13,2,0],[13,1,12],[7,6],[6,1,25],[0,17]]),
([w48,w0,w1,w3,w47,w2],[[11,2,3,0],[5,0,16,2],[4,0,13,2],[8,0,1,17],[6,2,25,0],[5,3,22,10],[4,11,13,3],[1,3,8,18],[6,10,24,3],[9,14,4,5],[8,5,1,16],[27,5,6,14],[12,4,1,20],[6,4,21,9],[6,8,25,1]]),
([w0,w1,w3,w228,w2,w4],[[14,3,22,10],[4,11,13,3],[1,3,8,10],[21,10,7,3],[2,3,0,11],[9,14,4,16],[8,14,1,16],[7,29,25,14],[0,16,2,14],[12,9,1,4],[27,4,7,9],[0,13,2,4],[7,8,25,1],[0,1,2,26],[2,7,0,27]]),
([w0,w7,w42,w3,w4,w5],[[6,10,22,40],[5,18,15,10],[825,950,506,9,10],[2,10,0,34],[1,10,8,18],[5,6,618,22,597],[9,6,35,21],[0,22,28,6],[8,6,1,22],[20,27,9,5],[41,15,0,5],[8,5,1,31],[0,9,2,30],[12,9,1,20],[1,0,26,17]]),
([w25,w0,w1,w3,w220,w2,w4],[[3,10],[5],[9,4],[1,12],[6,7,24],[0,2],[3,10],[4,3,11],[3,8,1],[10,3],[3,11],[9,4],[8,1],[7,14,24],[0,2],[4,1,12],[4,7,9],[13,4],[7,1,8],[0,17],[7,0,2]]),
([w0,w1,w3,w221,w2,w4,w5],[[3,10],[4,3,11],[3,10],[10,3],[3,11],[3,12,18],[9,4],[14,16],[7,14,24],[0,2],[14,12,16],[9,4],[4,7,9],[13,4],[4,48],[6,7,24],[0,2],[504,12,1],[7,0,2],[7,12,25],[0,17]]),
([w39,w25,w0,w1,w3,w4,w5],[[6,24,7],[10,3],[7,14,24],[4,7,9],[7,0,2],[7,1,8],[3,10],[5],[9,4],[0,2],[8,12],[3,10],[4,3,11],[3,11],[3,8,18],[9,4],[0,2],[8,12],[13,4],[4,8,12],[0,17]])]
noncomputable def stopD5 : List StD := [
([w0,w7,w53,w3,w57,w5],[[11,23],[5,15],[4,18,11],[18,11],[11,8,1],[5,62,14],[4,16,22],[7,65,6],[8,1],[19,5,4],[5,42,7],[5,17],[4,7,0],[4,1,12],[7,33]])]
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC7x2 : levelOK true stopT stopt 6 (stopD6.map Prod.fst) ((stopD7.drop (2*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC7x3 : levelOK true stopT stopt 6 (stopD6.map Prod.fst) ((stopD7.drop (3*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC7x4 : levelOK true stopT stopt 6 (stopD6.map Prod.fst) ((stopD7.drop (4*32)).take 32) = true := by decide +kernel
theorem stopI7 : LevelN true stopT 7 stopD7 := levelStep stopB stopW stopI6 (chunks 32 stopD7 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC7x0
  · exact stopC7x1
  · exact stopC7x2
  · exact stopC7x3
  · exact stopC7x4
  ))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC8x0 : levelOK true stopT stopt 7 (stopD7.map Prod.fst) ((stopD8.drop (0*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC8x1 : levelOK true stopT stopt 7 (stopD7.map Prod.fst) ((stopD8.drop (1*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC8x2 : levelOK true stopT stopt 7 (stopD7.map Prod.fst) ((stopD8.drop (2*32)).take 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stopC8x3 : levelOK true stopT stopt 7 (stopD7.map Prod.fst) ((stopD8.drop (3*32)).take 32) = true := by decide +kernel
theorem stopI8 : LevelN true stopT 8 stopD8 := levelStep stopB stopW stopI7 (chunks 32 stopD8 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact stopC8x0
  · exact stopC8x1
  · exact stopC8x2
  · exact stopC8x3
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
def target (x : Fin 6 → Bool) : Bool := (17213013553708048512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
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

def tableFunction (x : Fin 6 → Bool) : Bool := Nat.testBit (4007717024 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def tableWitness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_88051

theorem PEqualNP.Outside.L_meta_88051 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 4005601408) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88051.table2
