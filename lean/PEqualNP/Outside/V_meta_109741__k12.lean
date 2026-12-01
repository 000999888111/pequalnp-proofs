import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109741__k12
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
  bif Nat.blt i 186 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 191 then (match t.seps[i-186]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 212 then (match t.kws[i-191]? with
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
  | i::l,c => bif Nat.blt i 186 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 191 then (match t.seps[i-186]? with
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
    cases h1 : Nat.blt i 186
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 191
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-186]? with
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
      cases h1 : Nat.blt i 186
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 191
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 212
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-191]? with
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
          cases hg : t.seps[i-186]? with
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
    (fun i _ ih c => bi (Nat.blt i 186)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 191)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 186))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 186)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 191)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 186))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 186 = i - 186 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-186]? <;> rfl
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
  bi (Nat.blt i 212) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 212
  · have g : ¬ i < 212 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 186 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 191 = false := by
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
def b0:=0xcccccccccccccccccccccccccccccccc
def c5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def a0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def c0:=0xffff0000ffff0000ffff0000ffff0000
def c6:=0xffffffff00000000ffffffff00000000
def c8:=0xffffffffffffffff0000000000000000
def d1:=oA b0 c7
def d4:=oO b0 c7
def j8:=oD b0 c7
def p6:=oD c7 b0
def u5:=oA c5 c7
def i8:=oO c5 c7
def u7:=oD c5 c7
def u6:=oD c7 c5
def u8:=oA c5 b0
def e5:=oO c5 b0
def C2:=oD c5 b0
def u9:=oD b0 c5
def e9:=oA a0 c7
def h9:=oO a0 c7
def p8:=oD a0 c7
def p7:=oD c7 a0
def d5:=oA a0 b0
def g0:=oO a0 b0
def j1:=oD a0 b0
def l4:=oD b0 a0
def C3:=oA a0 c5
def e8:=oO a0 c5
def v0:=oD a0 c5
def p9:=oD c5 a0
def k3:=oA c0 c7
def d8:=oO c0 c7
def v3:=oD c0 c7
def f6:=oA c0 b0
def d3:=oO c0 b0
def n0:=oD c0 b0
def j9:=oD b0 c0
def e0:=oO c0 c5
def t7:=oD c0 c5
def j2:=oA c0 a0
def i0:=oO c0 a0
def v9:=oD c0 a0
def k4:=oD a0 c0
def e4:=oA c6 c7
def l8:=oO c6 c7
def A5:=oD c7 c6
def d0:=oA c6 b0
def i3:=oO c6 b0
def j7:=oD c6 b0
def i7:=oO c6 c5
def t8:=oD c6 c5
def d6:=oA c6 a0
def l0:=oO c6 a0
def A6:=oD c6 a0
def e7:=oA c6 c0
def f5:=oO c6 c0
def A7:=oD c0 c6
def q5:=oA c8 c7
def c9:=oO c8 c7
def l6:=oD c7 c8
def j3:=oA c8 b0
def d2:=oO c8 b0
def v4:=oD b0 c8
def g7:=oO c8 c5
def i9:=oA c8 a0
def g6:=oO c8 a0
def q6:=oA c8 c0
def d7:=oO c8 c0
def k1:=oA c8 c6
def g5:=oO c8 c6
def v5:=oD c6 c8
def w2:=oO d1 c0
def L5:=oA d1 c6
def i4:=oO d1 c8
def q7:=oA d4 a0
def I6:=oA d4 c0
def q8:=oA d4 c6
def B7:=oD d4 c6
def F2:=oD d4 d1
def C6:=oO j8 c5
def C7:=oD c5 j8
def I7:=oO j8 a0
def I8:=oD c0 j8
def C4:=oO p6 c5
def C5:=oD c5 p6
def D9:=oO u5 p6
def B8:=oD i8 c0
def E0:=oD i8 j8
def F3:=oD i8 u5
def D0:=oO u7 b0
def D1:=oD b0 u7
def D8:=oD d4 u7
def C8:=oO u6 b0
def C9:=oD b0 u6
def E1:=oO u6 d1
def r5:=oA e5 a0
def B9:=oD e5 a0
def K9:=oO e5 c0
def F8:=oD e5 c0
def m7:=oA e5 c6
def B0:=oD c6 e5
def L0:=oO e5 c8
def F9:=oO u9 c0
def G0:=oD c6 u9
def m8:=oO e9 b0
def D2:=oD b0 e9
def D3:=oO e9 c5
def D4:=oD c5 e9
def k9:=oO e9 c0
def w3:=oO e9 c8
def m9:=oO e9 d1
def p5:=oO e9 u5
def q0:=oA h9 b0
def D5:=oD h9 b0
def D6:=oA h9 c5
def D7:=oD h9 c5
def I9:=oA h9 c0
def K4:=oA h9 c6
def q1:=oA h9 d4
def E6:=oA h9 i8
def v1:=oO p8 j8
def F0:=oO p8 u7
def E2:=oO p7 p6
def E7:=oO p7 u6
def l5:=oO d5 c5
def E3:=oD c5 d5
def g8:=oO d5 c0
def G1:=oD d5 c0
def n4:=oA d5 c6
def L1:=oO d5 c6
def G2:=oD c6 d5
def r6:=oO d5 c8
def K0:=oD u6 d5
def v2:=oO d5 u8
def E4:=oA g0 c5
def E5:=oD g0 c5
def n7:=oA g0 c0
def J1:=oD g0 c0
def L2:=oA g0 c6
def E8:=oA g0 e5
def q2:=oO j1 c5
def G3:=oO j1 c0
def G4:=oD j1 c0
def G5:=oA j1 c6
def G6:=oD c6 j1
def F1:=oO j1 C2
def E9:=oO l4 u9
def t9:=oA e8 c0
def M1:=oA e8 c6
def O3:=oA e8 d4
def w4:=oO k3 b0
def w5:=oO k3 c8
def L3:=oO k3 d1
def Q6:=oO k3 d5
def l9:=oA d8 b0
def F4:=oD d8 b0
def w6:=oA d8 a0
def n9:=oA d8 c6
def M7:=oO d8 c8
def J4:=oD d8 j8
def Q7:=oA d8 e5
def J5:=oA d8 h9
def Q8:=oA d8 g0
def R2:=oA d8 e8
def J0:=oO v3 a0
def F5:=oD a0 v3
def J3:=oD d4 v3
def F6:=oO v3 j8
def J8:=oO v3 p8
def f7:=oO f6 c5
def l7:=oO f6 a0
def J2:=oD c6 f6
def o5:=oO f6 c8
def g4:=oO f6 u8
def P7:=oO f6 e9
def q4:=oO f6 d5
def n5:=oA d3 a0
def m5:=oA d3 c6
def L4:=oA d3 c8
def n6:=oO d3 c8
def G7:=oD d3 c8
def Q2:=oA d3 h9
def n8:=oA d3 g0
def U2:=oA d3 e8
def w1:=oD d3 f6
def F7:=oD a0 n0
def H8:=oO n0 C2
def J9:=oO n0 j1
def G8:=oD a0 j9
def G9:=oO j9 c8
def H0:=oD j9 c8
def J6:=oO j9 l4
def s0:=oA e0 a0
def s1:=oA e0 c6
def x3:=oO e0 c8
def O4:=oA e0 d4
def g9:=oA e0 e8
def u2:=oD c7 t7
def C0:=oO t7 v0
def J7:=oD c6 j2
def M2:=oO j2 c8
def N3:=oO j2 d1
def K1:=oO j2 i8
def K2:=oD u6 j2
def e3:=oA i0 c6
def O6:=oA i0 d4
def q9:=oO e4 b0
def r0:=oO e4 c0
def A8:=oD c0 e4
def m0:=oO e4 c8
def r7:=oO e4 d1
def u3:=oO e4 u5
def R9:=oO e4 d5
def W9:=oA e4 i0
def w7:=oA l8 b0
def K5:=oA l8 a0
def L6:=oA l8 d4
def x5:=oA l8 h9
def S2:=oA l8 g0
def s4:=oA l8 d8
def A9:=oO A5 b0
def B3:=oO A5 e9
def w8:=oO d0 c5
def L7:=oO d0 a0
def v6:=oD a0 d0
def o6:=oO d0 c0
def L8:=oA d0 c8
def f9:=oO d0 c8
def H1:=oD d0 c8
def s2:=oO d0 u8
def P8:=oO d0 e9
def Q1:=oA d0 h9
def M3:=oO d0 d5
def V1:=oA d0 e8
def Q9:=oA d0 d8
def p0:=oO d0 f6
def V2:=oA d0 e0
def z0:=oA d0 i0
def w9:=oA i3 a0
def j4:=oA i3 c0
def H9:=oD i3 C2
def Q3:=oA i3 h9
def k6:=oA i3 g0
def i6:=oA i3 d3
def B1:=oO j7 c5
def H2:=oD a0 j7
def H3:=oO j7 c8
def H4:=oD j7 c8
def B2:=oO j7 C2
def u4:=oO j7 j1
def B6:=oD d3 j7
def x4:=oA i7 a0
def O5:=oA i7 d4
def d9:=oA i7 e8
def h8:=oA i7 e0
def I0:=oD b0 t8
def I5:=oD b0 d6
def h7:=oO d6 c0
def f8:=oO d6 c8
def N4:=oO d6 d1
def x7:=oO d6 j2
def O7:=oA l0 d4
def s5:=oA l0 i0
def B4:=oD c0 A6
def B5:=oD c7 e7
def f3:=oO e7 c8
def N6:=oO e7 d1
def P9:=oO e7 e9
def T7:=oO e7 d5
def C1:=oD f5 c7
def O9:=oA f5 d4
def Q5:=oA f5 h9
def T9:=oA f5 g0
def K6:=oO q5 b0
def K7:=oO q5 c0
def M0:=oO q5 d1
def S8:=oO q5 d0
def e6:=oA c9 b0
def f2:=oA c9 c5
def k2:=oA c9 a0
def K8:=oA c9 c0
def o0:=oA c9 c6
def r8:=oA c9 d4
def x8:=oA c9 e5
def s3:=oA c9 h9
def S9:=oA c9 d5
def M5:=oA c9 d8
def x9:=oA c9 d3
def y2:=oA c9 e0
def s7:=oA c9 l8
def y0:=oA c9 d0
def p3:=oA c9 i3
def y3:=oA c9 i7
def T0:=oA c9 d6
def p4:=oO c9 e7
def s9:=oA c9 f5
def L9:=oO j3 c0
def o8:=oO j3 c6
def I1:=oO j3 u8
def x6:=oO j3 d5
def q3:=oO j3 f6
def S0:=oO j3 e4
def s8:=oO j3 d0
def k5:=oA d2 c5
def v7:=oD d2 c5
def r9:=oA d2 a0
def x2:=oA d2 c0
def H5:=oD d2 c0
def k0:=oA d2 c6
def j5:=oA d2 g0
def R1:=oA d2 d8
def M6:=oA d2 d3
def V8:=oA d2 e0
def S4:=oA d2 l8
def j6:=oA d2 i3
def V9:=oA d2 i7
def Y6:=oO d2 e7
def W2:=oA d2 f5
def H6:=oO v4 c0
def H7:=oD c6 v4
def I2:=oD g7 b0
def I3:=oD g7 c0
def I4:=oA g7 c6
def j0:=oA g7 e8
def i5:=oO i9 c0
def o9:=oO i9 c6
def N5:=oO i9 d1
def X7:=oO i9 d8
def X8:=oO i9 d3
def M8:=oO i9 j2
def S1:=oO i9 e4
def V3:=oO i9 d0
def f4:=oO i9 d6
def M4:=oA g6 c6
def O8:=oA g6 d4
def R4:=oA g6 d8
def U4:=oA g6 d3
def S6:=oA g6 l8
def V4:=oA g6 d0
def V7:=oA g6 i3
def Y0:=oA g6 f5
def N7:=oO q6 d1
def v8:=oD d7 b0
def s6:=oA d7 c6
def N1:=oO d7 d1
def P4:=oO d7 e9
def T5:=oO d7 d5
def R7:=oO d7 e4
def U9:=oO d7 d0
def X4:=oO d7 d6
def M9:=oA d7 f5
def N8:=oO k1 d1
def P0:=oA g5 d4
def N0:=oA w2 c6
def Q0:=oO w2 d5
def y1:=oO w2 j3
def U7:=oO L5 c8
def R6:=oO L5 f6
def R8:=oO L5 j3
def N2:=oO L5 k1
def R0:=oO i4 f6
def V5:=oO i4 e4
def S3:=oO i4 d0
def N9:=oO q7 c0
def O0:=oO q7 c8
def O1:=oO q8 c0
def O2:=oO q8 c8
def P1:=oA q8 g0
def S7:=oA q8 d2
def T2:=oO r5 c0
def T3:=oO r5 c8
def U1:=oA r5 e0
def y6:=oO m8 i9
def P2:=oA k9 b0
def P3:=oA k9 c6
def a0e:=oA k9 f5
def y4:=oO k9 i9
def P5:=oA w3 b0
def P6:=oA w3 c6
def R3:=oO w3 j2
def S5:=oO w3 d6
def z4:=oA m9 i3
def X6:=oA m9 d2
def W8:=oA p5 e0
def X2:=oA p5 i7
def Q4:=oO K4 c0
def U8:=oA q1 l8
def y8:=oA l5 i7
def T4:=oA g8 c6
def W4:=oO g8 u8
def k7:=oA g8 f5
def X9:=oO g8 j3
def W0:=oO g8 i9
def k8:=oO n4 c8
def z5:=oO n4 u8
def X3:=oO n4 f6
def a07:=oO n4 c9
def X5:=oO n4 j3
def T6:=oO n4 k1
def U3:=oO r6 j2
def V6:=oO r6 d6
def z3:=oA v2 e0
def w0:=oD c6 n7
def T8:=oO L2 c0
def z6:=oA L2 d2
def T1:=oO w4 q6
def Y2:=oA L3 i3
def R5:=oO n9 c8
def y5:=oA M7 f5
def U0:=oA f7 c7
def A0:=oA f7 c9
def a08:=oA f7 d2
def z1:=oO o5 u8
def z9:=oO o5 d0
def z8:=oA g4 i7
def W6:=oO g4 j3
def Y3:=oA n5 i3
def y9:=oO m5 c8
def U6:=oO m5 k1
def U5:=oO L4 c7
def Z0:=oA n6 i3
def W3:=oA n6 f5
def K3:=oD c7 w1
def W5:=oO s0 c8
def Y5:=oA s0 i7
def Y9:=oA x3 e8
def Y7:=oO g9 d6
def A1:=oA g9 c9
def a09:=oA g9 d2
def Y8:=oO M2 d6
def X0:=oO e3 c7
def X1:=oO e3 b0
def t0:=oO e3 c5
def y7:=oO q9 k1
def Z1:=oA r7 d2
def Y4:=oA u3 e0
def a0c:=oO W9 b0
def a0d:=oO W9 c5
def a0f:=oO W9 c8
def a0i:=oO W9 d1
def V0:=oA L6 c9
def Z2:=oO x5 i9
def z2:=oO f9 u8
def Z8:=oA f9 M7
def Z7:=oO Q1 c8
def a0g:=oO z0 c7
def a0h:=oO z0 c5
def A4:=oO z0 c8
def a03:=oA k6 c9
def Z3:=oO k6 i9
def W7:=oO x4 c8
def A2:=oA d9 c9
def a0a:=oA d9 d2
def m6:=oO d9 i9
def A3:=oA h8 c9
def a0b:=oA h8 d2
def Y1:=oO h7 k1
def a05:=oA h7 M7
def Z4:=oO f3 L5
def a06:=oO f3 n4
def Z6:=oO f3 W9
def Z9:=oO f2 f6
def a00:=oO f2 j2
def a01:=oO f2 d6
def a02:=oO f2 e7
def a04:=oO T0 b0
def a0l:=oO T0 i4
def a0j:=oA p4 c5
def a0k:=oA V5 m9
def Z5:=oA N9 c6
def b0_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b0_R : List Nat := [0, 1, 2, 3, 4]
def b0_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x4ec000004ec000004ec000004ec0000000000000000000000000000000000001004f8001004f8001004f8001004f8000000000000000000000000000000000030207800302078003020780030207800000000000000000000000000000000000c4c18000c4c18000c4c18000c4c18000000000000000000000000000000000004240800042408000424080004240800))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := []
def b0_P : List Nat := []
noncomputable def b0_D5 : List StD := ([
([c7,b0,c5,a0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D4 : List StD := []
theorem b0_I4 : LevelN true b0_T 4 b0_D4 := by intro s h; cases h
theorem b0_C5x0:lv true b0_T b0_t 4 b0_D4 b0_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I5 : LevelN true b0_T 5 b0_D5 := levelStep b0_B b0_W b0_I4 (chunks 24 b0_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C5x0
  ))
theorem b0_L : LowN true b0_R b0_T 6 := lowSearch b0_B b0_I5 (by decide +kernel)
def b1_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := []
def b1_P : List Nat := []
noncomputable def b1_D3 : List StD := ([
([c7,b0,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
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
def b2_T : Nat := 0xfffcfefcffa00000fffcfefcffa00000
def b2_R : List Nat := [0, 1, 2, 3, 4, 5]
def b2_E : List (Nat × Nat × Nat) := [(0,20,21),(1,32,34),(2,17,21),(3,16,24),(4,5,21),(5,2,34)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0x3333333333333333,6,[0, 2, 3, 4, 5]) := mkSlice (w:=0) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0xa0a0a0a0a0a0a0a,4,[1, 4, 3, 5]) := mkSlice (w:=1) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S2 : SliceN true b2_R b2_T (0xaa00aa00aa00aa,4,[1, 4, 2, 5]) := mkSlice (w:=1) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S3 : SliceN true b2_R b2_T (0xff000000ff0000,4,[0, 1, 5, 2]) := mkSlice (w:=16) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0x3333333333333333,6,[0, 2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a,4,[1, 4, 3, 5]),(0xaa00aa00aa00aa,4,[1, 4, 2, 5]),(0xff000000ff0000,4,[0, 1, 5, 2])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,b2_S2,b2_S3,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(28,0)],0x20000005fcfef000200000000000000000000000000000000000000000000005cfefc00000000005cfefc00000000000000000000000000000000000000000100005cffa000000100005cffa0000000000000000000000000000000000000030002005fa00000030002005fa00000000000000000000000000000000000000030103005a000000030103005a0000000000000000000000000000000000000000c040c01200000000c040c01200000000000000000000000000000000000000004020400a000000004020400a00000))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := [0,1,2,3,212]
def b2_P : List Nat := []
noncomputable def b2_D7 : List StD := ([
([c7,b0,c5,a0,c0,c6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D6 : List StD := ([
([j7,c7,c5,a0,c0,c6],0x1000000000000000),
([c7,c5,e5,a0,c0,c6],0x1000000000000000),
([A5,c7,b0,c5,a0,c0,c6],0x1000000000000000000000),
([A7,c7,b0,c5,a0,c0,c6],0x1000000000000000000000),
([A6,c7,b0,c5,a0,c0,c6],0x1000000000000000000000),
([t7,c7,b0,c5,a0,c0,c6],0x1000000000000000000000),
([t8,c7,b0,c5,a0,c0,c6],0x1000000000000000000000),
([k3,c7,b0,c5,a0,c0,c6],0x1000000000000000000000),
([e4,c7,b0,c5,a0,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,e8,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,e7,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,c0,c6,i7],0x1000000000000000000000),
([c7,b0,c5,a0,c0,c6,l0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D5 : List StD := ([
([A8,c7,b0,c5,a0,c6],0x1000000000000000),
([c7,b0,c5,B4,a0,c6],0x1000000000000000),
([c7,b0,c5,a0,t9,c6],0x1000000000000000),
([B0,c7,c5,a0,c0,c6],0x1000000000000000),
([B2,c7,c5,a0,c0,c6],0x1000000000000000),
([u4,c7,c5,a0,c0,c6],0x1000000000000000),
([B5,b0,c5,a0,c0,c6],0x1000000000000000),
([u2,b0,c5,a0,c0,c6],0x1000000000000000),
([B3,b0,c5,a0,c0,c6],0x1000000000000000),
([p5,b0,c5,a0,c0,c6],0x1000000000000000),
([u3,b0,c5,a0,c0,c6],0x1000000000000000),
([c7,A9,c5,a0,c0,c6],0x1000000000000000),
([c7,B6,c5,a0,c0,c6],0x1000000000000000),
([c7,c5,B1,a0,c0,c6],0x1000000000000000),
([t7,c7,e5,a0,c0,c6],0x1000000000000000),
([c7,c5,m7,a0,c0,c6],0x1000000000000000),
([c7,e5,a0,e8,c0,c6],0x1000000000000000),
([c7,e5,a0,c0,c6,i7],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
noncomputable def b2_D4 : List StD := ([
([c7,e5,a0,t9,c6],0x10000000000),
([u2,e5,a0,c0,c6],0x10000000000),
([p5,e5,a0,c0,c6],0x10000000000),
([u3,e5,a0,c0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D3 : List StD := []
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := by intro s h; cases h
theorem b2_C4x0:lv true b2_T b2_t 3 b2_D3 b2_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 24 b2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  ))
theorem b2_C5x0:lv true b2_T b2_t 4 b2_D4 b2_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 24 b2_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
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
def b3_T : Nat := 0xfefefeeefefafc00fefefeeefefafc00
def b3_R : List Nat := [0, 1, 2, 3, 4, 5]
def b3_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17),(5,1,33)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x555500005555,4,[2, 5, 1, 3]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x55555555,4,[1, 4, 2, 3]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S2 : SliceN true b3_R b3_T (0x33003300330033,4,[2, 5, 0, 4]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S3 : SliceN true b3_R b3_T (0x33333333,4,[0, 3, 2, 4]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S4 : SliceN true b3_R b3_T (0xf000f000f000f,4,[1, 4, 0, 5]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
theorem b3_S5 : SliceN true b3_R b3_T (0xf0f00000f0f,4,[0, 3, 1, 5]) := mkSlice (w:=0) b3_B b1_B b1_L (by decide +kernel)
def b3_Z : List SliceD := [(0x555500005555,4,[2, 5, 1, 3]),(0x55555555,4,[1, 4, 2, 3]),(0x33003300330033,4,[2, 5, 0, 4]),(0x33333333,4,[0, 3, 2, 4]),(0xf000f000f000f,4,[1, 4, 0, 5]),(0xf0f00000f0f,4,[0, 3, 1, 5])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,b3_S2,b3_S3,b3_S4,b3_S5,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(4,[]),(3,[]),(5,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x402ee00000000000402ee00000000000000000000000000000000000000000010000402fa00000010000402fa000000000000000000000000000000000000000010000402fc00000010000402fc00000000000000000000000000000000001010100010503c001010100010503c00000000000000000000000000000000000404044404100c000404044404100c000000000000000000000000000000000002020222020a040002020222020a0400))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,2,3,4,5,212]
def b3_P : List Nat := []
noncomputable def b3_D7 : List StD := ([
([c7,b0,c5,a0,c0,c6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D6 : List StD := ([
([c7,b0,d4,c5,a0,c0,c6],0x1000000000000000000000),
([c7,b0,c5,i8,a0,c0,c6],0x1000000000000000000000),
([c7,b0,c5,e5,a0,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,h9,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,c0,d3,c6],0x1000000000000000000000),
([c7,b0,c5,a0,c0,i0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,c0,c6,i7],0x1000000000000000000000),
([c7,b0,c5,a0,c0,c6,l0],0x1000000000000000000000),
([c7,b0,c5,a0,c0,c6,f5],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([B7,c7,b0,c5,a0,c0],0x1000000000000000),
([B8,c7,b0,c5,a0,c6],0x1000000000000000),
([B9,c7,b0,c5,c0,c6],0x1000000000000000),
([C0,c7,b0,a0,c0,c6],0x1000000000000000),
([u4,c7,c5,a0,c0,c6],0x1000000000000000),
([C1,b0,c5,a0,c0,c6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D4 : List StD := []
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := by intro s h; cases h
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
def b4_T : Nat := 0xfefefc00fefefc00fefefc00fefefc00
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0x33333333,4,[0, 3, 2, 4]) := mkSlice (w:=0) b4_B b1_B b1_L (by decide +kernel)
def b4_Z : List SliceD := [(0x33333333,4,[0, 3, 2, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x2fe000002fe000002fe000002fe0000000000000000000000000000000000000002fc000002fc000002fc000002fc000000000000000000000000000000000010103c0010103c0010103c0010103c000000000000000000000000000000000004040c0004040c0004040c0004040c000000000000000000000000000000000002020400020204000202040002020400))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D4 : List StD := ([
([c7,b0,c5,a0,c0],0x100000010000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D3 : List StD := []
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := by intro s h; cases h
theorem b4_C4x0:lv true b4_T b4_t 3 b4_D3 b4_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := levelStep b4_B b4_W b4_I3 (chunks 24 b4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C4x0
  ))
theorem b4_L : LowN true b4_R b4_T 5 := lowSearch b4_B b4_I4 (by decide +kernel)
def b5_T : Nat := 0xfefafc00fefafc00fefafc00fefafc00
def b5_R : List Nat := [0, 1, 2, 3, 4]
def b5_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
def b5_Z : List SliceD := []
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  intro s h; cases h
def b5_C : List (Nat × List (Nat × Nat × Nat)) := []
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x2fa000002fa000002fa000002fa0000000000000000000000000000000000000402fc000402fc000402fc000402fc000000000000000000000000000000000010503c0010503c0010503c0010503c000000000000000000000000000000000004100c0004100c0004100c0004100c0000000000000000000000000000000000020a0400020a0400020a0400020a0400))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := []
noncomputable def b5_D4 : List StD := ([
([c7,b0,c5,a0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
theorem b5_C4x0:lv true b5_T b5_t 3 b5_D3 b5_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 24 b5_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  ))
theorem b5_L : LowN true b5_R b5_T 5 := lowSearch b5_B b5_I4 (by decide +kernel)
def b6_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b6_R : List Nat := [0, 1, 2, 3, 4]
def b6_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
def b6_Z : List SliceD := []
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  intro s h; cases h
def b6_C : List (Nat × List (Nat × Nat × Nat)) := []
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xecc00000ecc00000ecc00000ecc000000000000000000000000000000000000320cf000320cf000320cf000320cf000000000000000000000000000000000001200f0001200f0001200f0001200f0000000000000000000000000000000000004cc300004cc300004cc300004cc30000000000000000000000000000000000002441000024410000244100002441000))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := []
noncomputable def b6_D4 : List StD := ([
([c7,b0,c5,a0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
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
def b7_T : Nat := 0xfffffac0fffffac0fffffac0fffffac0
def b7_R : List Nat := [0, 1, 2, 3, 4]
def b7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
def b7_Z : List SliceD := []
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  intro s h; cases h
def b7_C : List (Nat × List (Nat × Nat × Nat)) := []
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x53f0000053f0000053f0000053f00000000000000000000000000000000000000053a0000053a0000053a0000053a0000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a40))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := []
def b7_P : List Nat := []
noncomputable def b7_D4 : List StD := ([
([c7,b0,c5,a0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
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
def b8_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b8_R : List Nat := [0, 1, 2, 3]
def b8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
def b8_Z : List SliceD := []
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  intro s h; cases h
def b8_C : List (Nat × List (Nat × Nat × Nat)) := []
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,7),(0,6)],0x5e805e805e805e805e805e805e805e8000000000000000000000000000000000be80be80be80be80be80be80be80be80000000000000000000000000000000007e007e007e007e007e007e007e007e00000000000000000000000000000000001680168016801680168016801680168000000000000000000000000000000000048004800480048004800480048004800000000000000000000000000000000002800280028002800280028002800280))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := [212]
def b8_P : List Nat := []
noncomputable def b8_D5 : List StD := ([
([c7,b0,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D4 : List StD := ([
([p7,c7,b0,c5,a0],0x10000000000),
([l4,c7,b0,c5,a0],0x10000000000),
([p9,c7,b0,c5,a0],0x10000000000),
([u6,c7,b0,c5,a0],0x10000000000),
([u9,c7,b0,c5,a0],0x10000000000),
([v0,c7,b0,c5,a0],0x10000000000),
([p6,c7,b0,c5,a0],0x10000000000),
([C2,c7,b0,c5,a0],0x10000000000),
([j1,c7,b0,c5,a0],0x10000000000),
([j8,c7,b0,c5,a0],0x10000000000),
([u7,c7,b0,c5,a0],0x10000000000),
([p8,c7,b0,c5,a0],0x10000000000),
([d1,c7,b0,c5,a0],0x10000000000),
([u5,c7,b0,c5,a0],0x10000000000),
([e9,c7,b0,c5,a0],0x10000000000),
([c7,u8,b0,c5,a0],0x10000000000),
([c7,d5,b0,c5,a0],0x10000000000),
([c7,b0,d4,c5,a0],0x10000000000),
([c7,b0,C3,c5,a0],0x10000000000),
([c7,b0,c5,i8,a0],0x10000000000),
([c7,b0,c5,e5,a0],0x10000000000),
([c7,b0,c5,a0,h9],0x10000000000),
([c7,b0,c5,a0,g0],0x10000000000),
([c7,b0,c5,a0,e8],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D3 : List StD := ([
([p9,v0,c7,b0],0x1000000),
([l4,j1,c7,c5],0x1000000),
([p7,p8,b0,c5],0x1000000),
([u6,u7,b0,a0],0x1000000),
([D7,c7,b0,a0],0x1000000),
([E5,c7,b0,a0],0x1000000),
([E3,c7,b0,a0],0x1000000),
([D4,c7,b0,a0],0x1000000),
([c7,C7,b0,a0],0x1000000),
([c7,b0,C5,a0],0x1000000),
([c7,b0,D6,a0],0x1000000),
([c7,b0,E4,a0],0x1000000),
([p6,j8,c5,a0],0x1000000),
([E9,c7,c5,a0],0x1000000),
([D5,c7,c5,a0],0x1000000),
([F1,c7,c5,a0],0x1000000),
([D2,c7,c5,a0],0x1000000),
([D1,c7,c5,a0],0x1000000),
([c7,C9,c5,a0],0x1000000),
([c7,q0,c5,a0],0x1000000),
([c7,v2,c5,a0],0x1000000),
([E7,b0,c5,a0],0x1000000),
([E2,b0,c5,a0],0x1000000),
([v1,b0,c5,a0],0x1000000),
([F0,b0,c5,a0],0x1000000),
([E1,b0,c5,a0],0x1000000),
([D9,b0,c5,a0],0x1000000),
([m9,b0,c5,a0],0x1000000),
([p5,b0,c5,a0],0x1000000),
([D8,b0,c5,a0],0x1000000),
([E0,b0,c5,a0],0x1000000),
([c7,C8,c5,a0],0x1000000),
([c7,D0,c5,a0],0x1000000),
([b0,q1,c5,a0],0x1000000),
([c7,m8,c5,a0],0x1000000),
([d1,d4,c5,a0],0x1000000),
([c7,b0,C4,a0],0x1000000),
([c7,b0,C6,a0],0x1000000),
([b0,c5,E6,a0],0x1000000),
([c7,b0,D3,a0],0x1000000),
([u5,b0,i8,a0],0x1000000),
([c7,c5,E8,a0],0x1000000),
([c7,b0,l5,a0],0x1000000),
([c7,u8,e5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
noncomputable def b8_D2 : List StD := ([
([F3,b0,a0],0x1000),
([F2,c5,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D1 : List StD := []
theorem b8_I1 : LevelN true b8_T 1 b8_D1 := by intro s h; cases h
theorem b8_C2x0:lv true b8_T b8_t 1 b8_D1 b8_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I2 : LevelN true b8_T 2 b8_D2 := levelStep b8_B b8_W b8_I1 (chunks 24 b8_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C2x0
  ))
theorem b8_C3x0:lv true b8_T b8_t 2 b8_D2 b8_D3 0:=lF (by decide +kernel)
theorem b8_C3x1:lv true b8_T b8_t 2 b8_D2 b8_D3 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := levelStep b8_B b8_W b8_I2 (chunks 24 b8_D3 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C3x0
  · exact b8_C3x1
  ))
theorem b8_C4x0:lv true b8_T b8_t 3 b8_D3 b8_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 24 b8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C4x0
  ))
theorem b8_C5x0:lv true b8_T b8_t 4 b8_D4 b8_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 24 b8_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  ))
theorem b8_L : LowN true b8_R b8_T 6 := lowSearch b8_B b8_I5 (by decide +kernel)
def b9_T : Nat := 0xfffffe80fffffe80fffffe80fffffe80
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0xffff,6,[0, 1, 2, 3]) := mkSlice (w:=0) b9_B b8_B b8_L (by decide +kernel)
def b9_Z : List SliceD := [(0xffff,6,[0, 1, 2, 3])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x17f0000017f0000017f0000017f00000000000000000000000000000000000000017e0000017e0000017e0000017e00000000000000000000000000000000000000168000001680000016800000168000000000000000000000000000000000000004800000048000000480000004800000000000000000000000000000000000000280000002800000028000000280))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := []
def b9_P : List Nat := [0]
noncomputable def b9_D6 : List StD := ([
([c7,b0,c5,a0,c0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D5 : List StD := []
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := by intro s h; cases h
theorem b9_C6x0:lv true b9_T b9_t 5 b9_D5 b9_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN true b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 24 b9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  ))
theorem b9_L : LowN true b9_R b9_T 7 := lowSearch b9_B b9_I6 (by decide +kernel)
def b10_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
def b10_Z : List SliceD := []
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  intro s h; cases h
def b10_C : List (Nat × List (Nat × Nat × Nat)) := []
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa800003fa800003fa800003fa80000000000000000000000000000000000005728c0005728c0005728c0005728c000000000000000000000000000000000000520c0000520c0000520c0000520c000000000000000000000000000000000000108c0000108c0000108c0000108c0000000000000000000000000000000000000a8400000a8400000a8400000a84000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := []
noncomputable def b10_D4 : List StD := ([
([c7,b0,c5,a0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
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
def b11_T : Nat := 0xf880f880f880f880f880f880f880f880
def b11_R : List Nat := [0, 1, 2, 3]
def b11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
def b11_Z : List SliceD := []
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  intro s h; cases h
def b11_C : List (Nat × List (Nat × Nat × Nat)) := []
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x78007800780078007800780078007800000000000000000000000000000000007080708070807080708070807080708000000000000000000000000000000000188018801880188018801880188018800000000000000000000000000000000008800880088008800880088008800880))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := [212]
def b11_P : List Nat := []
noncomputable def b11_D4 : List StD := ([
([c7,b0,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D3 : List StD := ([
([d1,c5,a0],0x1000),
([p6,c7,c5,a0],0x1000000),
([d1,c7,c5,a0],0x1000000),
([j8,b0,c5,a0],0x1000000),
([d1,b0,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
noncomputable def b11_D2 : List StD := ([
([d1,c5,a0],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D1 : List StD := []
theorem b11_I1 : LevelN true b11_T 1 b11_D1 := by intro s h; cases h
theorem b11_C2x0:lv true b11_T b11_t 1 b11_D1 b11_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I2 : LevelN true b11_T 2 b11_D2 := levelStep b11_B b11_W b11_I1 (chunks 24 b11_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C2x0
  ))
theorem b11_C3x0:lv true b11_T b11_t 2 b11_D2 b11_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I3 : LevelN true b11_T 3 b11_D3 := levelStep b11_B b11_W b11_I2 (chunks 24 b11_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C3x0
  ))
theorem b11_C4x0:lv true b11_T b11_t 3 b11_D3 b11_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I4 : LevelN true b11_T 4 b11_D4 := levelStep b11_B b11_W b11_I3 (chunks 24 b11_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C4x0
  ))
theorem b11_L : LowN true b11_R b11_T 5 := lowSearch b11_B b11_I4 (by decide +kernel)
def b12_T : Nat := 0xfeecf000feecf000feecf000feecf000
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN true b12_R b12_T (0x33333333,5,[0, 4, 2, 3]) := mkSlice (w:=0) b12_B b11_B b11_L (by decide +kernel)
def b12_Z : List SliceD := [(0x33333333,5,[0, 4, 2, 3])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xeec00000eec00000eec00000eec000000000000000000000000000000000000120cf000120cf000120cf000120cf000000000000000000000000000000000001020f0001020f0001020f0001020f00000000000000000000000000000000000044c3000044c3000044c3000044c30000000000000000000000000000000000002241000022410000224100002241000))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [0]
noncomputable def b12_D5 : List StD := ([
([c7,b0,c5,a0,c0],0x10000100010001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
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
def b13_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b13_R : List Nat := [0, 1, 2, 3]
def b13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
def b13_Z : List SliceD := []
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  intro s h; cases h
def b13_C : List (Nat × List (Nat × Nat × Nat)) := []
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x17001700170017001700170017001700000000000000000000000000000000000160016001600160016001600160016000000000000000000000000000000000004800480048004800480048004800480000000000000000000000000000000000280028002800280028002800280028))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := [212]
def b13_P : List Nat := []
noncomputable def b13_D4 : List StD := ([
([c7,b0,c5,a0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D3 : List StD := ([
([p9,c7,b0,a0],0x1000000),
([l4,c7,c5,a0],0x1000000),
([p7,b0,c5,a0],0x1000000),
([b0,c5,a0,h9],0x1000000),
([c7,c5,a0,g0],0x1000000),
([c7,b0,a0,e8],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
noncomputable def b13_D2 : List StD := ([
([c5,h9,g0],0x1000),
([b0,h9,e8],0x1000),
([c7,g0,e8],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D1 : List StD := []
theorem b13_I1 : LevelN true b13_T 1 b13_D1 := by intro s h; cases h
theorem b13_C2x0:lv true b13_T b13_t 1 b13_D1 b13_D2 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I2 : LevelN true b13_T 2 b13_D2 := levelStep b13_B b13_W b13_I1 (chunks 24 b13_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C2x0
  ))
theorem b13_C3x0:lv true b13_T b13_t 2 b13_D2 b13_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I3 : LevelN true b13_T 3 b13_D3 := levelStep b13_B b13_W b13_I2 (chunks 24 b13_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C3x0
  ))
theorem b13_C4x0:lv true b13_T b13_t 3 b13_D3 b13_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 24 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
theorem b13_L : LowN true b13_R b13_T 5 := lowSearch b13_B b13_I4 (by decide +kernel)
def b14_T : Nat := 0xfffffc80fffffc80fffffc80fffffc80
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b14_B b13_B b13_L (by decide +kernel)
def b14_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37f0000037f0000037f0000037f00000000000000000000000000000000000000037c0000037c0000037c0000037c0000000000000000000000000000000000000034800000348000003480000034800000000000000000000000000000000000000c8000000c8000000c8000000c800000000000000000000000000000000000000480000004800000048000000480))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D5 : List StD := ([
([c7,b0,c5,a0,c0],0x101010010001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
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
def b15_T : Nat := 0xfffce000fffce000fffce000fffce000
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,2,18)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x55555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) b15_B b8_B b8_L (by decide +kernel)
def b15_Z : List SliceD := [(0x55555555,6,[1, 2, 3, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x1ffc00001ffc00001ffc00001ffc000000000000000000000000000000000000031ce000031ce000031ce000031ce000000000000000000000000000000000000030e0000030e0000030e0000030e00000000000000000000000000000000000000c6000000c6000000c6000000c60000000000000000000000000000000000000042000000420000004200000042000))
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D6 : List StD := ([
([c7,b0,c5,a0,c0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D5 : List StD := []
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := by intro s h; cases h
theorem b15_C6x0:lv true b15_T b15_t 5 b15_D5 b15_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I6 : LevelN true b15_T 6 b15_D6 := levelStep b15_B b15_W b15_I5 (chunks 24 b15_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C6x0
  ))
theorem b15_L : LowN true b15_R b15_T 7 := lowSearch b15_B b15_I6 (by decide +kernel)
def b16_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b16_R : List Nat := [0, 1, 2]
def b16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
def b16_Z : List SliceD := []
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  intro s h; cases h
def b16_C : List (Nat × List (Nat × Nat × Nat)) := []
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := []
def b16_P : List Nat := []
noncomputable def b16_D3 : List StD := ([
([c7,b0,c5],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D2 : List StD := []
theorem b16_I2 : LevelN true b16_T 2 b16_D2 := by intro s h; cases h
theorem b16_C3x0:lv true b16_T b16_t 2 b16_D2 b16_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I3 : LevelN true b16_T 3 b16_D3 := levelStep b16_B b16_W b16_I2 (chunks 24 b16_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C3x0
  ))
theorem b16_L : LowN true b16_R b16_T 4 := lowSearch b16_B b16_I3 (by decide +kernel)
def b17_T : Nat := 0xfefef800fefef800fefef800fefef800
def b17_R : List Nat := [0, 1, 2, 3, 4]
def b17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,1,17)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN true b17_R b17_T (0x55555555,4,[1, 3, 2, 4]) := mkSlice (w:=0) b17_B b1_B b1_L (by decide +kernel)
theorem b17_S1 : SliceN true b17_R b17_T (0x33333333,4,[0, 3, 2, 4]) := mkSlice (w:=0) b17_B b1_B b1_L (by decide +kernel)
theorem b17_S2 : SliceN true b17_R b17_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b17_B b16_B b16_L (by decide +kernel)
def b17_Z : List SliceD := [(0x55555555,4,[1, 3, 2, 4]),(0x33333333,4,[0, 3, 2, 4]),(0xf000f00,4,[0, 1, 4])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN true b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,b17_S1,b17_S2,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def b17_t : Tabs := (b17_C.map (mkCut true b17_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x6fe000006fe000006fe000006fe0000000000000000000000000000000000000006f8000006f8000006f8000006f800000000000000000000000000000000001010780010107800101078001010780000000000000000000000000000000000040418000404180004041800040418000000000000000000000000000000000002020800020208000202080002020800))
theorem b17_W : TabsP true b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := [0,1,2,212]
def b17_P : List Nat := []
noncomputable def b17_D6 : List StD := ([
([c7,b0,c5,a0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D5 : List StD := ([
([k4,c7,b0,c5,c0],0x10000000000),
([n0,c7,b0,c5,a0,c0],0x1000000000000000),
([v3,c7,b0,c5,a0,c0],0x1000000000000000),
([c7,b0,d4,c5,a0,c0],0x1000000000000000),
([c7,b0,c5,a0,c0,d8],0x1000000000000000),
([c7,b0,c5,a0,c0,d3],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
noncomputable def b17_D4 : List StD := ([
([F5,c7,b0,c5,c0],0x10000000000),
([c7,F7,b0,c5,c0],0x10000000000),
([F4,c7,c5,a0,c0],0x10000000000),
([F6,b0,c5,a0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D3 : List StD := []
theorem b17_I3 : LevelN true b17_T 3 b17_D3 := by intro s h; cases h
theorem b17_C4x0:lv true b17_T b17_t 3 b17_D3 b17_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I4 : LevelN true b17_T 4 b17_D4 := levelStep b17_B b17_W b17_I3 (chunks 24 b17_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C4x0
  ))
theorem b17_C5x0:lv true b17_T b17_t 4 b17_D4 b17_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I5 : LevelN true b17_T 5 b17_D5 := levelStep b17_B b17_W b17_I4 (chunks 24 b17_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C5x0
  ))
theorem b17_C6x0:lv true b17_T b17_t 5 b17_D5 b17_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I6 : LevelN true b17_T 6 b17_D6 := levelStep b17_B b17_W b17_I5 (chunks 24 b17_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C6x0
  ))
theorem b17_L : LowN true b17_R b17_T 7 := lowSearch b17_B b17_I6 (by decide +kernel)
def b18_T : Nat := 0xfffffff0fffcfff0ffffee8088888080
def b18_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,33,41),(4,3,19),(5,9,41),(6,4,68)]
theorem b18_B : baseOK b18_T b18_R b18_E = true := by decide +kernel
theorem b18_S0 : SliceN true b18_R b18_T (0x55555555555555555555555555555555,8,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b18_B b2_B b2_L (by decide +kernel)
theorem b18_S1 : SliceN true b18_R b18_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 5, 6, 3, 2, 4]) := mkSlice (w:=1) b18_B b3_B b3_L (by decide +kernel)
theorem b18_S2 : SliceN true b18_R b18_T (0x44444444444444444444444444444444,5,[2, 3, 4, 5, 6]) := mkSlice (w:=2) b18_B b4_B b4_L (by decide +kernel)
theorem b18_S3 : SliceN true b18_R b18_T (0x22222222222222222222222222222222,5,[2, 4, 3, 5, 6]) := mkSlice (w:=1) b18_B b5_B b5_L (by decide +kernel)
theorem b18_S4 : SliceN true b18_R b18_T (0x550055005500550055005500550055,5,[1, 2, 5, 4, 6]) := mkSlice (w:=0) b18_B b6_B b6_L (by decide +kernel)
theorem b18_S5 : SliceN true b18_R b18_T (0xaa00aa00aa00aa00aa00aa00aa00aa,5,[5, 6, 1, 2, 4]) := mkSlice (w:=1) b18_B b5_B b5_L (by decide +kernel)
theorem b18_S6 : SliceN true b18_R b18_T (0xaaaaaaaa00000000aaaaaaaa,5,[3, 4, 2, 1, 6]) := mkSlice (w:=1) b18_B b5_B b5_L (by decide +kernel)
theorem b18_S7 : SliceN true b18_R b18_T (0x3030303030303030303030303030303,5,[0, 4, 6, 3, 5]) := mkSlice (w:=0) b18_B b6_B b6_L (by decide +kernel)
theorem b18_S8 : SliceN true b18_R b18_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 5, 6, 3, 4]) := mkSlice (w:=2) b18_B b4_B b4_L (by decide +kernel)
theorem b18_S9 : SliceN true b18_R b18_T (0xcc00cc00cc00cc00cc00cc00cc00cc,5,[5, 0, 6, 2, 4]) := mkSlice (w:=2) b18_B b4_B b4_L (by decide +kernel)
theorem b18_S10 : SliceN true b18_R b18_T (0xcccc0000cccc0000cccc0000cccc,5,[0, 5, 6, 3, 2]) := mkSlice (w:=2) b18_B b5_B b5_L (by decide +kernel)
theorem b18_S11 : SliceN true b18_R b18_T (0x33333333000000003333333300000000,5,[0, 2, 6, 3, 4]) := mkSlice (w:=32) b18_B b7_B b7_L (by decide +kernel)
theorem b18_S12 : SliceN true b18_R b18_T (0xcccccccc00000000cccccccc,5,[3, 2, 4, 0, 6]) := mkSlice (w:=2) b18_B b4_B b4_L (by decide +kernel)
theorem b18_S13 : SliceN true b18_R b18_T (0xcccccccccccccccc,5,[2, 3, 4, 5, 0]) := mkSlice (w:=2) b18_B b5_B b5_L (by decide +kernel)
theorem b18_S14 : SliceN true b18_R b18_T (0xf000f000f000f000f000f000f000f00,7,[0, 1, 4, 5, 6]) := mkSlice (w:=8) b18_B b9_B b9_L (by decide +kernel)
theorem b18_S15 : SliceN true b18_R b18_T (0xf0f00000f0f00000f0f00000f0f0000,5,[0, 3, 6, 1, 5]) := mkSlice (w:=16) b18_B b7_B b7_L (by decide +kernel)
theorem b18_S16 : SliceN true b18_R b18_T (0xf0f0f0f0f0f0f0f,5,[3, 0, 1, 4, 5]) := mkSlice (w:=0) b18_B b10_B b10_L (by decide +kernel)
theorem b18_S17 : SliceN true b18_R b18_T (0xf0f0f0f0f0f0f0f0,6,[3, 4, 0, 1, 5]) := mkSlice (w:=4) b18_B b12_B b12_L (by decide +kernel)
theorem b18_S18 : SliceN true b18_R b18_T (0xff000000ff000000ff000000ff0000,5,[0, 2, 6, 1, 5]) := mkSlice (w:=16) b18_B b7_B b7_L (by decide +kernel)
theorem b18_S19 : SliceN true b18_R b18_T (0xff000000ff000000ff000000ff00,6,[2, 0, 1, 5, 6]) := mkSlice (w:=8) b18_B b14_B b14_L (by decide +kernel)
theorem b18_S20 : SliceN true b18_R b18_T (0xff00ff00ff00ff00,7,[2, 4, 0, 1, 5]) := mkSlice (w:=8) b18_B b15_B b15_L (by decide +kernel)
theorem b18_S21 : SliceN true b18_R b18_T (0xffff000000000000ffff00000000,7,[0, 1, 6, 2, 3]) := mkSlice (w:=32) b18_B b17_B b17_L (by decide +kernel)
theorem b18_S22 : SliceN true b18_R b18_T (0xffffffff00000000,6,[2, 0, 1, 3, 4]) := mkSlice (w:=32) b18_B b14_B b14_L (by decide +kernel)
def b18_Z : List SliceD := [(0x55555555555555555555555555555555,8,[1, 2, 3, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 5, 6, 3, 2, 4]),(0x44444444444444444444444444444444,5,[2, 3, 4, 5, 6]),(0x22222222222222222222222222222222,5,[2, 4, 3, 5, 6]),(0x550055005500550055005500550055,5,[1, 2, 5, 4, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[5, 6, 1, 2, 4]),(0xaaaaaaaa00000000aaaaaaaa,5,[3, 4, 2, 1, 6]),(0x3030303030303030303030303030303,5,[0, 4, 6, 3, 5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0, 5, 6, 3, 4]),(0xcc00cc00cc00cc00cc00cc00cc00cc,5,[5, 0, 6, 2, 4]),(0xcccc0000cccc0000cccc0000cccc,5,[0, 5, 6, 3, 2]),(0x33333333000000003333333300000000,5,[0, 2, 6, 3, 4]),(0xcccccccc00000000cccccccc,5,[3, 2, 4, 0, 6]),(0xcccccccccccccccc,5,[2, 3, 4, 5, 0]),(0xf000f000f000f000f000f000f000f00,7,[0, 1, 4, 5, 6]),(0xf0f00000f0f00000f0f00000f0f0000,5,[0, 3, 6, 1, 5]),(0xf0f0f0f0f0f0f0f,5,[3, 0, 1, 4, 5]),(0xf0f0f0f0f0f0f0f0,6,[3, 4, 0, 1, 5]),(0xff000000ff000000ff000000ff0000,5,[0, 2, 6, 1, 5]),(0xff000000ff000000ff000000ff00,6,[2, 0, 1, 5, 6]),(0xff00ff00ff00ff00,7,[2, 4, 0, 1, 5]),(0xffff000000000000ffff00000000,7,[0, 1, 6, 2, 3]),(0xffffffff00000000,6,[2, 0, 1, 3, 4])]
theorem b18_Y : ∀ s ∈ b18_Z, SliceN true b18_R b18_T s := by
  unfold b18_Z
  simp only [List.forall_mem_cons]
  exact ⟨b18_S0,b18_S1,b18_S2,b18_S3,b18_S4,b18_S5,b18_S6,b18_S7,b18_S8,b18_S9,b18_S10,b18_S11,b18_S12,b18_S13,b18_S14,b18_S15,b18_S16,b18_S17,b18_S18,b18_S19,b18_S20,b18_S21,b18_S22,by simp⟩
def b18_C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(14,[]),(3,[]),(21,[]),(2,[]),(20,[]),(13,[]),(10,[]),(6,[]),(4,[]),(7,[]),(9,[]),(0,[]),(1,[]),(14,[(1,0,4)]),(21,[(1,0,2)]),(14,[(2,0,4)]),(21,[(2,0,2)]),(1,[(1,0,4)]),(21,[(1,1,3)]),(0,[(2,0,1)]),(8,[]),(21,[(2,1,3)]),(18,[]),(11,[]),(19,[]),(12,[]),(5,[]),(1,[(1,0,5)]),(0,[(2,0,3)]),(20,[(3,1,3)]),(0,[(0,0,4)]),(14,[(0,1,3)]),(22,[]),(20,[(0,3,4)]),(14,[(3,1,3)]),(1,[(1,0,2)]),(21,[(1,1,2)]),(0,[(2,0,5)]),(21,[(2,1,2)]),(0,[(1,1,3)]),(1,[(1,4,5)]),(0,[(3,1,4)]),(0,[(1,1,5)]),(1,[(1,2,4)]),(21,[(1,2,3)]),(0,[(1,3,5)]),(1,[(1,2,5)]),(15,[]),(0,[(2,4,5)]),(14,[(2,3,4)]),(20,[(1,1,3)]),(20,[(3,3,4)]),(16,[]),(14,[(1,1,4)]),(1,[(1,0,2),(3,4,6)]),(22,[(3,0,2)]),(20,[(2,3,4)]),(20,[(1,0,4)]),(19,[(1,0,3)]),(20,[(0,1,3)])]
def b18_t : Tabs := (b18_C.map (mkCut true b18_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(62,0)],0x200000000000000000000000000000000000000000000000000000000117077747f70000000000000000000000000000000000000000000000000000300000000117077776e000000000000000000000000000000000000000000000f0000000c0000117f6600080800000000000000000000000000000000000000000f0003000f0000116e000008000000000000000000000000000000000000000000f0003000f000010680000080800000000000000000000000000000000000000030000c003000004480888880800000000000000000000000000000000000000010000400100000228088888080))
theorem b18_W : TabsP true b18_R b18_T b18_t := ⟨cutsGood b18_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b18_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,212]
def b18_P : List Nat := [12,13,48,26,17,21,34,27,15,24,23,37,30,39,33,14,16,45,28,25,29,31,51,32,46,47,35,54,60,43,44,52,53,55,59,18,20,36,38,49,56,57,58,19,22,40,41,42,50]
noncomputable def b18_D10 : List StD := ([
([c7,b0,c5,a0,c0,c6,c8],0x1000000000000000012012012012012012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D9 : List StD := ([
([l6,b0,c5,a0,c0,c6,c8],0x100050000029029000505002901010100101),
([b0,c5,a0,c0,c6,c8,c9],0x101020020019000002002802800200190190028),
([v4,c7,b0,c5,a0,c0,c6,c8],0x10001e0000000001e01e00004f04f000000000012),
([v5,c7,b0,c5,a0,c0,c6,c8],0x100000000000000046900000580458000001f01f012),
([j9,c7,b0,c5,a0,c0,c6,c8],0x100001d0001d0001b2c0000002d0002d02d0000000012),
([k4,c7,b0,c5,a0,c0,c6,c8],0x1000000000000000000000180000002c012),
([u9,c7,b0,c5,a0,c0,c6,c8],0x10005d00000000060600004d04d000000000012),
([t8,c7,b0,c5,a0,c0,c6,c8],0x1000000000000000000000468000000012),
([j1,c7,b0,c5,a0,c0,c6,c8],0x10001b0000000004000001801b0000040000012),
([j7,c7,b0,c5,a0,c0,c6,c8],0x100003b000600063b0000060000000000060012),
([c7,d5,b0,c5,a0,c0,c6,c8],0x10001a1b2c000000000000001a01b000000000012),
([c7,d0,b0,c5,a0,c0,c6,c8],0x10000381f70001f00038040004001f000380002e0002e02e0012),
([c7,b0,c5,e5,a0,c0,c6,c8],0x10005c000000000000000000004c04c001200),
([c7,b0,c5,d6,a0,c0,c6,c8],0x1000000000000000000000000001200),
([c7,b0,c5,a0,c0,d3,c6,c8],0x100000002c00006006002c000000602b0012002b062b0),
([c7,b0,c5,a0,c0,e0,c6,c8],0x10000000000000000000000001200005e5f),
([c7,b0,c5,a0,c0,c6,c8,d2],0x100400001c0000060060600001c401c006012004e04e0060),
([c7,b0,c5,a0,c0,c6,c8,g7],0x10000002a0000000000002a02a00012003e3f03e3f0003e3f),
([c7,b0,c5,a0,c0,c6,c8,d7],0x10000000000030000030000030393a00000393a0393a)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D8 : List StD := ([
([v7,c7,b0,a0,c0,c6,c8],0x1000459003c03c00400004a04a03c0000000),
([c7,b0,q2,a0,c0,c6,c8],0x10001b00000000040000018018000),
([c7,b0,a0,d9,c0,c6,c8],0x10001b4b000000000401b4b00000000),
([v5,j7,c7,b0,c5,a0,c0,c8],0x1000000000000000000000000001f00),
([j7,c7,d0,b0,c5,a0,c0,c8],0x10000000000000000000000000000),
([k4,j1,c7,b0,c5,c0,c6,c8],0x1000000000000000000000000002c00),
([j1,c7,d5,b0,c5,c0,c6,c8],0x10000000000000000000000000000),
([l6,j9,b0,c5,a0,c0,c6,c8],0x100050000000005050001d05000290500000002d),
([l6,j7,b0,c5,a0,c0,c6,c8],0x1000000000000500000505002900000000),
([H0,c7,b0,c5,a0,c0,c6,c8],0x10000000000001a030001d000000000000),
([H4,c7,b0,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([H1,c7,b0,c5,a0,c0,c6,c8],0x10000000000001e0000700000070030000),
([G7,c7,b0,c5,a0,c0,c6,c8],0x100300000000001e01e000000000000000),
([G4,c7,b0,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([G1,c7,b0,c5,a0,c0,c6,c8],0x100000000000000000000001d0030000),
([F8,c7,b0,c5,a0,c0,c6,c8],0x100040000000000000000000000000),
([H5,c7,b0,c5,a0,c0,c6,c8],0x1003040000000001c01c0001d000000000000),
([I3,c7,b0,c5,a0,c0,c6,c8],0x100000000003000000000000000000),
([I5,c7,b0,c5,a0,c0,c6,c8],0x100000000000000005a000000000000),
([G5,c7,b0,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([v6,c7,b0,c5,a0,c0,c6,c8],0x10000003800000000001800000070030000),
([H8,c7,b0,c5,a0,c0,c6,c8],0x100000000000040000000000000000),
([I2,c7,b0,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([v8,c7,b0,c5,a0,c0,c6,c8],0x1000000000000000000000000000012),
([G2,c7,b0,c5,a0,c0,c6,c8],0x101a000000000000000480000001a001a0000),
([c7,I0,b0,c5,a0,c0,c6,c8],0x10000000000000404000040000000000),
([c7,n4,b0,c5,a0,c0,c6,c8],0x100000000000000007003000000000012),
([c7,H2,b0,c5,a0,c0,c6,c8],0x10000003b000000000048003000018000000),
([c7,g4,b0,c5,a0,c0,c6,c8],0x10001a0000000001a0301b00000000000000),
([l6,d0,b0,c5,a0,c0,c6,c8],0x100000000000050000700500290500000002e),
([c7,I1,b0,c5,a0,c0,c6,c8],0x100000000000000000030000000000),
([c7,q3,b0,c5,a0,c0,c6,c8],0x1000000000003d0030000000003d000000),
([c7,b0,G6,c5,a0,c0,c6,c8],0x107000000000070030000000007000000),
([c7,b0,H9,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([j1,c7,b0,q2,a0,c0,c6,c8],0x100000000000000000000000400000),
([c7,b0,c5,G0,a0,c0,c6,c8],0x10000000001a0000000000000000000),
([c7,b0,c5,m7,a0,c0,c6,c8],0x100000000030000000000000000000),
([c7,b0,c5,G8,a0,c0,c6,c8],0x100000001d00000000000000018000000),
([c7,b0,c5,n5,a0,c0,c6,c8],0x1000000302f003000000000000018000000),
([c7,b0,c5,a0,k6,c0,c6,c8],0x1000000000000000000000000012000),
([c7,b0,d6,a0,d9,c0,c6,c8],0x10001b000000005b001b000000000000000),
([c7,b0,c5,a0,c0,H6,c6,c8],0x1000000000000000001e001e000000000),
([v4,c7,b0,c5,a0,c0,c6,d2],0x10000000000000000000000000000),
([c7,b0,c5,a0,c0,F9,c6,c8],0x100000000000000060000000000000),
([c7,b0,c5,a0,c0,G3,c6,c8],0x100300304000000000000000001d00018000),
([c7,b0,c5,a0,c0,g8,c6,c8],0x1002f002f01a0000000003000000002f000000),
([j9,c7,b0,c5,a0,d3,c6,c8],0x10000000000000000000000000000),
([l6,b0,c5,a0,c0,d3,c6,c8],0x10005000500000002900005005000000000),
([c7,b0,c5,a0,c0,H7,c6,c8],0x10000001a000000000001e00000000000),
([c7,b0,c5,a0,c0,k0,c6,c8],0x1070700003000000000001c000007000000),
([c7,b0,c5,a0,c0,I4,c6,c8],0x100000030000000000000000000000),
([c7,b0,c5,a0,c0,c6,c8,G9],0x10000000000000000001c000001d00000),
([c7,b0,c5,a0,c0,c6,c8,H3],0x100001a01e00000000000001a0000000000),
([j9,b0,c5,a0,c0,c6,c8,c9],0x102d00000190000000000001901900001d01900180280),
([j7,b0,c5,a0,c0,c6,c8,c9],0x1000000000000000000190000000190180280),
([d0,b0,c5,a0,c0,c6,c8,c9],0x102e000000000000000001900000700190180280),
([b0,c5,a0,c0,d3,c6,c8,c9],0x100002b00190000000018002b000280002b0019001900),
([c7,b0,c5,a0,c0,c6,c8,f9],0x10000301c000700000000001c00000700000),
([v7,c7,b0,a0,c0,c6,c8,d2],0x1004000000000004000000000000000),
([c7,b0,k5,a0,c0,c6,c8,d2],0x1004000000000000000040000000000),
([c7,b0,c5,a0,c0,c6,c8,n6],0x100000000000000000040000000000),
([v6,c7,d0,b0,c5,a0,c0,c6,c8],0x1000000000000000000000000000000000000),
([c7,d0,b0,c5,a0,c0,c6,c8,f9],0x10000000000000000001c00000000001c00000000),
([j9,c7,b0,c5,a0,c0,c6,c8,g7],0x100000000000000000002a00000000000000000),
([j7,c7,b0,c5,a0,c0,c6,c8,g7],0x10000000000000000002a000000000001a0000000),
([c7,d0,b0,c5,a0,c0,c6,c8,g7],0x10000000000000000002a00004900000000000000),
([c7,b0,c5,a0,c0,d3,c6,c8,g7],0x100004900000000000000000000002a0000000000),
([v8,c7,b0,c5,a0,c0,c6,c8,d7],0x10000000000000000300000000000000000000393a),
([c7,q3,b0,c5,a0,c0,c6,c8,d7],0x1000003d00000000000300000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
noncomputable def b18_D7 : List StD := ([
([k4,c7,b0,q2,c0,c6,c8],0x100000000000180000000000),
([c7,b0,c5,a0,c0,c6,k8],0x1000000000000000000000),
([c7,b0,c5,a0,k7,c6,c8],0x1000000000000000000000),
([b0,c5,a0,c0,c6,c9,f9],0x10000000000000000001f000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b18_P b18_d 900 p.2 b18_d)
def b18_D6 : List StD := []
theorem b18_I6 : LevelN true b18_T 6 b18_D6 := by intro s h; cases h
theorem b18_C7x0:lv true b18_T b18_t 6 b18_D6 b18_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I7 : LevelN true b18_T 7 b18_D7 := levelStep b18_B b18_W b18_I6 (chunks 24 b18_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C7x0
  ))
theorem b18_C8x0:lv true b18_T b18_t 7 b18_D7 b18_D8 0:=lF (by decide +kernel)
theorem b18_C8x1:lv true b18_T b18_t 7 b18_D7 b18_D8 1:=lF (by decide +kernel)
theorem b18_C8x2:lv true b18_T b18_t 7 b18_D7 b18_D8 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b18_I8 : LevelN true b18_T 8 b18_D8 := levelStep b18_B b18_W b18_I7 (chunks 24 b18_D8 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b18_C8x0
  · exact b18_C8x1
  · exact b18_C8x2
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
def b19_T : Nat := 0xffffeeeefff0eac0ffffeeeefff0eac0
def b19_R : List Nat := [0, 1, 2, 3, 4, 5]
def b19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,4,20),(5,1,33)]
theorem b19_B : baseOK b19_T b19_R b19_E = true := by decide +kernel
theorem b19_S0 : SliceN true b19_R b19_T (0xffff0000ffff,5,[2, 3, 5, 0, 1]) := mkSlice (w:=0) b19_B b5_B b5_L (by decide +kernel)
theorem b19_S1 : SliceN true b19_R b19_T (0xffffffff,5,[0, 1, 4, 2, 3]) := mkSlice (w:=0) b19_B b5_B b5_L (by decide +kernel)
def b19_Z : List SliceD := [(0xffff0000ffff,5,[2, 3, 5, 0, 1]),(0xffffffff,5,[0, 1, 4, 2, 3])]
theorem b19_Y : ∀ s ∈ b19_Z, SliceN true b19_R b19_T s := by
  unfold b19_Z
  simp only [List.forall_mem_cons]
  exact ⟨b19_S0,b19_S1,by simp⟩
def b19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b19_t : Tabs := (b19_C.map (mkCut true b19_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0xf042e00000000000f042e00000000000000000000000000000000000000001111000e153000001111000e1530000000000000000000000000000000000000001100000f102a00001100000f102a00000000000000000000000000000000000001000000f042c00001000000f042c00000000000000000000000000000000000004444003040c000004444003040c0000000000000000000000000000000000000222200102a400000222200102a40))
theorem b19_W : TabsP true b19_R b19_T b19_t := ⟨cutsGood b19_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b19_d : List Nat := []
def b19_P : List Nat := [0,1]
noncomputable def b19_D6 : List StD := ([
([c7,b0,c5,a0,c0,c6],0x10020020000100001000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b19_P b19_d 900 p.2 b19_d)
def b19_D5 : List StD := []
theorem b19_I5 : LevelN true b19_T 5 b19_D5 := by intro s h; cases h
theorem b19_C6x0:lv true b19_T b19_t 5 b19_D5 b19_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b19_I6 : LevelN true b19_T 6 b19_D6 := levelStep b19_B b19_W b19_I5 (chunks 24 b19_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b19_C6x0
  ))
theorem b19_L : LowN true b19_R b19_T 7 := lowSearch b19_B b19_I6 (by decide +kernel)
def b20_T : Nat := 0xfff8fef0ffc80000fff8fef0ffc80000
def b20_R : List Nat := [0, 1, 2, 3, 4, 5]
def b20_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,18,22),(3,16,24),(4,3,19),(5,4,36)]
theorem b20_B : baseOK b20_T b20_R b20_E = true := by decide +kernel
theorem b20_S0 : SliceN true b20_R b20_T (0x5555555555555555,6,[1, 2, 3, 4, 5]) := mkSlice (w:=0) b20_B b0_B b0_L (by decide +kernel)
theorem b20_S1 : SliceN true b20_R b20_T (0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]) := mkSlice (w:=1) b20_B b5_B b5_L (by decide +kernel)
theorem b20_S2 : SliceN true b20_R b20_T (0xffff0000ffff0000,5,[0, 5, 2, 1, 3]) := mkSlice (w:=16) b20_B b7_B b7_L (by decide +kernel)
theorem b20_S3 : SliceN true b20_R b20_T (0xffffffff00000000,7,[0, 1, 4, 3, 2]) := mkSlice (w:=32) b20_B b9_B b9_L (by decide +kernel)
theorem b20_S4 : SliceN true b20_R b20_T (0x2222222222222222,4,[2, 4, 3, 5]) := mkSlice (w:=1) b20_B b1_B b1_L (by decide +kernel)
theorem b20_S5 : SliceN true b20_R b20_T (0xa0a0a0a0a0a0a0a,4,[1, 5, 3, 4]) := mkSlice (w:=1) b20_B b1_B b1_L (by decide +kernel)
theorem b20_S6 : SliceN true b20_R b20_T (0xc0c0c0c0c0c0c0c,4,[0, 5, 3, 4]) := mkSlice (w:=2) b20_B b1_B b1_L (by decide +kernel)
theorem b20_S7 : SliceN true b20_R b20_T (0xcc00cc00cc00cc,4,[0, 5, 2, 4]) := mkSlice (w:=2) b20_B b1_B b1_L (by decide +kernel)
theorem b20_S8 : SliceN true b20_R b20_T (0xf0f0f0f00000000,6,[0, 1, 4, 3]) := mkSlice (w:=32) b20_B b8_B b8_L (by decide +kernel)
theorem b20_S9 : SliceN true b20_R b20_T (0xff000000ff0000,4,[0, 5, 2, 1]) := mkSlice (w:=16) b20_B b1_B b1_L (by decide +kernel)
def b20_Z : List SliceD := [(0x5555555555555555,6,[1, 2, 3, 4, 5]),(0xaaaaaaaaaaaaaaaa,5,[1, 2, 3, 5, 4]),(0xffff0000ffff0000,5,[0, 5, 2, 1, 3]),(0xffffffff00000000,7,[0, 1, 4, 3, 2]),(0x2222222222222222,4,[2, 4, 3, 5]),(0xa0a0a0a0a0a0a0a,4,[1, 5, 3, 4]),(0xc0c0c0c0c0c0c0c,4,[0, 5, 3, 4]),(0xcc00cc00cc00cc,4,[0, 5, 2, 4]),(0xf0f0f0f00000000,6,[0, 1, 4, 3]),(0xff000000ff0000,4,[0, 5, 2, 1])]
theorem b20_Y : ∀ s ∈ b20_Z, SliceN true b20_R b20_T s := by
  unfold b20_Z
  simp only [List.forall_mem_cons]
  exact ⟨b20_S0,b20_S1,b20_S2,b20_S3,b20_S4,b20_S5,b20_S6,b20_S7,b20_S8,b20_S9,by simp⟩
def b20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(6,[]),(4,[]),(7,[]),(0,[]),(2,[]),(9,[]),(5,[]),(8,[]),(8,[(0,1,2)]),(8,[(0,2,3)]),(8,[(2,2,3)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(3,[(1,0,3)]),(3,[(3,0,3)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(8,[(0,1,3)]),(3,[(1,1,3)]),(8,[(2,1,3)]),(3,[(3,1,3)]),(3,[(1,1,2)]),(8,[(2,1,2)]),(3,[(3,1,2)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(3,[(1,1,3),(0,2,5)]),(8,[(0,2,3),(2,1,4)]),(8,[(1,2,3),(0,1,4)]),(8,[(3,2,3),(2,2,3)])]
def b20_t : Tabs := (b20_C.map (mkCut true b20_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,6),(8,0)],0x6000f000000ff0006000f000000000000000000000000000000000000000001c042c00dc8000001c042c00dc80000000000000000000000000000000000000030fef0000000000030fef0000000000000000000000000000000000000000001080030ffc8000001080030ffc800000000000000000000000000000000000007000e0037c8000007000e0037c8000000000000000000000000000000000000007010f003480000007010f003480000000000000000000000000000000000000018043000c800000018043000c800000000000000000000000000000000000000080210004800000008021000480000))
theorem b20_W : TabsP true b20_R b20_T b20_t := ⟨cutsGood b20_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b20_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,212]
def b20_P : List Nat := [18,23,25,26,27,19,24,28,29,30,12,13,14,15,16,17,20,21,22]
noncomputable def b20_D8 : List StD := ([
([c7,b0,c5,a0,c0,c6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D7 : List StD := ([
([j9,c7,b0,c5,a0,c0,c6],0x1000000000000002002000200),
([k4,c7,b0,c5,a0,c0,c6],0x1000000000000004004000400),
([l4,c7,b0,c5,a0,c0,c6],0x100000000000000290000000),
([v9,c7,b0,c5,a0,c0,c6],0x1000000000000000000000),
([j1,c7,b0,c5,a0,c0,c6],0x100000000000000002a00000),
([n0,c7,b0,c5,a0,c0,c6],0x100000007000000000700000),
([j8,c7,b0,c5,a0,c0,c6],0x100000000000000001c00000),
([p8,c7,b0,c5,a0,c0,c6],0x100000000000000001e00000),
([v3,c7,b0,c5,a0,c0,c6],0x100000000000000002800000),
([c7,d5,b0,c5,a0,c0,c6],0x1000000000001000100000100),
([c7,f6,b0,c5,a0,c0,c6],0x1000000000000000000000),
([c7,b0,d4,c5,a0,c0,c6],0x100000001b00000000000000),
([c7,b0,c5,j2,a0,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,h9,c0,c6],0x1001d0000000000000000000),
([c7,b0,c5,a0,g0,c0,c6],0x100600000000060000000000),
([c7,b0,c5,a0,c0,d8,c6],0x101f00000000000000000000),
([c7,b0,c5,a0,c0,d3,c6],0x102b00000000000000000000),
([c7,b0,c5,a0,c0,i0,c6],0x1030000000300000000000030)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D6 : List StD := ([
([J7,c7,b0,c5,a0,c0],0x1000000000000000),
([J2,c7,b0,c5,a0,c0],0x1000000000000000),
([k4,v9,c7,b0,c5,c6],0x1000001a0000000000),
([j9,n0,c7,c5,a0,c6],0x1000000000000000),
([J1,c7,b0,c5,a0,c6],0x1000000000000000),
([c7,b0,c5,a0,n7,c6],0x105000000500000000),
([l4,j1,c7,c5,c0,c6],0x1000000000000000),
([J6,c7,c5,a0,c0,c6],0x100000000001800000),
([J9,c7,c5,a0,c0,c6],0x1000000000000000),
([v1,b0,c5,a0,c0,c6],0x1000000000000000),
([J8,b0,c5,a0,c0,c6],0x1000000000000000),
([c7,q4,c5,a0,c0,c6],0x100000000000000190),
([J3,b0,c5,a0,c0,c6],0x1000000000000000),
([J4,b0,c5,a0,c0,c6],0x1000000000000000),
([b0,q1,c5,a0,c0,c6],0x1000000000000000),
([c7,b0,l5,a0,c0,c6],0x1000000000000000),
([b0,c5,a0,J5,c0,c6],0x1000000000000000),
([c7,c5,a0,n8,c0,c6],0x1000000000000000),
([c7,b0,a0,g9,c0,c6],0x1000000000000000),
([c7,f6,c5,a0,d3,c6],0x1000000000000000),
([n0,j8,c7,c5,a0,c0,c6],0x1000000000000000000000),
([c7,I8,b0,c5,a0,c0,c6],0x1000000000000000000000),
([c7,b0,I6,c5,a0,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,I7,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,J0,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,I9,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,n7,c0,c6],0x1000000000000000000000),
([c7,b0,c5,a0,l7,c0,c6],0x1000000000000000000000),
([j8,c7,c5,a0,g0,c0,c6],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D5 : List StD := ([
([w1,c7,c5,a0,c6],0x10000000000),
([w0,c7,b0,c5,a0,n7],0x1000000000000000),
([w0,c7,b0,c5,a0,c0],0x1000000000000000),
([j8,c7,c5,a0,n7,c6],0x1000000000000000),
([K0,b0,l5,a0,c0,c6],0x1000000000000000),
([K2,b0,a0,g9,c0,c6],0x1000000000000000),
([b0,a0,g9,K1,c0,c6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
noncomputable def b20_D4 : List StD := ([
([w1,K3,c5,a0,c6],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b20_P b20_d 900 p.2 b20_d)
def b20_D3 : List StD := []
theorem b20_I3 : LevelN true b20_T 3 b20_D3 := by intro s h; cases h
theorem b20_C4x0:lv true b20_T b20_t 3 b20_D3 b20_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I4 : LevelN true b20_T 4 b20_D4 := levelStep b20_B b20_W b20_I3 (chunks 24 b20_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C4x0
  ))
theorem b20_C5x0:lv true b20_T b20_t 4 b20_D4 b20_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I5 : LevelN true b20_T 5 b20_D5 := levelStep b20_B b20_W b20_I4 (chunks 24 b20_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C5x0
  ))
theorem b20_C6x0:lv true b20_T b20_t 5 b20_D5 b20_D6 0:=lF (by decide +kernel)
theorem b20_C6x1:lv true b20_T b20_t 5 b20_D5 b20_D6 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I6 : LevelN true b20_T 6 b20_D6 := levelStep b20_B b20_W b20_I5 (chunks 24 b20_D6 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C6x0
  · exact b20_C6x1
  ))
theorem b20_C7x0:lv true b20_T b20_t 6 b20_D6 b20_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I7 : LevelN true b20_T 7 b20_D7 := levelStep b20_B b20_W b20_I6 (chunks 24 b20_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C7x0
  ))
theorem b20_C8x0:lv true b20_T b20_t 7 b20_D7 b20_D8 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b20_I8 : LevelN true b20_T 8 b20_D8 := levelStep b20_B b20_W b20_I7 (chunks 24 b20_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b20_C8x0
  ))
theorem b20_L : LowN true b20_R b20_T 9 := lowSearch b20_B b20_I8 (by decide +kernel)
def b21_T : Nat := 0xfff8fcf8ff880000fff8fcf8ff880000
def b21_R : List Nat := [0, 1, 2, 3, 4, 5]
def b21_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,32,36),(3,16,24),(4,3,19),(5,3,35)]
theorem b21_B : baseOK b21_T b21_R b21_E = true := by decide +kernel
theorem b21_S0 : SliceN true b21_R b21_T (0xcccccccccccccccc,5,[2, 0, 3, 4, 5]) := mkSlice (w:=2) b21_B b4_B b4_L (by decide +kernel)
theorem b21_S1 : SliceN true b21_R b21_T (0xffffffff00000000,5,[0, 4, 3, 1, 2]) := mkSlice (w:=32) b21_B b7_B b7_L (by decide +kernel)
theorem b21_S2 : SliceN true b21_R b21_T (0xaa00aa00aa00aa,4,[2, 4, 1, 5]) := mkSlice (w:=1) b21_B b1_B b1_L (by decide +kernel)
def b21_Z : List SliceD := [(0xcccccccccccccccc,5,[2, 0, 3, 4, 5]),(0xffffffff00000000,5,[0, 4, 3, 1, 2]),(0xaa00aa00aa00aa,4,[2, 4, 1, 5])]
theorem b21_Y : ∀ s ∈ b21_Z, SliceN true b21_R b21_T s := by
  unfold b21_Z
  simp only [List.forall_mem_cons]
  exact ⟨b21_S0,b21_S1,b21_S2,by simp⟩
def b21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def b21_t : Tabs := (b21_C.map (mkCut true b21_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0x70fcf8000000000070fcf8000000000000000000000000000000000000000003000070ff88000003000070ff880000000000000000000000000000000000000700040077880000070004007788000000000000000000000000000000000000007030700708000000703070070800000000000000000000000000000000000000180c180188000000180c18018800000000000000000000000000000000000000080408008800000008040800880000))
theorem b21_W : TabsP true b21_R b21_T b21_t := ⟨cutsGood b21_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b21_d : List Nat := []
def b21_P : List Nat := [0,1,2]
noncomputable def b21_D6 : List StD := ([
([c7,b0,c5,a0,c0,c6],0x1000030000000002001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b21_P b21_d 900 p.2 b21_d)
def b21_D5 : List StD := []
theorem b21_I5 : LevelN true b21_T 5 b21_D5 := by intro s h; cases h
theorem b21_C6x0:lv true b21_T b21_t 5 b21_D5 b21_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b21_I6 : LevelN true b21_T 6 b21_D6 := levelStep b21_B b21_W b21_I5 (chunks 24 b21_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b21_C6x0
  ))
theorem b21_L : LowN true b21_R b21_T 7 := lowSearch b21_B b21_I6 (by decide +kernel)
def b22_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b22_R : List Nat := [0, 1, 2, 3, 4]
def b22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b22_B : baseOK b22_T b22_R b22_E = true := by decide +kernel
def b22_Z : List SliceD := []
theorem b22_Y : ∀ s ∈ b22_Z, SliceN false b22_R b22_T s := by
  intro s h; cases h
def b22_C : List (Nat × List (Nat × Nat × Nat)) := []
def b22_t : Tabs := (b22_C.map (mkCut false b22_Z),[],[(21,10,25,12,7,18),(11,20,25,18,7,12),(11,20,10,21,7,12),(11,20,10,21,25,18)],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x4ec000004ec000004ec000004ec0000000000000000000000000000000000001004f8001004f8001004f8001004f8000000000000000000000000000000000030207800302078003020780030207800000000000000000000000000000000000c4c18000c4c18000c4c18000c4c18000000000000000000000000000000000004240800042408000424080004240800))
theorem b22_W : TabsP false b22_R b22_T b22_t := ⟨cutsGood b22_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b22_d : List Nat := []
def b22_P : List Nat := [191,192,193,194]
noncomputable def b22_D6 : List StD := ([
([c7,b0,c5,a0,c0],0x10402014030101302010201)] : List (List Nat × Nat)).map fun p => (p.1, rdS b22_P b22_d 900 p.2 b22_d)
def b22_D5 : List StD := []
theorem b22_I5 : LevelN false b22_T 5 b22_D5 := by intro s h; cases h
theorem b22_C6x0:lv false b22_T b22_t 5 b22_D5 b22_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b22_I6 : LevelN false b22_T 6 b22_D6 := levelStep b22_B b22_W b22_I5 (chunks 24 b22_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b22_C6x0
  ))
theorem b22_L : LowN false b22_R b22_T 7 := lowSearch b22_B b22_I6 (by decide +kernel)
def b23_T : Nat := 0xfffff880fffff880fffff880fffff880
def b23_R : List Nat := [0, 1, 2, 3, 4]
def b23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,0,16)]
theorem b23_B : baseOK b23_T b23_R b23_E = true := by decide +kernel
theorem b23_S0 : SliceN true b23_R b23_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b23_B b13_B b13_L (by decide +kernel)
def b23_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b23_Y : ∀ s ∈ b23_Z, SliceN true b23_R b23_T s := by
  unfold b23_Z
  simp only [List.forall_mem_cons]
  exact ⟨b23_S0,by simp⟩
def b23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b23_t : Tabs := (b23_C.map (mkCut true b23_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x77f0000077f0000077f0000077f00000000000000000000000000000000000000077800000778000007780000077800000000000000000000000000000000000000708000007080000070800000708000000000000000000000000000000000000018800000188000001880000018800000000000000000000000000000000000000880000008800000088000000880))
theorem b23_W : TabsP true b23_R b23_T b23_t := ⟨cutsGood b23_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b23_d : List Nat := []
def b23_P : List Nat := [0]
noncomputable def b23_D5 : List StD := ([
([c7,b0,c5,a0,c0],0x1010100100010001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b23_P b23_d 900 p.2 b23_d)
def b23_D4 : List StD := []
theorem b23_I4 : LevelN true b23_T 4 b23_D4 := by intro s h; cases h
theorem b23_C5x0:lv true b23_T b23_t 4 b23_D4 b23_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b23_I5 : LevelN true b23_T 5 b23_D5 := levelStep b23_B b23_W b23_I4 (chunks 24 b23_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b23_C5x0
  ))
theorem b23_L : LowN true b23_R b23_T 6 := lowSearch b23_B b23_I5 (by decide +kernel)
def b24_T : Nat := 0xffffffe8ffffffe8ffffffe8ffffffe8
def b24_R : List Nat := [0, 1, 2, 3, 4]
def b24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem b24_B : baseOK b24_T b24_R b24_E = true := by decide +kernel
theorem b24_S0 : SliceN true b24_R b24_T (0xff00ff,5,[0, 1, 2, 4]) := mkSlice (w:=0) b24_B b13_B b13_L (by decide +kernel)
def b24_Z : List SliceD := [(0xff00ff,5,[0, 1, 2, 4])]
theorem b24_Y : ∀ s ∈ b24_Z, SliceN true b24_R b24_T s := by
  unfold b24_Z
  simp only [List.forall_mem_cons]
  exact ⟨b24_S0,by simp⟩
def b24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b24_t : Tabs := (b24_C.map (mkCut true b24_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x1700000017000000170000001700000000000000000000000000000000000000001700000017000000170000001700000000000000000000000000000000000000016000000160000001600000016000000000000000000000000000000000000000480000004800000048000000480000000000000000000000000000000000000028000000280000002800000028))
theorem b24_W : TabsP true b24_R b24_T b24_t := ⟨cutsGood b24_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b24_d : List Nat := []
def b24_P : List Nat := [0]
noncomputable def b24_D5 : List StD := ([
([c7,b0,c5,a0,c0],0x101010101010010100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b24_P b24_d 900 p.2 b24_d)
def b24_D4 : List StD := []
theorem b24_I4 : LevelN true b24_T 4 b24_D4 := by intro s h; cases h
theorem b24_C5x0:lv true b24_T b24_t 4 b24_D4 b24_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b24_I5 : LevelN true b24_T 5 b24_D5 := levelStep b24_B b24_W b24_I4 (chunks 24 b24_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b24_C5x0
  ))
theorem b24_L : LowN true b24_R b24_T 6 := lowSearch b24_B b24_I5 (by decide +kernel)
def b25_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b25_R : List Nat := [0, 1, 2, 3, 4]
def b25_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b25_B : baseOK b25_T b25_R b25_E = true := by decide +kernel
theorem b25_S0 : SliceN true b25_R b25_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b25_B b8_B b8_L (by decide +kernel)
def b25_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b25_Y : ∀ s ∈ b25_Z, SliceN true b25_R b25_T s := by
  unfold b25_Z
  simp only [List.forall_mem_cons]
  exact ⟨b25_S0,by simp⟩
def b25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b25_t : Tabs := (b25_C.map (mkCut true b25_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa800003fa800003fa800003fa80000000000000000000000000000000000005728c0005728c0005728c0005728c000000000000000000000000000000000000520c0000520c0000520c0000520c000000000000000000000000000000000000108c0000108c0000108c0000108c0000000000000000000000000000000000000a8400000a8400000a8400000a84000))
theorem b25_W : TabsP true b25_R b25_T b25_t := ⟨cutsGood b25_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b25_d : List Nat := []
def b25_P : List Nat := [0]
noncomputable def b25_D6 : List StD := ([
([c7,b0,c5,a0,c0],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b25_P b25_d 900 p.2 b25_d)
def b25_D5 : List StD := []
theorem b25_I5 : LevelN true b25_T 5 b25_D5 := by intro s h; cases h
theorem b25_C6x0:lv true b25_T b25_t 5 b25_D5 b25_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b25_I6 : LevelN true b25_T 6 b25_D6 := levelStep b25_B b25_W b25_I5 (chunks 24 b25_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b25_C6x0
  ))
theorem b25_L : LowN true b25_R b25_T 7 := lowSearch b25_B b25_I6 (by decide +kernel)
def b26_T : Nat := 0xeac0c000eac0c000eac0c000eac0c000
def b26_R : List Nat := [0, 1, 2, 3, 4]
def b26_E : List (Nat × Nat × Nat) := [(0,24,25),(1,12,14),(2,10,14),(3,6,14),(4,6,22)]
theorem b26_B : baseOK b26_T b26_R b26_E = true := by decide +kernel
theorem b26_S0 : SliceN true b26_R b26_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b26_B b11_B b11_L (by decide +kernel)
def b26_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b26_Y : ∀ s ∈ b26_Z, SliceN true b26_R b26_T s := by
  unfold b26_Z
  simp only [List.forall_mem_cons]
  exact ⟨b26_S0,by simp⟩
def b26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b26_t : Tabs := (b26_C.map (mkCut true b26_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x2ac000002ac000002ac000002ac00000000000000000000000000000000000002a00c0002a00c0002a00c0002a00c0000000000000000000000000000000000042c0c00042c0c00042c0c00042c0c0000000000000000000000000000000000040c0c00040c0c00040c0c00040c0c000000000000000000000000000000000002a4040002a4040002a4040002a404000))
theorem b26_W : TabsP true b26_R b26_T b26_t := ⟨cutsGood b26_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b26_d : List Nat := []
def b26_P : List Nat := [0]
noncomputable def b26_D5 : List StD := ([
([c7,b0,c5,a0,c0],0x10000001010100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b26_P b26_d 900 p.2 b26_d)
def b26_D4 : List StD := []
theorem b26_I4 : LevelN true b26_T 4 b26_D4 := by intro s h; cases h
theorem b26_C5x0:lv true b26_T b26_t 4 b26_D4 b26_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b26_I5 : LevelN true b26_T 5 b26_D5 := levelStep b26_B b26_W b26_I4 (chunks 24 b26_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b26_C5x0
  ))
theorem b26_L : LowN true b26_R b26_T 6 := lowSearch b26_B b26_I5 (by decide +kernel)
def b27_T : Nat := 0xfffffff0fffcfff0ffffee8088888080
def b27_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,33,41),(4,3,19),(5,9,41),(6,4,68)]
theorem b27_B : baseOK b27_T b27_R b27_E = true := by decide +kernel
theorem b27_S0 : SliceN false b27_R b27_T (0x55555555555555555555555555555555,8,[1, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b27_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b27_S1 : SliceN false b27_R b27_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 5, 6, 3, 2, 4]) := mkSlice (w:=1) b27_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b27_S2 : SliceN false b27_R b27_T (0xcccccccccccccccccccccccccccccccc,7,[0, 5, 3, 2, 6, 4]) := mkSlice (w:=2) b27_B b19_B (lower_down b19_L) (by decide +kernel)
theorem b27_S3 : SliceN false b27_R b27_T (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[0, 1, 6, 5, 4, 3]) := mkSlice (w:=0) b27_B b20_B (lower_down b20_L) (by decide +kernel)
theorem b27_S4 : SliceN false b27_R b27_T (0xff00ff00ff00ff00ff00ff00ff00ff,7,[0, 1, 5, 6, 2, 4]) := mkSlice (w:=0) b27_B b21_B (lower_down b21_L) (by decide +kernel)
theorem b27_S5 : SliceN false b27_R b27_T (0x44444444444444444444444444444444,5,[2, 3, 4, 5, 6]) := mkSlice (w:=2) b27_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b27_S6 : SliceN false b27_R b27_T (0x22222222222222222222222222222222,5,[2, 4, 3, 5, 6]) := mkSlice (w:=1) b27_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b27_S7 : SliceN false b27_R b27_T (0x5050505050505050505050505050505,7,[1, 3, 4, 5, 6]) := mkSlice (w:=0) b27_B b22_B b22_L (by decide +kernel)
theorem b27_S8 : SliceN false b27_R b27_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1, 6, 5, 3, 4]) := mkSlice (w:=1) b27_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b27_S9 : SliceN false b27_R b27_T (0x550055005500550055005500550055,5,[1, 2, 5, 4, 6]) := mkSlice (w:=0) b27_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b27_S10 : SliceN false b27_R b27_T (0xaa00aa00aa00aa00aa00aa00aa00aa,5,[5, 6, 1, 2, 4]) := mkSlice (w:=1) b27_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b27_S11 : SliceN false b27_R b27_T (0xaaaa0000aaaa0000aaaa0000aaaa,5,[1, 5, 6, 3, 2]) := mkSlice (w:=1) b27_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b27_S12 : SliceN false b27_R b27_T (0x55555555000000005555555500000000,5,[1, 2, 6, 3, 4]) := mkSlice (w:=32) b27_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b27_S13 : SliceN false b27_R b27_T (0xaaaaaaaa00000000aaaaaaaa,5,[3, 4, 2, 1, 6]) := mkSlice (w:=1) b27_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b27_S14 : SliceN false b27_R b27_T (0x3030303030303030303030303030303,5,[0, 4, 6, 3, 5]) := mkSlice (w:=0) b27_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b27_S15 : SliceN false b27_R b27_T (0xcc00cc00cc00cc00cc00cc00cc00cc,5,[5, 0, 6, 2, 4]) := mkSlice (w:=2) b27_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b27_S16 : SliceN false b27_R b27_T (0xcccc0000cccc0000cccc0000cccc,5,[0, 5, 6, 3, 2]) := mkSlice (w:=2) b27_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b27_S17 : SliceN false b27_R b27_T (0x33333333000000003333333300000000,5,[0, 2, 6, 3, 4]) := mkSlice (w:=32) b27_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b27_S18 : SliceN false b27_R b27_T (0xcccccccc00000000cccccccc,5,[3, 2, 4, 0, 6]) := mkSlice (w:=2) b27_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b27_S19 : SliceN false b27_R b27_T (0xcccccccccccccccc,5,[2, 3, 4, 5, 0]) := mkSlice (w:=2) b27_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b27_S20 : SliceN false b27_R b27_T (0xf000f000f000f000f000f000f000f00,7,[0, 1, 4, 5, 6]) := mkSlice (w:=8) b27_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b27_S21 : SliceN false b27_R b27_T (0xf0f00000f0f00000f0f00000f0f0000,5,[0, 3, 6, 1, 5]) := mkSlice (w:=16) b27_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b27_S22 : SliceN false b27_R b27_T (0xf0f00000f0f00000f0f00000f0f0,6,[3, 5, 0, 1, 6]) := mkSlice (w:=4) b27_B b23_B (lower_down b23_L) (by decide +kernel)
theorem b27_S23 : SliceN false b27_R b27_T (0xf0f0f0f000000000f0f0f0f000000000,6,[0, 1, 3, 4, 6]) := mkSlice (w:=36) b27_B b24_B (lower_down b24_L) (by decide +kernel)
theorem b27_S24 : SliceN false b27_R b27_T (0xf0f0f0f0f0f0f0f,7,[3, 0, 1, 4, 5]) := mkSlice (w:=0) b27_B b25_B (lower_down b25_L) (by decide +kernel)
theorem b27_S25 : SliceN false b27_R b27_T (0xf0f0f0f0f0f0f0f0,6,[3, 4, 0, 1, 5]) := mkSlice (w:=4) b27_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b27_S26 : SliceN false b27_R b27_T (0xff000000ff000000ff000000ff0000,5,[0, 2, 6, 1, 5]) := mkSlice (w:=16) b27_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b27_S27 : SliceN false b27_R b27_T (0xff000000ff000000ff000000ff00,6,[2, 0, 1, 5, 6]) := mkSlice (w:=8) b27_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b27_S28 : SliceN false b27_R b27_T (0xff00ff00ff00ff00,7,[2, 4, 0, 1, 5]) := mkSlice (w:=8) b27_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b27_S29 : SliceN false b27_R b27_T (0xffff000000000000ffff00000000,7,[0, 1, 6, 2, 3]) := mkSlice (w:=32) b27_B b17_B (lower_down b17_L) (by decide +kernel)
theorem b27_S30 : SliceN false b27_R b27_T (0xffff0000ffff,6,[2, 3, 5, 0, 1]) := mkSlice (w:=0) b27_B b26_B (lower_down b26_L) (by decide +kernel)
theorem b27_S31 : SliceN false b27_R b27_T (0xffffffff00000000,6,[2, 0, 1, 3, 4]) := mkSlice (w:=32) b27_B b14_B (lower_down b14_L) (by decide +kernel)
def b27_Z : List SliceD := [(0x55555555555555555555555555555555,8,[1, 2, 3, 4, 5, 6]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 5, 6, 3, 2, 4]),(0xcccccccccccccccccccccccccccccccc,7,[0, 5, 3, 2, 6, 4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[0, 1, 6, 5, 4, 3]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0, 1, 5, 6, 2, 4]),(0x44444444444444444444444444444444,5,[2, 3, 4, 5, 6]),(0x22222222222222222222222222222222,5,[2, 4, 3, 5, 6]),(0x5050505050505050505050505050505,7,[1, 3, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1, 6, 5, 3, 4]),(0x550055005500550055005500550055,5,[1, 2, 5, 4, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[5, 6, 1, 2, 4]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[1, 5, 6, 3, 2]),(0x55555555000000005555555500000000,5,[1, 2, 6, 3, 4]),(0xaaaaaaaa00000000aaaaaaaa,5,[3, 4, 2, 1, 6]),(0x3030303030303030303030303030303,5,[0, 4, 6, 3, 5]),(0xcc00cc00cc00cc00cc00cc00cc00cc,5,[5, 0, 6, 2, 4]),(0xcccc0000cccc0000cccc0000cccc,5,[0, 5, 6, 3, 2]),(0x33333333000000003333333300000000,5,[0, 2, 6, 3, 4]),(0xcccccccc00000000cccccccc,5,[3, 2, 4, 0, 6]),(0xcccccccccccccccc,5,[2, 3, 4, 5, 0]),(0xf000f000f000f000f000f000f000f00,7,[0, 1, 4, 5, 6]),(0xf0f00000f0f00000f0f00000f0f0000,5,[0, 3, 6, 1, 5]),(0xf0f00000f0f00000f0f00000f0f0,6,[3, 5, 0, 1, 6]),(0xf0f0f0f000000000f0f0f0f000000000,6,[0, 1, 3, 4, 6]),(0xf0f0f0f0f0f0f0f,7,[3, 0, 1, 4, 5]),(0xf0f0f0f0f0f0f0f0,6,[3, 4, 0, 1, 5]),(0xff000000ff000000ff000000ff0000,5,[0, 2, 6, 1, 5]),(0xff000000ff000000ff000000ff00,6,[2, 0, 1, 5, 6]),(0xff00ff00ff00ff00,7,[2, 4, 0, 1, 5]),(0xffff000000000000ffff00000000,7,[0, 1, 6, 2, 3]),(0xffff0000ffff,6,[2, 3, 5, 0, 1]),(0xffffffff00000000,6,[2, 0, 1, 3, 4])]
theorem b27_Y : ∀ s ∈ b27_Z, SliceN false b27_R b27_T s := by
  unfold b27_Z
  simp only [List.forall_mem_cons]
  exact ⟨b27_S0,b27_S1,b27_S2,b27_S3,b27_S4,b27_S5,b27_S6,b27_S7,b27_S8,b27_S9,b27_S10,b27_S11,b27_S12,b27_S13,b27_S14,b27_S15,b27_S16,b27_S17,b27_S18,b27_S19,b27_S20,b27_S21,b27_S22,b27_S23,b27_S24,b27_S25,b27_S26,b27_S27,b27_S28,b27_S29,b27_S30,b27_S31,by simp⟩
def b27_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(29,[]),(7,[]),(22,[]),(2,[]),(20,[]),(24,[]),(28,[]),(4,[]),(13,[]),(1,[]),(10,[]),(3,[]),(23,[]),(27,[]),(30,[]),(31,[]),(3,[(0,1,4)]),(3,[(1,1,4)]),(3,[(0,1,3)]),(3,[(1,1,3)]),(3,[(0,3,4)]),(3,[(1,3,4)]),(26,[]),(29,[(0,0,1)]),(28,[(0,2,3)]),(15,[]),(17,[]),(16,[]),(18,[]),(14,[]),(7,[(1,0,1)]),(29,[(1,1,4)]),(0,[(0,0,3)]),(9,[]),(20,[(0,1,3)]),(0,[(0,0,4)]),(20,[(1,1,3)]),(25,[]),(7,[(0,1,2)]),(0,[(1,2,3)]),(7,[(0,1,3)]),(7,[(0,1,4)]),(0,[(1,2,5)]),(0,[(0,3,4)]),(7,[(0,2,3)]),(12,[]),(0,[(0,3,5)]),(7,[(0,2,4)]),(0,[(1,3,5)]),(7,[(1,2,4)]),(0,[(0,4,5)]),(7,[(0,3,4)]),(29,[(1,0,1)]),(20,[(1,0,1)]),(24,[(1,1,2)]),(28,[(1,2,3)]),(7,[(0,0,3)]),(1,[(1,3,4)]),(1,[(1,4,5)]),(1,[(1,1,4)]),(1,[(1,2,4)]),(1,[(1,3,5)]),(1,[(1,1,3)]),(1,[(1,2,3)]),(1,[(1,1,5)]),(1,[(1,2,5)]),(1,[(1,1,2)]),(7,[(0,0,1)]),(1,[(1,0,5)]),(7,[(1,0,2)]),(23,[(1,1,3)]),(7,[(1,0,4)]),(20,[(1,1,4)]),(22,[(1,3,4)]),(23,[(1,1,4)]),(20,[(1,2,4)]),(23,[(1,3,4)]),(28,[(1,1,2)]),(29,[(0,0,4)]),(7,[(0,0,2)]),(29,[(1,0,4)]),(20,[(1,1,2)]),(28,[(1,1,3)]),(28,[(0,3,4)]),(1,[(1,0,1)]),(28,[(1,3,4)]),(29,[(1,0,2)]),(29,[(1,1,2)]),(1,[(1,0,4)]),(1,[(1,0,3)]),(1,[(1,0,2)]),(28,[(0,2,4)]),(0,[(0,0,5)]),(29,[(0,1,4)]),(20,[(1,0,3)]),(28,[(1,2,4)]),(5,[]),(20,[(1,0,4)]),(24,[(0,2,3)]),(24,[(1,2,3)]),(24,[(0,2,4)]),(24,[(1,2,4)]),(24,[(0,1,2)]),(24,[(0,3,4)]),(24,[(1,3,4)]),(24,[(0,1,4)]),(19,[]),(22,[(1,2,4)]),(23,[(1,0,4)]),(27,[(1,1,4)]),(24,[(0,1,3)]),(24,[(0,0,2)]),(28,[(1,1,4)]),(29,[(1,2,4)]),(3,[(1,1,4),(0,3,6)]),(21,[]),(3,[(0,1,3),(1,2,6)]),(3,[(1,1,3),(0,4,6)]),(20,[(0,1,2)]),(20,[(0,2,3)]),(24,[(0,0,4)]),(22,[(0,0,1)]),(29,[(1,3,4)]),(28,[(1,0,4)]),(29,[(0,2,4)]),(30,[(0,1,2)]),(3,[(0,3,4),(1,0,6)]),(3,[(0,3,4),(1,1,6)]),(3,[(0,3,4),(1,2,6)]),(3,[(1,3,4),(0,1,6)]),(20,[(1,2,3)]),(28,[(0,1,3)]),(28,[(0,1,4)]),(29,[(0,0,1),(1,2,5)]),(7,[(1,3,4)]),(20,[(0,0,1),(1,0,1)]),(28,[(0,2,3),(1,2,3)]),(0,[(0,3,4),(1,5,6)]),(7,[(0,2,3),(1,4,5)]),(7,[(0,0,3),(1,4,5)]),(29,[(0,0,4),(1,2,5)]),(29,[(1,0,4),(0,1,5)]),(7,[(0,0,1),(1,2,5)]),(28,[(0,2,4),(1,1,5)]),(29,[(1,0,2),(1,1,2)]),(20,[(1,0,3),(0,1,5)]),(28,[(1,2,4),(0,3,5)]),(7,[(0,0,4)]),(24,[(1,2,4),(0,3,5)]),(11,[]),(24,[(1,2,4),(0,1,5)]),(29,[(1,0,2),(1,2,4)]),(24,[(0,3,4),(1,2,5)]),(24,[(1,3,4),(0,1,5)]),(31,[(0,0,1)]),(29,[(1,0,2),(0,3,5)]),(28,[(0,3,4),(1,1,5)]),(24,[(0,0,3)]),(24,[(0,1,4),(1,2,5)]),(29,[(0,1,4),(1,2,5)]),(31,[(0,0,2)]),(29,[(1,1,2),(0,3,5)]),(29,[(0,1,3)]),(0,[(1,2,3),(0,4,6)]),(3,[(1,1,4),(0,3,6),(1,2,7)]),(20,[(0,1,3),(1,0,5)]),(7,[(1,1,4)]),(27,[(1,2,4)]),(8,[]),(29,[(1,1,2),(1,2,4)]),(30,[(0,0,4)]),(3,[(0,3,4),(1,2,6),(1,0,7)]),(28,[(0,1,4),(1,3,5)]),(7,[(1,3,4),(0,1,5)]),(15,[(1,1,2)]),(29,[(1,0,2),(1,3,4)]),(7,[(1,1,2),(0,3,5)]),(28,[(0,2,4),(1,3,5)]),(25,[(1,0,1),(0,4,5)]),(28,[(0,3,4),(1,2,5)]),(28,[(1,3,4),(0,2,5)]),(22,[(0,0,1),(1,4,5)]),(29,[(1,1,4),(0,0,5)]),(30,[(0,1,2),(1,0,5)]),(29,[(1,1,4),(0,0,5),(1,2,6)])]
def b27_t : Tabs := (b27_C.map (mkCut false b27_Z),[(72,11),(19,81),(7,11),(42,99),(68,44)],[(7,44,30,41,29,42),(41,30,44,7,11,42),(41,30,44,7,11,48),(41,81,37,72,11,48),(48,11,37,19,30,41),(19,44,81,42,11,48),(42,81,44,19,38,72),(68,11,81,7,29,72),(42,81,44,82,38,72),(42,81,44,82,99,72),(19,38,30,7,11,48),(82,29,81,7,30,68),(41,81,99,72,11,48),(68,11,81,7,30,72),(72,37,81,41,11,68),(42,29,44,7,11,41),(7,81,29,19,11,68),(82,38,11,48,30,68),(41,38,37,42,44,68),(42,81,38,72,30,48),(19,44,30,41,11,48)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(0,30),(58,0),(80,0),(30,0),(31,0),(33,0),(9,0),(0,39),(22,0),(27,0),(23,0),(0,10),(51,0),(0,12),(0,38),(0,31)],0x80018000800008b0bbbbae80800000000000000000000000000000000000000000c003c000045fd0dddfce8000000000000000000000000000000000000000000000f0003000f0000117e60000808000000000000000000000000000000000000000000f0000000400000000000000000000000000000000000000000000000000003c000c003c000045ec8088888000000000000000000000000000000000000000000f000300070000004040000000000000000000000000000000000000000000000f000300040000000400000000000000000000000000000000000000000000000f0003000b000000202000000000000000000000000000000000000000018007800008bfb0bbbfae8000000000000000000000000000000000000000000000000f0003000f000001111101000000000000000000000000000000000000000000010003000100000100000000000000000000000000000000000000000000000008000300000000004000000000000000000000000000000000000000000000000c0003000000000020000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000a00020002000000000000000000000000000000000000000000000000c000c000c0000450ddddce8080000000000000000000000000000000000000000000117077747f70000000000000000000000000000000000000000000000000000300000000117077776e000000000000000000000000000000000000000000000f0000000c0000117f6600080800000000000000000000000000000000000000000f0003000f0000116e000008000000000000000000000000000000000000000000f0003000f000010680000080800000000000000000000000000000000000000030000c003000004480888880800000000000000000000000000000000000000010000400100000228088888080))
theorem b27_W : TabsP false b27_R b27_T b27_t := ⟨cutsGood b27_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b27_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,212]
def b27_P : List Nat := [87,192,194,38,198,23,26,13,15,34,116,27,14,195,193,107,88,97,29,25,28,201,191,30,108,101,46,197,24,69,16,84,92,91,99,53,109,41,196,35,103,121,83,54,65,82,104,150,68,59,98,113,56,19,18,75,89,202,94,42,72,122,45,187,80,145,78,49,50,64,57,85,90,60,36,17,86,73,66,70,79,74,39,114,110,37,21,204,124,67,100,58,106,44,62,95,131,129,43,76,32,128,81,22,133,102,61,156,40,12,138,119,33,31,153,51,120,93,105,77,123,134,149,151,152,164,118,96,52,20,55,172,135,199,117,139,189,175,125,47,200,157,174,137,209,162,177,48,112,160,71,186,141,143,144,147,111,127,130,188,126,136,154,190,63,142,146,208,206,205,169,173,115,132,176,179,166,181,207,148,155,158,167,203,184,185,178,180,182,183,140,159,161,163,165,168,170,210,171,211]
noncomputable def b27_D11 : List StD := ([
([c7,b0,c5,a0,c0,c6,c8],0x100000001de01de01de01de000001de000001de0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b27_P b27_d 900 p.2 b27_d)
noncomputable def b27_D10 : List StD := ([
([b0,c5,a0,c0,c6,c8,c9],0x1000000000000000000000),
([d1,c7,b0,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([e9,c7,b0,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([k3,c7,b0,c5,a0,c0,c6,c8],0x100001d190000000190001d00000000000000),
([e4,c7,b0,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([q5,c7,b0,c5,a0,c0,c6,c8],0x1000193f0000000003f019000000000000000),
([c7,d5,b0,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([c7,f6,b0,c5,a0,c0,c6,c8],0x100001d1900019c00019c0190001d019c0000000190001d019c00),
([c7,d0,b0,c5,a0,c0,c6,c8],0x100000006e06e006e000006e000006e0000006e00),
([c7,j3,b0,c5,a0,c0,c6,c8],0x1000193f0000000003f01900000000003f0190000),
([c7,b0,d4,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([c7,b0,c5,i8,a0,c0,c6,c8],0x10180018000000000000001800000000000),
([c7,b0,c5,e5,a0,c0,c6,c8],0x1018001800000180000000000000001800000),
([c7,b0,c5,j2,a0,c0,c6,c8],0x10000000000000000000000000000),
([c7,b0,c5,d6,a0,c0,c6,c8],0x10000000000000000000000000000),
([c7,b0,c5,i9,a0,c0,c6,c8],0x1000193f000000000000003f019000003f0190000),
([c7,b0,c5,a0,h9,c0,c6,c8],0x10001d0000000000000001d0000000000),
([c7,b0,c5,a0,g0,c0,c6,c8],0x10001d0000000000000001d0000001d0000),
([c7,b0,c5,a0,e8,c0,c6,c8],0x1000180000000000001de00180000001800000),
([c7,b0,c5,a0,e7,c0,c6,c8],0x100000001d1900001af00001af01900001d01af01900001d01af0),
([c7,b0,c5,a0,q6,c0,c6,c8],0x10000000000000000000000000000),
([c7,b0,c5,a0,c0,d8,c6,c8],0x10000000000000000000000000000),
([c7,b0,c5,a0,c0,d3,c6,c8],0x1000000000006f06f06f006f0000006f0000006f0),
([c7,b0,c5,a0,c0,e0,c6,c8],0x100018000000001de00000000000000000),
([c7,b0,c5,a0,c0,i0,c6,c8],0x10000000000000000000000000000),
([c7,b0,c5,a0,c0,k1,c6,c8],0x10000000000000000000000000000),
([c7,b0,c5,a0,c0,c6,l8,c8],0x100000003f00001800001803f00000180000000),
([c7,b0,c5,a0,c0,c6,i3,c8],0x100000003f000028a18000028a1803f0000028a03f000001828a0),
([c7,b0,c5,a0,c0,c6,i7,c8],0x10000000000000000000000000000),
([c7,b0,c5,a0,c0,c6,l0,c8],0x10000000000000000000000000000),
([c7,b0,c5,a0,c0,c6,f5,c8],0x100000003f00001d81800001d81803f000001d81803f00000181d80),
([c7,b0,c5,a0,c0,c6,c8,c9],0x1000000000001de00000000000000000),
([c7,b0,c5,a0,c0,c6,c8,d2],0x1000000000001de00000000000000000),
([c7,b0,c5,a0,c0,c6,c8,g7],0x1000000180000001de00000018000000180000),
([c7,b0,c5,a0,c0,c6,c8,g6],0x10000001d00000000000001d0000001d000),
([c7,b0,c5,a0,c0,c6,c8,d7],0x1001900000190000000001900000019000000),
([c7,b0,c5,a0,c0,c6,c8,g5],0x100000000000000000000018000000180)] : List (List Nat × Nat)).map fun p => (p.1, rdS b27_P b27_d 900 p.2 b27_d)
noncomputable def b27_D9 : List StD := ([
([c7,b0,c5,a0,c0,e3,c8],0x1000000000000000000000),
([c7,b0,c5,a0,j4,c6,c8],0x100001d190001ff0001ff01900001ff0190001d01ff0),
([m9,b0,c5,a0,c0,c6,c8],0x10001d00000000001d00000000),
([r7,b0,c5,a0,c0,c6,c8],0x100003f00000003f0000000000),
([c7,b0,c5,f4,c0,c6,c8],0x10000000180001800000185a00000185a0),
([b0,r8,c5,a0,c0,c6,c8],0x1000193f000000000000003f019000),
([c7,b0,f7,a0,c0,c6,c8],0x1000041d0004000040001d0040001d00),
([b0,c5,a0,s3,c0,c6,c8],0x1000193f000000000000003f019000),
([c7,b0,c5,l7,c0,c6,c8],0x1000000000000000000000),
([c7,c5,a0,j5,c0,c6,c8],0x1000193f00019000000000003f019000),
([c7,b0,a0,g9,c0,c6,c8],0x1000040000000400000400000),
([c7,b0,a0,d9,c0,c6,c8],0x101840018040180000004018000040180000),
([c7,b0,a0,j0,c0,c6,c8],0x1000180000000001800000180000),
([c7,b0,c5,a0,c0,c6,f3],0x100001d190001ca0001ca0190001d01ca0190001d01ca0),
([b0,c5,a0,c0,s4,c6,c8],0x100000001d1900002be00002be01900001d02be),
([b0,c5,a0,c0,M5,c6,c8],0x1000000000000000000000),
([c7,c5,a0,c0,i6,c6,c8],0x10019000001d1900001ce001ce001ce01900001d01ce),
([c7,b0,a0,c0,h8,c6,c8],0x10040000041d0000400001d0400001d0),
([c7,b0,c5,a0,i5,c6,c8],0x1000193f0000000003f01900003f019000),
([c7,b0,c5,c0,s5,c6,c8],0x1000000000000000000000),
([b0,c5,a0,c0,c6,s7,c8],0x1000000100000000000010100),
([c7,b0,c5,a0,c0,o8,c8],0x1000000000000000000000),
([c7,c5,a0,c0,c6,j6,c8],0x100000290290000000000002902900),
([c7,b0,c5,a0,c0,o9,c8],0x1000000000000000000000),
([b0,f2,a0,c0,c6,c8,c9],0x10000000006b06b00000000006b0),
([c7,b0,c5,d6,a0,e7,c0,c8],0x100001d2c90002f00001ed7e0001d07e02b2c90001d02b02b1ed02c90006001ed05),
([c7,n4,b0,c5,a0,c0,c6,c8],0x101c064801c00001f01c03860070707003800000001a001a001a00),
([c7,q0,b0,c5,a0,c0,c6,c8],0x10001c1d0000000001c01d200001c020000000000),
([c7,v2,b0,c5,a0,c0,c6,c8],0x10001c000000000180200001c02000006900000),
([c7,l9,b0,c5,a0,c0,c6,c8],0x101c20203d0205020201891c02020201c02020380201c020203800000000),
([c7,g4,b0,c5,a0,c0,c6,c8],0x101c4b0201c01e84b01c01e8019c019c0019c0201c0201e800201c019c01e8000189018900189019c00),
([c7,q4,b0,c5,a0,c0,c6,c8],0x10007b0000000001c0200001c0200000501d0000),
([c7,w7,b0,c5,a0,c0,c6,c8],0x100001e00018f1800018f1803f30001e018030001e03800000000),
([c7,s2,b0,c5,a0,c0,c6,c8],0x10000583a0006e0006e02000580020005800018f00018f06e00),
([c7,M3,b0,c5,a0,c0,c6,c8],0x10000000000000000000000000000),
([c7,p0,b0,c5,a0,c0,c6,c8],0x1000020002bf180002bf180200020382bf020002038003f000503800),
([c7,e6,b0,c5,a0,c0,c6,c8],0x101c59030502c0502c3038590381c030382c0301c0302c0380301c0302c03800000000),
([c7,x6,b0,c5,a0,c0,c6,c8],0x10001c1d0000000001c0200001c0200000501d0000),
([c7,q3,b0,c5,a0,c0,c6,c8],0x101901901902de02f01904b0381c0190382de01901c01902de0380190190190190380019050190503800),
([c7,s8,b0,c5,a0,c0,c6,c8],0x10000480003a000381801881f0004803801f00048038003a0001e03800),
([c7,b0,q7,c5,a0,c0,c6,c8],0x102e066d0500001e05c2e05c600000006d01e05005c00000000),
([c7,b0,m8,c5,a0,c0,c6,c8],0x102e02d2f80505c05c05c0000000000000000000000),
([c7,b0,w4,c5,a0,c0,c6,c8],0x1000071d000000000000000000000000),
([c7,b0,q8,c5,a0,c0,c6,c8],0x104c04c7a04c02e04c0502e04c018f7a02e02e0050502e05004c05018f00000000),
([c7,b0,q9,c5,a0,c0,c6,c8],0x102b4c0304c01e074c050000000000000000000000),
([d1,b0,d4,c5,a0,c0,c6,c8],0x101c2b0301c2d01e071c050000000000000000000000),
([c7,b0,K6,c5,a0,c0,c6,c8],0x10002d3f000000000000000190000000000),
([c7,b0,c5,r5,a0,c0,c6,c8],0x101840601800000000000003803800000690690000069),
([c7,b0,c5,l5,a0,c0,c6,c8],0x1018000000018000000004018000004018000003),
([c7,b0,c5,f7,a0,c0,c6,c8],0x100004000000019c00019c004000381d019c019c040001891d0019c03),
([c7,b0,c5,m7,a0,c0,c6,c8],0x101802f0180583a058058018001805806e0006e003800038006e018f00018f006e018f),
([c7,b0,c5,w8,a0,c0,c6,c8],0x101800040180006e00000000401800385800040180018f580003),
([c7,b0,c5,w6,a0,c0,c6,c8],0x1018b1a9061d01a9000000001e01ab1a901ab6000718b01e071d0001ab70000000),
([c7,b0,c5,n5,a0,c0,c6,c8],0x105b7b061d07b00000000205e7b05e60005b01f01d0005e01a01a01a0001a01a),
([c7,b0,c5,s0,a0,c0,c6,c8],0x1018406018000000000002c8007401f0700001ab01ab000001ab),
([c7,b0,c5,d6,i9,c0,c6,c8],0x100029b2c90000000005a05a0180003f0729b0007001a01a00001a),
([c7,b0,c5,K5,a0,c0,c6,c8],0x1000000000004e1800018007288000004e70000000),
([c7,b0,c5,w9,a0,c0,c6,c8],0x1000000000001ae18000180019d000001ae01a000001a01a),
([c7,b0,c5,x4,a0,c0,c6,c8],0x1000000000000002c800740000004e0000004e),
([c7,b0,c5,x7,a0,c0,c6,c8],0x1000000000001c918000180076c0000071c901a000001a01a),
([c7,b0,c5,k2,a0,c0,c6,c8],0x100050000000004f07c600001e050007c70000000),
([c7,b0,c5,r9,a0,c0,c6,c8],0x1000620000000002e019e600001f0200019e001a01a0001a01a),
([c7,b0,c5,M8,a0,c0,c6,c8],0x100029b0000000001cc29b01900001f01900071cc001a01a0001a01a),
([c7,b0,c5,f4,a0,c0,c6,c8],0x100000000000000000000075a0000001a01a),
([c7,b0,c5,a0,K4,c0,c6,c8],0x10001d1cf0002f000000000002b02b1d02b000000000),
([c7,b0,c5,a0,n8,c0,c6,c8],0x100000005e00002800000000000300005e02a0),
([c7,b0,c5,a0,L2,c0,c6,c8],0x10001d1cd0002f0000000000001d0000001d00005),
([c7,b0,c5,a0,k6,c0,c6,c8],0x102b1cd0201cd00001ae01ae01ae00202b1cd02001ae00000001e02a1cd02a1e001ae02a20),
([c7,b0,c5,a0,j5,c0,c6,c8],0x10002d3f00000000000000019000002a3f02a1e0000),
([c7,b0,c5,a0,g9,c0,c6,c8],0x10000000000000000400000040000003),
([c7,b0,c5,a0,M1,c0,c6,c8],0x1000180001800000000180002b02b02b0000000004e),
([c7,b0,c5,a0,d9,c0,c6,c8],0x10180000000000000004018000004018000004e2e),
([c7,b0,d6,a0,d9,c0,c6,c8],0x1018061b90180181b90180181f900001800000071b907071f902e0001a001a01a0001a),
([c7,b0,c5,d6,e8,c0,c6,c8],0x1000181d0000002f000180180018001801d2e002e0001807a004f004e2e),
([c7,b0,c5,a0,c0,w2,c6,c8],0x102f02f02f063d03d002f063d0606000000203d1f062063d062f00000000),
([c7,b0,c5,a0,c0,k9,c6,c8],0x1018b1a90618b03c061d061d001d01d06060000001b80505061d01d00000000),
([c7,b0,c5,a0,c0,n9,c6,c8],0x1003c000007a005003c003c007a02b3c002b00507f2b0000000),
([c7,b0,c5,a0,c0,r0,c6,c8],0x1003c000006500600000001b800500500000000),
([c7,b0,c5,a0,c0,K7,c6,c8],0x10001900190000000000001f019019000000000),
([d1,b0,c5,a0,c0,d8,c6,c8],0x103d3000303d001e05005000000303d00301e00000000),
([c7,b0,c5,a0,c0,g8,c6,c8],0x105b7b065b05061d07b005e05e05e05e0205e7b05e605e605e0201f02061d05e020305062061d05e05e203),
([c7,b0,c5,a0,c0,m5,c6,c8],0x1002e000002e005002e002e002e050000502dd050000502dd05),
([c7,b0,c5,a0,c0,i6,c6,c8],0x1000000071d00001ce00001ce019000001ce0500002a1d02a0),
([c7,b0,c5,a0,c0,o6,c6,c8],0x1002000002006002001b00202000020203001b20062021b03),
([c7,b0,c5,a0,c0,M6,c6,c8],0x10000000000000000000000000000),
([c7,b0,c5,a0,c0,L9,c6,c8],0x10001900190000000000001f01901900003c0190190003),
([c7,b0,c5,a0,c0,s1,c6,c8],0x10018000005f1ed0018001af00001af02b5f002b00201af07f00007f01af07f),
([c7,b0,c5,a0,c0,h8,c6,c8],0x10000000400001af00001af040000201af0400007f1ed01af01e),
([c7,b0,c5,a0,e7,e0,c6,c8],0x100000005f1d00001af00000200002003c00007f1d007f7a),
([c7,b0,e5,a0,c0,e0,c6,c8],0x101800040000180000000040180002004018000002d),
([c7,b0,a0,e8,c0,e0,c6,c8],0x10180004000000001802c80004018000004018000007a),
([c7,b0,c5,a0,c0,K9,c6,c8],0x10180018000040180000000000000040180002a5e00),
([c7,b0,c5,a0,c0,e3,c6,c8],0x10000000000000000002b00000000005),
([c7,b0,c5,a0,c0,h7,c6,c8],0x1001b6c000001d00002f001b001d01b8005001d01b2f05005001d01b2f05),
([c7,b0,c5,a0,c0,i5,c6,c8],0x10001900193f0000000000001f01901900003c0190190003),
([c7,b0,c5,a0,c0,o0,c6,c8],0x10104f003c0103c049049049049102891bd0104f03c02894902b4902b02b02b10502892b0000000),
([c7,b0,c5,a0,c0,k0,c6,c8],0x102901f001f02901f0480480480482903a02901f01f03a4803a0002901f03a03a0002901e03a03),
([c7,b0,c5,a0,c0,M4,c6,c8],0x1000001d1ac02f000000000002b02b02b1d0000001d0005),
([c7,b0,c5,a0,c0,s6,c6,c8],0x100000001d9001d9005f0019005f1d9019001900202b5f0190019003c05f05),
([c7,b0,c5,a0,c0,c6,j6,c8],0x100000029000000000000029000002a2903000),
([c7,b0,a0,e8,c0,c6,i7,c8],0x1001800000000002c80180004001800004001800002e),
([c7,b0,c5,a0,c0,c6,M9,c8],0x1000000000000000001900000019000003),
([c7,b0,c5,a0,c0,c6,c8,i4],0x100304f030303c01e02c02c4f02c30000003032b8031e0302c300000000),
([c7,b0,c5,a0,c0,c6,c8,w3],0x1004f003c003c00000000001e001e05000000000),
([c7,b0,c5,a0,c0,c6,c8,w5],0x100000001901900000000190190002001901900000),
([c7,b0,c5,a0,c0,c6,c8,m0],0x1004f03f03c03c0104f04904f01490000002e02e02e012e02e00000000),
([d1,b0,c5,a0,c0,c6,c8,c9],0x10002c28e00305002c0502c30000000301e0302c00003f0000),
([e9,b0,c5,a0,c0,c6,c8,c9],0x10000003c0000000000001e05000003f0000),
([k3,b0,c5,a0,c0,c6,c8,c9],0x10001001010019010100000001901019020001903f0000),
([e4,b0,c5,a0,c0,c6,c8,c9],0x10001003c010049049049100000002e01050500000000),
([d5,b0,c5,a0,c0,c6,c8,c9],0x1005002005000006b002e0200002020020001201200420),
([f6,b0,c5,a0,c0,c6,c8,c9],0x1001010390101050190101ad04b04b010390394b0019010101ad03901019010010140),
([d0,b0,c5,a0,c0,c6,c8,c9],0x100010101f0101e048048048103a03a0101f03a48001f0101f04801f001f0011f048041f0),
([e6,b0,c5,a0,c0,c6,c8,c9],0x10005900305002c0502c300590592da030592c00301e0302c0300301501302c0430),
([b0,c5,e5,a0,c0,c6,c8,c9],0x100792e00793900394d01e002f06b390400404104000040003001f028390200),
([b0,c5,j2,a0,c0,c6,c8,c9],0x100100390010000010010006b0010390014030010100106b39),
([b0,c5,d6,a0,c0,c6,c8,c9],0x1000010010000000012f006b00102f0042f050010500506b2f),
([b0,c5,k2,a0,c0,c6,c8,c9],0x10000005000000014f01500004f02d90041e0001e05001e01e),
([b0,c5,a0,e7,c0,c6,c8,c9],0x1000101010101019000501901ad01ad0105f05f0390390140395f05019010101020395f),
([b0,c5,a0,K8,c0,c6,c8,c9],0x1000100101001901000190101ad01002bd0103903940392bd0019010101020392bd),
([b0,c5,a0,c0,d3,c6,c8,c9],0x100502810302801503e10190100505b050205b103e1bb01bb01bb10281bb40201bb5b03028011f001020281bb),
([b0,c5,a0,c0,e0,c6,c8,c9],0x1003c00400406a39001006a2d9002f0406b390004000403001f04020204),
([b0,c5,a0,c0,o0,c6,c8,c9],0x10001004f0003c01013c00490490490491001bd01044f03c01bd49002e0105050502e),
([b0,c5,a0,c0,c6,i3,c8,c9],0x100101010100101010101e019d01010101981da01da0104d0104d1da01e03f00101020281da),
([b0,c5,a0,c0,c6,i7,c8,c9],0x100400100010010104f00401010000040402da004010102e0),
([b0,c5,a0,c0,c6,f5,c8,c9],0x1001010101001010010503f01010105d1ef01ef0104d0104d1ef0503f0101010504d1ef),
([c7,b0,c5,a0,c0,c6,c8,r6],0x1001f002001b8000002002e0200001f0200203002e3030019e203),
([c7,b0,c5,a0,c0,c6,c8,o5],0x10000000190190004b04b0004b019019000204b0190190001d3c04b03),
([c7,b0,c5,a0,c0,c6,c8,f9],0x100291f03f01f01f02901f04802e0482901f03a28f03a2901f03a4801f01f01f01f01f01f03030292e0301e03a1f03),
([c7,f6,c5,a0,c0,c6,c8,d2],0x1002902902d0290290201902902904b04b02901aa01aa4b0029029002902940301902902901b801aa4b029),
([c7,b0,k5,a0,c0,c6,c8,d2],0x10000001b8000719e0719e000000000000002a30302a19e00),
([c7,c5,e5,a0,c0,c6,c8,d2],0x10000002d78000719e0719e000029000004000002a780302a19e00),
([c7,c5,a0,c0,c6,i3,c8,d2],0x10000029000290290290019d0029029001da00780290778003f002902902a19d02a78),
([b0,c5,a0,c0,c6,c8,c9,d2],0x1030003f1f04a2e00192804a1900193f00000000000003003f1f0192800),
([c7,b0,c5,a0,c0,c6,c8,L0],0x1001800000001800000000000000018002a19e00),
([c7,b0,c5,a0,c0,c6,c8,M2],0x1000000000001cc0000019000001cc019000001cc03),
([c7,b0,c5,a0,c0,c6,c8,f8],0x100002f001ac000002f005a1ac02f002e002e01ac2e005a2f04f004f029d005a2f029d2e),
([c7,b0,c5,a0,c0,c6,c8,f3],0x10000000190191d0005f0190005f019019000205f0190190001d3c05f03),
([c7,b0,c5,a0,c0,c6,c8,n6],0x10002b290019029005b075b06001bb02b2902d6075b00000000302a2902a602a5b02a20),
([c7,b0,c5,a0,c0,c6,c8,x3],0x1001800000001800000000018001cc60000180018d1cc003),
([c7,b0,c5,a0,e0,c6,c8,d7],0x1001900001f8060060400000401b19001f0401cc604018d1b0018d018d018d1cc003),
([b0,c5,a0,c0,c6,c8,c9,d7],0x101900019103c0100190010000000000001903001f01900),
([b0,c5,a0,c0,c6,c8,c9,g5],0x101000010010101010100000000000101ba0010100),
([d1,c7,d5,b0,c5,a0,c0,c6,c8],0x10000000000001c002c0380301c0300380001c0070000301c060038000),
([k3,c7,d5,b0,c5,a0,c0,c6,c8],0x10000000000000000201a01a1d00002000000020691c00069001a0),
([e4,c7,d5,b0,c5,a0,c0,c6,c8],0x100000000000000002e00500690050000069002e006960069001a0),
([d1,c7,f6,b0,c5,a0,c0,c6,c8],0x10001c000000003003d000301c002c0380001e9001e900003003d01d0000),
([e9,c7,f6,b0,c5,a0,c0,c6,c8],0x10001d000000001b8000003c01a9001d01d189005000001e900501e901e91d001e9001e91d0),
([c7,d5,f6,b0,c5,a0,c0,c6,c8],0x10001c00000000200000201c00038002001d000000000000),
([L5,c7,d0,b0,c5,a0,c0,c6,c8],0x100000000000000001f00202f018f0000000001f001f058018f000),
([d1,c7,d0,b0,c5,a0,c0,c6,c8],0x10000000000001c001e0380300302c03800019b0019b00003001f058038000),
([e9,c7,d0,b0,c5,a0,c0,c6,c8],0x100000000000000001e0061d0018f001e0000019b001e0050018f001e0),
([e4,c7,d0,b0,c5,a0,c0,c6,c8],0x100000000000000002e00049018f000000019b002e00058018f000),
([q5,c7,d0,b0,c5,a0,c0,c6,c8],0x100000000000000004800201a018f00480000000001f048018f001f0),
([d1,c7,j3,b0,c5,a0,c0,c6,c8],0x1000000000002c00300001c0302c0380001c002c00002b82c01c02f0038000),
([e4,c7,j3,b0,c5,a0,c0,c6,c8],0x100000000000490000004903c0490180049000001ee049049003c01ee0400491ee0),
([c7,n4,d0,b0,c5,a0,c0,c6,c8],0x100000000000000001f006058038001f001f00380000000000),
([c7,d5,d0,b0,c5,a0,c0,c6,c8],0x100000000000000001f0060038001f001f00380000000000),
([c7,L8,d0,b0,c5,a0,c0,c6,c8],0x100000000000000003a002003800001f0580380000000000),
([c7,d0,j3,b0,c5,a0,c0,c6,c8],0x1000000000003a00000001f058038003a00200380000000000),
([c7,d5,b0,q1,c5,a0,c0,c6,c8],0x10000000000001a01a000000000301e030030000000000),
([c7,d0,b0,L6,c5,a0,c0,c6,c8],0x1000000000003a0001e06e0000000300301e03000000038000),
([c7,d5,b0,d4,c5,a0,c0,c6,c8],0x1000000000000501d000000000304c030030000000000),
([c7,f6,b0,d4,c5,a0,c0,c6,c8],0x10002d000000001904c005019c0000000304c005c030000000000),
([c7,d0,b0,d4,c5,a0,c0,c6,c8],0x1000000000003f0001e06e0000000300305c030000000000),
([c7,j3,b0,d4,c5,a0,c0,c6,c8],0x1000000000000501906d0000000004c0305c028b0000000000),
([c7,d5,b0,c5,i8,a0,c0,c6,c8],0x1000000006901d0000000000000201802000000000000),
([c7,d0,b0,c5,i8,a0,c0,c6,c8],0x1000000018f00018f0000000000001f00200000000006e00),
([c7,d5,b0,c5,l5,a0,c0,c6,c8],0x1000000020381c038600201c060000000002018020000020000690003),
([c7,d0,b0,c5,w8,a0,c0,c6,c8],0x10000000381800180385800018018000000001f00203858006e001f000019b0003),
([c7,d5,b0,c5,e5,a0,c0,c6,c8],0x1000000003803800002000000000203818020000020000690069079),
([c7,d0,b0,c5,e5,a0,c0,c6,c8],0x10000000380003800018000000006e01f00203800001f000019b0018f079),
([c7,b0,c5,r5,e5,a0,c0,c6,c8],0x1000000038038000401800000000000000000400006907900),
([d1,c7,b0,c5,j2,a0,c0,c6,c8],0x10000001a0303d00000001a1ab000001a00301a03d01a01a0070301a06001a000),
([c7,b0,d4,c5,j2,a0,c0,c6,c8],0x10000000304c00000003004c00000000000000000007),
([d1,c7,b0,c5,d6,a0,c0,c6,c8],0x1000501a01a001a29d005000004e01a4e0000000501a0501a01a00704f01a06001a01800),
([e4,c7,b0,c5,d6,a0,c0,c6,c8],0x100001a0004f00000004e04e000002b000000004e04f000004e070),
([c7,d0,b0,c5,d6,a0,c0,c6,c8],0x100003f0002e00000001801800000002e0000018000000000),
([c7,b0,d4,c5,d6,a0,c0,c6,c8],0x100000002e005000002e02e0000000000000000000007),
([d1,c7,b0,c5,i9,a0,c0,c6,c8],0x1000001a02c001a1c01a30000001a7c000001a002c01a01e01a01a00701a2c01a3f01a6001a0400),
([e4,c7,b0,c5,i9,a0,c0,c6,c8],0x1000001a049001a01a3c0000007c1a000001a2b004900001a007c049007c6001a07c07c70),
([c7,d0,b0,c5,i9,a0,c0,c6,c8],0x1000003f048003a01f0000003a000003a003a0061d001f03a003a00003a0007c),
([c7,b0,d4,c5,i9,a0,c0,c6,c8],0x10000006d004c0300000028b002e01d0000000000000000007),
([c7,b0,c5,i8,d6,a0,c0,c6,c8],0x100000002f002f00000000000000000204e000000000),
([c7,b0,c5,e5,d6,a0,c0,c6,c8],0x10002b070002f002f007007007000180070070000380002f00007904e00),
([c7,b0,c5,d6,a0,x5,c0,c6,c8],0x1000000000004f00500000004f04f00001a001e000000000),
([c7,d0,b0,c5,a0,h9,c0,c6,c8],0x100004800000000006e000000004800200058000000000),
([c7,b0,c5,d6,a0,k6,c0,c6,c8],0x10002b07007000002e005000000702e02e070070000050004e7001e00),
([c7,d0,b0,c5,a0,L7,c0,c6,c8],0x1000048005800058000005800000000480020058058004800019b00001e),
([d1,c7,b0,c5,a0,g0,c0,c6,c8],0x100002c0503d0002c000000001e0002c002c01ea01e001ea0002c01ea1cd02f0001ea00),
([e4,c7,b0,c5,a0,g0,c0,c6,c8],0x1000049002b00049000001ea002b000000490001ea0001ea04900501ea001ea01ea0),
([c7,d0,b0,c5,a0,g0,c0,c6,c8],0x100003a0000058000006e000000004800200058004800019b0001e01992a),
([c7,b0,c5,d6,a0,d9,c0,c6,c8],0x10007e0180018000002f002f000180180180018000002e002e0702f0004e004f00),
([c7,d0,b0,c5,a0,e8,c0,c6,c8],0x100004800580580180580018018018006e0000006e0480020580018004800019b006e001bc),
([c7,b0,d4,c5,a0,e8,c0,c6,c8],0x100006d05c02d5c05c02e05c006d02e07a0001bc02e01bc01bc5c01bc0000000006d0000000),
([d1,c7,b0,c5,a0,e7,c0,c6,c8],0x103d0003d300005003d2c0007f03d7f00001c03d000501be03d03d01be002d03c003d01be3d01d1be01af00),
([e9,c7,b0,c5,a0,e7,c0,c6,c8],0x101a90003c00006001d0007f07f1d00001d01d70003c0001d0001be03c001d01be1d001be01be2d0),
([c7,d5,b0,c5,a0,e7,c0,c6,c8],0x107b000200006001d00020200001c01d0002001d02001af0020001d00001be),
([c7,b0,d4,c5,a0,e7,c0,c6,c8],0x104c00030000005c0007a01e00190000501af0002d0000000000002d),
([d1,c7,b0,c5,a0,q6,c0,c6,c8],0x1000003d000002c00002ac000000002c029c03d02c029c002d02c029c03d02c29c02c000),
([c7,b0,d4,c5,a0,q6,c0,c6,c8],0x1000004c000005c000028b002d04c02d02d06d00000000028b0002d00002d),
([c7,d5,b0,c5,a0,c0,d8,c6,c8],0x1000500000000000000000003000600000000000),
([c7,d0,b0,c5,a0,c0,d8,c6,c8],0x1004800000001e00006e000000000300001d0000000000),
([c7,j3,b0,c5,a0,c0,d8,c6,c8],0x10003c00000018b000000018b000000000601d0000000000),
([c7,b0,c5,e5,a0,c0,d8,c6,c8],0x100790792b00000070018b0079000000000300380000079079000000),
([c7,b0,c5,d6,a0,c0,d8,c6,c8],0x10000000000029d0000000007a000050001e0000000005),
([c7,b0,c5,i9,a0,c0,d8,c6,c8],0x10007a0000000600006000000000020001e0000000001e),
([c7,b0,c5,a0,g0,c0,d8,c6,c8],0x10019901992b000018b001991d0600001d0000199000018b0020000018b01cd0001d0001e),
([c7,b0,c5,a0,e8,c0,d8,c6,c8],0x1001bc07a000018b001bc001d07a0000000000001bc2000001bc01bc000000),
([c7,d5,b0,c5,a0,c0,g8,c6,c8],0x1006050601c0000000060600000000207b00002002006901a00003),
([c7,d0,b0,c5,a0,c0,o6,c6,c8],0x1001f00000001f01f0006e180000000001f00006202001f0019b000003),
([d1,c7,b0,c5,a0,c0,d3,c6,c8],0x1002c050000001a000000030003d000302b00307000302b006071d06f00),
([e9,c7,b0,c5,a0,c0,d3,c6,c8],0x10070500000000001a800007000005001a800001a80501a801a806006f01a80),
([L3,c7,b0,c5,a0,c0,d3,c6,c8],0x1003050000001a0000000000000302a00602a000302a00602a5e06f00),
([e4,c7,b0,c5,a0,c0,d3,c6,c8],0x1002b4902b0000001a2b00001a80000000005001a800001a802e001a8001a85e06f01a80),
([q5,c7,b0,c5,a0,c0,d3,c6,c8],0x1002a050000001a00002a00002a000005b000000001a801a80605b06f01a80),
([c7,d5,b0,c5,a0,c0,d3,c6,c8],0x100050000000000000000000207006006f0020069000003e2a),
([c7,d0,b0,c5,a0,c0,d3,c6,c8],0x1003a00000001f00006e0000000001f000075e06f001f0019b000003e2a),
([c7,j3,b0,c5,a0,c0,d3,c6,c8],0x100050000005b000000000000002800605b06f0028001ee000030283e),
([c7,b0,c5,i8,a0,c0,d3,c6,c8],0x1002018000000001a801a801a8001a8000000002af00001a8003e0000000),
([c7,b0,c5,n5,a0,c0,d3,c6,c8],0x1005b050000000020700600005e0006f000000002001a0003e2a00),
([c7,b0,c5,d6,a0,c0,d3,c6,c8],0x1007070000700002e0070700007002e070000007005004e0003e2a00),
([c7,b0,c5,i9,a0,c0,d3,c6,c8],0x100702e0000070060070706000070007007000070028007c00073e00),
([c7,b0,c5,a0,h9,c0,d3,c6,c8],0x1005b01cf00003e1902b0203e000000005e006f0001cf00020003e0000000),
([c7,b0,c5,a0,e8,c0,d3,c6,c8],0x1005b02e00002802b02005e02e0000006f0006f002af0002006f05b001bc002a006f0),
([c7,b0,c5,a0,c0,d8,d3,c6,c8],0x100618b003e5b0060000000606000006f06000003e200003e006000003),
([c7,b0,c5,a0,c0,m5,d3,c6,c8],0x100500300000000705075e00002dd06f0000000000502a0503e2a0000),
([c7,b0,c5,a0,c0,L4,d3,c6,c8],0x10005002b0000060005b05b000006f0000000000280030283e0000),
([c7,d5,b0,c5,a0,c0,e0,c6,c8],0x100601c2060200000007b00000060002020606060060020069000006a),
([c7,g4,b0,c5,a0,c0,e0,c6,c8],0x1004b018040000020019c000004018000600401800060004001890000306a),
([c7,d0,b0,c5,a0,c0,e0,c6,c8],0x100183a001f000001f006e000018000180001801f0018006018001f0019b000006a),
([c7,b0,d4,c5,a0,c0,e0,c6,c8],0x100304c0307a00005c0004c0007a06a07a06a2f06a06000030002d006a0000000),
([c7,b0,c5,s0,a0,c0,e0,c6,c8],0x1004018040000000401800000000000020002f004001ab0006a00),
([c7,b0,c5,d6,a0,c0,e0,c6,c8],0x1001801806000600002f001800000001801800070006201802f004e0006a00),
([c7,b0,c5,a0,c0,d8,e0,c6,c8],0x10018b006a0006000000060600000000006a2060006a0000000),
([c7,b0,c5,a0,c0,d3,e0,c6,c8],0x10028006006f0600000070605e06f0006f000002000002002a06a06000),
([c7,b0,c5,d6,a0,c0,h7,c6,c8],0x1006060600000002f000000018002f02f000507005002f004e000500),
([d1,c7,b0,c5,a0,c0,i0,c6,c8],0x1002c0502c0002c02c001a0002c002c0002c002c002c01dd01dd0501dd00502c01dd02c0602c000),
([e4,c7,b0,c5,a0,c0,i0,c6,c8],0x10049049049000490000001800490005004900490000001dd049001dd01dd01dd0050),
([c7,d0,b0,c5,a0,c0,i0,c6,c8],0x100480580480004800000058005800000580048005801f058000480019b000001dd1bf),
([c7,b0,d4,c5,a0,c0,i0,c6,c8],0x1006d05c06d0006d05c000005c005c01bf0505c1bf0600000002d0006d00000005),
([c7,b0,c5,a0,c0,d8,i0,c6,c8],0x10018b0601bf006060000600000000060000601bf2001d001bf00000005),
([c7,b0,c5,a0,c0,d3,i0,c6,c8],0x1005b05e06006060000600000006f005e000020002d005b003e2a01dd1bf0000),
([d1,c7,b0,c5,a0,c0,k1,c6,c8],0x100000030002c0000289000002c00002c01ec02c0301ec002b02c002c1ec02f02c01800),
([e4,c7,b0,c5,a0,c0,k1,c6,c8],0x1000000000490000289000002b00000000001ec0490000028902b0),
([c7,d0,b0,c5,a0,c0,k1,c6,c8],0x1000000000580000180000000003a0000018000000000),
([c7,b0,d4,c5,a0,c0,k1,c6,c8],0x100000030005c000028b00000006d00000000000000002b),
([c7,b0,c5,a0,c0,d8,k1,c6,c8],0x100000000000001d018b0000000000302000000000003),
([c7,b0,c5,a0,c0,d3,k1,c6,c8],0x100002b002b00000005b05b00006f02b000002b0000028002b3e01ec0000),
([c7,d5,b0,c5,a0,c0,c6,l8,c8],0x1000001d0000000000000000030007b0018000000000),
([c7,b0,c5,a0,g0,c0,c6,l8,c8],0x1019900001cd0028801991c8001c800001c80001990001c80028801991e00000019900019901c8000),
([c7,d5,b0,c5,a0,c0,c6,L1,c8],0x101c01c0007b00000001c000000000020007b00180020690000001e),
([d1,c7,b0,c5,a0,c0,c6,i3,c8],0x102c01c0003d0001a00000000001c001c001e001c03d070001e001c03d071ae028a1800),
([e9,c7,b0,c5,a0,c0,c6,i3,c8],0x103b03b0001a900000003b0000700070001e03b000003b01e03b03b01a90028a1803b0),
([c7,d5,b0,c5,a0,c0,c6,i3,c8],0x1001c0001d00000000000000001c0200707b0028a18002069000001c01982a),
([c7,b0,c5,a0,h9,c0,c6,i3,c8],0x1019d019d0001cf1d0019d01981cf02b019800000001ae0001ae0019d0001cf01981c00019801cf000000),
([c7,d5,b0,c5,a0,c0,c6,i7,c8],0x101c01c0007b0000000007b000000002e01c01c07b001c002e06900000019a),
([c7,b0,d4,c5,a0,c0,c6,i7,c8],0x1028b4c04c0004c0005c0000004c02e019a019a4c04c019a02e00000000019a0000000),
([d1,c7,b0,c5,a0,c0,c6,l0,c8],0x102c01c0003d00001a02c001c00000000002c01c01c03d02c001c02c01c01c03d001800),
([c7,b0,d4,c5,a0,c0,c6,l0,c8],0x106d06d0004c000005c005c00002cd05c2cd04c04c005c000000006d00000001c),
([d1,c7,b0,c5,a0,c0,c6,f5,c8],0x103b2c00000001a3b00003b000003b00000503b03b03d03b001c03c01c01c0601c1d01d800),
([e9,c7,b0,c5,a0,c0,c6,f5,c8],0x103b000000000003b000005000003c0000003b03c03b03b06001d8050),
([c7,d5,b0,c5,a0,c0,c6,f5,c8],0x101c000000000001c00000000001b801c01c06001d80050690000005d3b),
([c7,b0,d4,c5,a0,c0,c6,f5,c8],0x1028b4c00000005c00004c00005d1905d4c04c05d05d601d8000000005d00000001c),
([c7,b0,c5,a0,h9,c0,c6,f5,c8],0x101cf0000005d1905d1cf01cf05d00000001cf0001d80001cf0005d1c0005d0000000),
([c7,b0,c5,a0,g0,c0,c6,f5,c8],0x106c0000006c01d1cd01cd0600001d0001cd0001d8006c020000006c01992a0001d3b000),
([c7,d5,b0,c5,a0,c0,c6,c8,c9],0x1005001d000000000000000000001030040000502006b00),
([c7,f6,b0,c5,a0,c0,c6,c8,c9],0x10010000105000019c00000019000000190100040004b01010504b00),
([c7,d0,b0,c5,a0,c0,c6,c8,c9],0x100000001e00006e00000000000030030040003a00101e03a00),
([c7,b0,c5,e5,a0,c0,c6,c8,c9],0x100792b007900070000793800404100000400038000000000790790790790079),
([c7,b0,c5,j2,a0,c0,c6,c8,c9],0x10010000000000010000000040300000300001010006b03),
([c7,b0,c5,d6,a0,c0,c6,c8,c9],0x10000000000000050000000405000001e0000010006b05),
([c7,b0,c5,a0,e7,c0,c6,c8,c9],0x1000100000190005000001af0003c0400500010500005f001003c05f05),
([c7,b0,c5,a0,c0,d3,c6,c8,c9],0x1002b003030103e00003e7000006f3e000400030010000001bb050303e10503e1bb03),
([c7,b0,c5,a0,c0,e0,c6,c8,c9],0x1003c006a400406a003c00600000004000403000400040006a06a06a06a006a),
([c7,b0,c5,a0,c0,c6,i3,c8,c9],0x10019810102b01001980010019870000019828a00400001c03f000100001da01010101e01981da01e),
([c7,b0,c5,a0,c0,c6,i7,c8,c9],0x10019a400100019a001004f000000000404019a1c004000000019a019a019a019a0019a),
([c7,b0,c5,a0,c0,c6,f5,c8,c9],0x1005d101010005d00005d6000001d85d00400005d1c0010000001ef01010105d3c05d1ef05),
([c7,d5,b0,c5,a0,c0,c6,c8,r6],0x1001f01c061d000000020000000000000202002006900000003),
([c7,d0,b0,c5,a0,c0,c6,c8,f9],0x100001f01f001f01f0006e18038000000000003a001f01f01f0019b01f0000003),
([d1,c7,b0,c5,a0,c0,c6,c8,d2],0x1003003d0001a00000000002c0030000302b03070000302b3f02070400),
([e9,c7,b0,c5,a0,c0,c6,c8,d2],0x1001e0071d000700007d0000000701b8007d07d0000007d07d007d3f01b8007d07d0),
([k3,c7,b0,c5,a0,c0,c6,c8,d2],0x10029002d0001a2d00007d0000001902d02d02d07d00190000007d01907d3f007d07d07d0),
([e4,c7,b0,c5,a0,c0,c6,c8,d2],0x100002b0001a2b00007d0000004902b02902b07d07d02e000007d07d02e001b807d07d07d0),
([M0,c7,b0,c5,a0,c0,c6,c8,d2],0x10030030001a0000000000590030000302a0302a0000302a290202a07d00),
([c7,d5,b0,c5,a0,c0,c6,c8,d2],0x1001f001d00000000000000020000072902004006900000004a2a),
([c7,f6,b0,c5,a0,c0,c6,c8,d2],0x1002900002d02000019c0000004b02900204b0019029002d02d4001e901900000304a2a),
([c7,d0,b0,c5,a0,c0,c6,c8,d2],0x100000001f00006e0000003a002900001f00207040019b01f0000004a2a),
([c7,b0,c5,i8,a0,c0,c6,c8,d2],0x1001800200000007d007d407d407d0000000007801aa019e07d000000000),
([c7,b0,c5,j2,a0,c0,c6,c8,d2],0x1002900700000007002900070000074000702d0070701ab000004a2a00),
([c7,b0,c5,d6,a0,c0,c6,c8,d2],0x100007002b070000707001b8007000007400070290070704e000004a2a00),
([c7,b0,c5,r9,a0,c0,c6,c8,d2],0x1001f0020000070000729020019e0000040000200001a00002a04a2a00),
([c7,b0,c5,a0,e7,c0,c6,c8,d2],0x10002902d0002d0190002002b002d01af2d000202d40005f02d02902d02d02d01be0190002d4a000),
([c7,b0,c5,a0,x2,c0,c6,c8,d2],0x1002900002d00190290020000704b000040004b002d02900030190004a2a000),
([c7,b0,c5,a0,c0,d8,c6,c8,d2],0x100004a204a04a2b0600001d00070030004a000018b02904a2029018b030304a029000003),
([c7,b0,c5,a0,c0,e0,c6,c8,d2],0x1001f002002b401b0020060007000040004000780201aa019e0406a0004a2a0000),
([c7,b0,c5,a0,c0,k0,c6,c8,d2],0x1000001f0029000201f0007003a0004000018800029000301f004a2a0000),
([c7,b0,c5,a0,c0,c6,l8,c8,d2],0x100304a0000290029001c80070003004a00000288030780290288078004a0004a000),
([c7,b0,c5,a0,c0,c6,i7,c8,d2],0x100420029000290029002e00700000004040001aa207801aa019e0019a004a2a00000),
([c7,b0,c5,a0,c0,c6,f5,c8,d2],0x1002920290290001b000061d0070001d81b8004000001ef029207802906c07805d3b03f04a2a00000),
([c7,b0,c5,a0,c0,c6,c8,c9,d2],0x103000104a2b00304a2d03000000000000003003f01900030004a2e04a190003),
([c7,d5,b0,c5,a0,c0,c6,c8,g7],0x1001c2ad0061d0000000000000000002001f02002006900000001db),
([c7,d0,b0,c5,a0,c0,c6,c8,g7],0x1000018000583a000006e0001800000001803a00201f00019b03a0000001db),
([c7,b0,d4,c5,a0,c0,c6,c8,g7],0x1004c0030005c000000006d01db01db02e01db01e000000000028b000000),
([c7,b0,c5,d6,a0,c0,c6,c8,g7],0x1000018007e0180000180002f000000018075a000001f004e000001db00),
([c7,b0,c5,a0,c0,d8,c6,c8,g7],0x100001db01db03c000000001e000000000001db2000001db01db00000),
([c7,b0,c5,a0,c0,d3,c6,c8,g7],0x1002b001bb01bb02e00000700020006f000001bb002af000002a01bb001db0000),
([c7,b0,c5,d6,a0,c0,c6,c8,f8],0x1000060602f000000002f0018000002f0750700002e004e000004f00),
([d1,c7,b0,c5,a0,c0,c6,c8,g6],0x1005002c3d00000002c00002c02c0000001cb02c01cb01e01cb001e01cb02c03f1cb02f00400),
([e4,c7,b0,c5,a0,c0,c6,c8,g6],0x100004900000001800004905000000049000001cb01cb01cb4900500401e0),
([c7,d0,b0,c5,a0,c0,c6,c8,g6],0x100005800000005800005800000005801f00200580019b0480000001cb18e),
([c7,b0,d4,c5,a0,c0,c6,c8,g6],0x1005c002d5c00000005c00005c018e5c018e0501d18e005c0000000006d0000001e),
([c7,b0,c5,a0,c0,d8,c6,c8,g6],0x1000018e1d018e050600000000000018e001d01d00018e20000018e018e000001e),
([c7,b0,c5,a0,c0,d3,c6,c8,g6],0x1002b00205b0505e0000000006f0005e005e02001ac000003e2a05b001cb18e0000),
([c7,b0,c5,a0,c0,c6,l8,c8,g6],0x10018e1c8018e00001c80018e1d00000001c80018e0001c801c8001e00000018e00018e000),
([c7,b0,c5,a0,c0,c6,i3,c8,g6],0x1001ae1ac019d02b019d001ae001ac1d00000001ae001ae0001ae01c019d0001ac0001982a019d01ac1cb00000),
([d1,c7,b0,c5,a0,c0,c6,c8,d7],0x1003b503d00001a2c0002c018d00018d00000000303018c03018c003018c603018c0606000),
([e9,c7,b0,c5,a0,c0,c6,c8,d7],0x1003c01a90000000018d00018d00500000000000018c060018c060002f80),
([e4,c7,b0,c5,a0,c0,c6,c8,d7],0x100000001a4900049018d00018d00500000003c0000018c018c603c00018c0030),
([c7,d5,b0,c5,a0,c0,c6,c8,d7],0x1001c207b000000006000600000000600606000069000000018c19f),
([c7,d0,b0,c5,a0,c0,c6,c8,d7],0x100000001f0004806e180001f000000001f1901f000600019b01f00000018c19f),
([c7,b0,d4,c5,a0,c0,c6,c8,d7],0x1004c04c00005c0006d0300030019f19019f07a019f06000000000019f0000003),
([c7,b0,c5,i8,a0,c0,c6,c8,d7],0x1001801f800000001cc018d0018d0018d000000020000018d000000000),
([c7,b0,c5,e5,a0,c0,c6,c8,d7],0x1002b1801f8000070001cc019002f00600004000380000000790000018c00),
([c7,b0,c5,d6,a0,c0,c6,c8,d7],0x1006000006000060600600180006006072f0000062004e0000018c19f00),
([d1,c7,b0,c5,a0,c0,c6,c8,g5],0x100003d03d03d03b1a003b003b003b0003b003b00003b028e03b03d03b001c03b03b4f03b03d03b01800),
([e9,c7,b0,c5,a0,c0,c6,c8,g5],0x100001a901a901a903b00003b003b0001e003b00000000003b03b03b03b01a9001802e0),
([c7,d5,b0,c5,a0,c0,c6,c8,g5],0x100007b07b07b01c00001c001c000001c00001c01c01c07b0018006900000001ba3b),
([c7,b0,d4,c5,a0,c0,c6,c8,g5],0x100004c04c04c04c006d004c004c0001ba4c01ba04c01ba02e01ba0004c0000001ba0000001c),
([c7,b0,c5,a0,c0,d8,c6,c8,d7],0x1000019f019f000000600060600000600600019f20000019f0000003),
([c7,b0,c5,a0,c0,d3,c6,c8,d7],0x10000606000000600060606f00006001900000003e2a0190018c19f0000),
([c7,b0,c5,a0,c0,e0,c6,c8,d7],0x1000000000006000601cc00000001b19000201b0006a00018c01b000),
([c7,b0,c5,a0,c0,c6,f5,c8,g6],0x1001d1ac06c01ac0001b0000000001d80040001d01c1d002000005d3b06c01cb18e00000),
([c7,b0,c5,a0,c0,c6,c8,c9,d7],0x1019f000103c010019f000000000000003030300000190003c0190003),
([c7,b0,c5,a0,c0,c6,c8,d2,d7],0x10190002b2901f029001b0000000000000019000290290004a2a018c19f0300000),
([c7,b0,c5,a0,c0,c6,c8,d7,M7],0x100003c01b0100000601b0001b019f01b0001b0019f201b000000018c019f019f00003),
([c7,b0,c5,a0,c0,c6,c8,d7,n6],0x100007a02b1b029000006060001b01b01b0001b000190029000018c19f02a1b01900000),
([c7,b0,c5,a0,c0,c6,c8,d7,x3],0x100002f01b1901f8000006060001cc0000000201b1900000018c018d1b000000),
([c7,b0,c5,a0,c0,c6,c8,c9,g5],0x1010000100101ba01010100000000000101ba1c001000010001010001ba28e),
([c7,b0,c5,a0,c0,c6,c8,d2,g5],0x10291f0000290029029029029029000000000001881f000290290004a2a01ba3b000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b27_P b27_d 900 p.2 b27_d)
noncomputable def b27_D8 : List StD := ([
([c7,b0,a0,c0,e3,t0,c8],0x101b901b9001b907e02f01b900001b902b39802b02b7e001b904f007e005),
([c7,b0,y8,a0,c0,c6,c8],0x101c00000000007070000400000),
([c7,b0,a0,d9,c0,c6,c8],0x1018000000000040700004000004e),
([c7,b0,d6,j0,c0,c6,c8],0x10007e18001807e00000018077e0180001a01a01a001a),
([c7,b0,a0,Y7,c0,c6,c8],0x1018000000000040180000401a00001a),
([c7,b0,a0,Y9,c0,c6,c8],0x1018000000000040180000401a00001a),
([c7,b0,f4,m6,c0,c6,c8],0x101801f901f90180180180001f90075a01801f9018001a01a01a01a001a),
([c7,b0,a0,m6,c0,c6,c8],0x10180000004000040180000401a00001a),
([c7,b0,c5,a0,c0,c6,k8],0x101c062ae01c00001f01c03860070707003801a001a001a0),
([c7,b0,c5,a0,k7,c6,c8],0x101c01b29e01c0000201c01b0070707003801a001a001a0),
([c7,b0,c5,a0,e0,c6,f3],0x100001d190001ca0000200020030002981d003),
([c7,b0,a0,c0,t0,c6,c8],0x10180000000000402b00004000005),
([b0,c5,a0,c0,c6,p3,c8],0x101010101010103f01e010101fc04d1fc04d0104d1fc03f030101020281fc),
([c7,c5,a0,c0,c6,Z0,c8],0x100290029002902dc002dc02901eb0029029072dc0190002a02a02a),
([b0,c5,a0,j4,c6,c8,c9],0x100101068010101e01901010681fb01fb04d010391fb01e0190101020281fb),
([b0,c5,a0,c0,c6,c8,V5],0x10010101010101e03f010100000030280101020),
([b0,c5,f4,c0,c6,c8,c9],0x10010010010000105a004d05a04d00010102e05a),
([b0,f7,a0,c0,c6,c8,c9],0x100104068040105040101ad040404d0390400404d0101ad039),
([b0,a0,g9,c0,c6,c8,c9],0x1001040680401040404d039006b06b06b06b030401010406b),
([b0,a0,d9,c0,c6,c8,c9],0x10004d0390404d0404039039006b06b06b06b050404d050406b),
([c5,a0,c0,i6,c6,c8,c9],0x10001050280280680101010501901ad0201ad01eb01eb0390281eb0390391eb),
([b0,a0,c0,h8,c6,c8,c9],0x1000404040390680404d03901e0404d0401ad01e0404d040102),
([b0,c5,a0,c0,c6,c9,o5],0x10101010106801019050101ad01904b010390394b0190010101ad039),
([c7,c5,a0,j4,c6,c8,d2],0x10002900290290019029029001fb078029071aa001902902902a38c02a1aa),
([c7,f7,a0,c0,c6,c8,d2],0x100290402d040290204029029040407801aa04030402902901b804),
([b0,c5,a0,c0,c6,c9,f9],0x101f018a001f018a018a01f01e04804818a01f03a018a01f03a4801f0018a01f04801f),
([b0,c5,a0,c0,c6,c9,f8],0x104f0002f01fd01fd002990002f05a01fd02f0054f0501fd05005a2f),
([b0,c5,a0,c0,c6,c9,f3],0x10101001068010190501ad01ad01905f0390390395f019030101020395f),
([b0,c5,a0,c0,c6,f3,p4],0x100010101010501901ad01ad028c019039039028c3903019010102028c39),
([c7,b0,q8,c5,a0,e7,c0,c8],0x1000000007a0002eb0000002d000000000002d),
([c7,b0,d6,a0,d9,e7,c0,c8],0x1000007e0060007e02f0000002b00000000000),
([c7,d0,b0,c5,a0,c0,n9,c8],0x100000000000000003000000000000),
([c7,b0,c5,d6,a0,c0,n9,c8],0x1000000029d00000007a000000000000002b),
([e4,c7,b0,c5,a0,c0,m5,c8],0x10000000000000000000002a02e000000),
([c7,b0,c5,d6,a0,c0,m5,c8],0x1000070002e00000002e00000000000000),
([c7,b0,c5,d6,a0,c0,s1,c8],0x1000060002f00000001ed00000000000000),
([c7,b0,c5,d6,a0,e7,e0,c8],0x1000060002f07e0001ed0007e07e00200007e02f000000),
([d1,c7,b0,c5,a0,c0,e3,c8],0x100002c02c0005002c0000002c02b0502c002b02c0501b0607e00),
([W9,c7,b0,c5,a0,c0,e3,c8],0x100004900000049000000000001fe049001b007e02b0),
([e4,c7,b0,c5,a0,c0,e3,c8],0x100004900000049000000000002b04900007e02b0),
([c7,z0,b0,c5,a0,c0,e3,c8],0x10000480000005800000048001b005800000000),
([c7,d0,b0,c5,a0,c0,e3,c8],0x1000048000000580000004800005800000000),
([c7,b0,d4,c5,a0,c0,e3,c8],0x100006d0000005c00005c000000000000002b),
([c7,b0,c5,a0,c0,d8,e3,c8],0x100000006006000001b01b000200000000005),
([c7,b0,c5,a0,c0,d3,e3,c8],0x1002b02b002b006005e0002b02b05e05e002b000005b001fe0000),
([c7,b0,c5,d6,a0,e7,h7,c8],0x1000060002f000007e007e0002b00000000000),
([c7,b0,c5,a0,c0,e3,h7,c8],0x101b0001b0006000001c902f001c9002002b0006c01fe00000),
([c7,b0,c5,a0,c0,e3,X0,c8],0x10000000288000000001c80050000000001c800),
([c7,b0,c5,a0,c0,e3,X1,c8],0x102b019d0002b0019d002b0002b02b001ae02b0002b01ae0019d01fe2b00000),
([c7,g4,b0,c5,a0,e7,c6,c8],0x101c000020038f0000201c001c000000002000007a0),
([d1,c7,b0,c5,a0,j4,c6,c8],0x103b000003d0003d0003b001c001e02a03d02a0001e02a03d02a1d01ff00),
([e9,c7,b0,c5,a0,j4,c6,c8],0x103b000001d0001d002a002a0001e000002a01e02a01d001ff02a0),
([c7,d5,b0,c5,a0,j4,c6,c8],0x101c000001d0001d0000001c020701d001ff002000001c02a68),
([c7,d5,l9,c5,a0,c0,c6,c8],0x100000000000000002001b0000000000),
([c7,d5,g4,c5,a0,c0,c6,c8],0x10001c0000380001e80000002001b0000000000),
([d1,c7,q4,c5,a0,c0,c6,c8],0x1000000000000000001c002c0002c000000),
([d1,c7,p0,c5,a0,c0,c6,c8],0x1000000000000000003b003b0003000000),
([d1,c7,b0,c5,f4,c0,c6,c8],0x10003d001a000001a00000028e01a03d01a00701a4f01a0601a01a1800),
([d1,c7,x6,c5,a0,c0,c6,c8],0x1000000000000000001c002c000188000000),
([d1,c7,s8,c5,a0,c0,c6,c8],0x1000000000000000003b003b000188000000),
([c7,d5,e6,c5,a0,c0,c6,c8],0x100000000000000002c003000001c00000),
([r7,d5,b0,c5,a0,c0,c6,c8],0x10000000000000000201a07b006900200000069),
([c7,Q1,b0,c5,a0,c0,c6,c8],0x1000000000000000048001b0000000000),
([c7,l9,d0,c5,a0,c0,c6,c8],0x1000000000001f001b000000000000000),
([c7,g4,d0,c5,a0,c0,c6,c8],0x10001c0000380001801f001b000000000000000),
([c7,z3,b0,c5,a0,c0,c6,c8],0x10000000380000000004000000000000),
([c7,V1,b0,c5,a0,c0,c6,c8],0x1000000000000000048001b0000000000),
([c7,z5,b0,c5,a0,c0,c6,c8],0x1000000038000001c00004000000000000),
([c7,P2,b0,c5,a0,c0,c6,c8],0x1000000000002f000002f000000000000),
([c7,Q9,b0,c5,a0,c0,c6,c8],0x100000000000000002f000000000000),
([c7,R6,b0,c5,a0,c0,c6,c8],0x1000000000002f000002f000000000000),
([c7,V2,b0,c5,a0,c0,c6,c8],0x100000000000000002f000000000000),
([c7,z8,b0,c5,a0,c0,c6,c8],0x10000000380000000004000000000000),
([c7,z0,b0,c5,a0,c0,c6,c8],0x1000000000000000048000000000000),
([c7,X3,b0,c5,a0,c0,c6,c8],0x10001c000000002000002000000000000),
([e9,e6,b0,c5,a0,c0,c6,c8],0x1000000000002c01e050000000002c01ee050001ee2802c),
([m9,d0,b0,c5,a0,c0,c6,c8],0x100000000000000004800201a018f004800000019b),
([c7,d0,e6,c5,a0,c0,c6,c8],0x10000000000000000300300000001e000),
([c7,y0,b0,c5,a0,c0,c6,c8],0x10000000000000000001b0000000000),
([c7,V4,b0,c5,a0,c0,c6,c8],0x10000000000000000001b0000000000),
([e4,e6,b0,c5,a0,c0,c6,c8],0x1000000000002e00501c000000002e00501ee001ee1c03f1c),
([c7,P5,b0,c5,a0,c0,c6,c8],0x10000000000018800000001b0000000000),
([c7,R8,b0,c5,a0,c0,c6,c8],0x10000000000018800000001b0000000000),
([c7,X5,b0,c5,a0,c0,c6,c8],0x10000000000018800000001b0000000000),
([c7,W6,b0,c5,a0,c0,c6,c8],0x100000003800004b000004b000000000000),
([d1,b0,q7,c5,a0,c0,c6,c8],0x100001a0000006901e01a050002a800500001e00000690),
([c7,b0,Q6,c5,a0,c0,c6,c8],0x1000000000002000000000002000000),
([d0,b0,U8,c5,a0,c0,c6,c8],0x100000000000000000000001f00602e903800),
([c7,b0,R9,c5,a0,c0,c6,c8],0x1000000000003001b000000000300000069),
([c7,b0,P7,c5,a0,c0,c6,c8],0x1000000000001e0001d001e0000001e0000001e9),
([c7,b0,P1,c5,a0,c0,c6,c8],0x1000000000002e001b000000000000000),
([c7,b0,P8,c5,a0,c0,c6,c8],0x1000000000001e001b0000000001e00000019b),
([c7,b0,O3,c5,a0,c0,c6,c8],0x1000000000006d001b0000000001bc00000069),
([c7,b0,O4,c5,a0,c0,c6,c8],0x10002f00001890002f02f000000000006a000000),
([c7,b0,O6,c5,a0,c0,c6,c8],0x100006d0000005c06d000000000001bf0000001e),
([d1,b0,q8,c5,a0,c0,c6,c8],0x10002d000000002e00501a001c001c00002e019b000019b0),
([c7,b0,S7,c5,a0,c0,c6,c8],0x1000000000003a001b000000000000000),
([c7,b0,S8,c5,a0,c0,c6,c8],0x1000000000003a001b0000000003a000000),
([d0,b0,V0,c5,a0,c0,c6,c8],0x100000000000000000000003a002003800),
([c7,b0,S0,c5,a0,c0,c6,c8],0x10000000000001bd01b0001880000001bd000001bd01ee),
([c7,b0,O5,c5,a0,c0,c6,c8],0x100000000002e02e001b00000000019a00000018f),
([d1,f6,d4,c5,a0,c0,c6,c8],0x10002d0000000001c0050003b002ca0189003000000),
([c7,b0,O7,c5,a0,c0,c6,c8],0x1000000000006d001b0000000002cd0000001c),
([c7,g4,d4,c5,a0,c0,c6,c8],0x10007a00001890007a007a00600000000000000),
([d1,j3,d4,c5,a0,c0,c6,c8],0x10000000000001c002a80003b002ca03800188000000),
([c7,b0,O9,c5,a0,c0,c6,c8],0x1000000000007a005d0000000005d0000001c),
([c7,b0,d4,c5,f4,c0,c6,c8],0x10004c0000000004c0005a00000000000007),
([c7,b0,O8,c5,a0,c0,c6,c8],0x100000000005c0001b00000000018e0000001e),
([c7,b0,P0,c5,a0,c0,c6,c8],0x10004c000000001ba001b0000000001ba0000001c),
([d0,b0,r8,c5,a0,c0,c6,c8],0x100000000000000000000003a002003800),
([c7,d0,b0,y8,a0,c0,c6,c8],0x100000000000000001f006058000000000),
([c7,b0,c5,Q7,a0,c0,c6,c8],0x100000002f0000000002f00000079000000),
([d1,c7,b0,f7,a0,c0,c6,c8],0x10001c000000003003d0000189001890003003d01e8000),
([U0,c7,b0,f7,a0,c0,c6,c8],0x1000000038000040000040189001890038040189001891e80019c0),
([e9,c7,b0,f7,a0,c0,c6,c8],0x10001d000000001b80000050000189018905018901891d0018902d0),
([c7,d5,b0,f7,a0,c0,c6,c8],0x10001c000000002000002001d0000000000),
([c7,g4,b0,f7,a0,c0,c6,c8],0x1000000038000040000040001e8000000000),
([c7,b0,d4,f7,a0,c0,c6,c8],0x10002d000000004b04c005019c02d00000000003800),
([c7,b0,U1,f7,a0,c0,c6,c8],0x1000000000004038000040000019c04000001890),
([c7,b0,c5,x8,a0,c0,c6,c8],0x10000000001b0000400790590000007902ec07902ec079079079),
([d1,b0,c5,w6,a0,c0,c6,c8],0x100000001e01a0000000000001a001e00001ab00),
([c7,b0,c5,d6,a0,c0,s6,c8],0x1000060002cc1d9000000601d900000000000000),
([z4,b0,c5,d6,a0,c0,c6,c8],0x10002b01a01a0029d005000004e04e1a000001a004f04e0004e004e),
([d1,b0,c5,k2,a0,c0,c6,c8],0x100002c01a02c001a05000000000001a002c0007c07c00),
([c7,b0,k5,r9,a0,c0,c6,c8],0x1000007019e019e072aa071b0000019e019e000200002ad0002a02db00),
([e6,b0,c5,k2,a0,c0,c6,c8],0x100002990502c02c050500000002c01e05001e002c00029902c00),
([c7,b0,c5,a0,N3,c0,c6,c8],0x100002f0000000000000000002f000000),
([c7,b0,c5,a0,N4,c0,c6,c8],0x100001e001b0000000004e00000001e04e01e04e04e007),
([c7,b0,c5,a0,N5,c0,c6,c8],0x10000001b0002c00000000001a0005907c01e01a07c007),
([c7,b0,c5,a0,Q2,c0,c6,c8],0x100005b003e000000000002ce000003e000000),
([c7,b0,c5,a0,Q3,c0,c6,c8],0x1000019d001b00000000000000001980001a000),
([c7,b0,c5,a0,S1,c0,c6,c8],0x1000001a01b0004900000000000001bd0001a0007c),
([c7,b0,c5,a0,Q5,c0,c6,c8],0x100006c005d00000000000000005d000000),
([d0,b0,c5,a0,s3,c0,c6,c8],0x100000000000000000000003a0060003a0),
([c7,b0,c5,f4,Z2,c0,c6,c8],0x10001cf000000000001a000001a00001a00000),
([c7,b0,c5,a0,Q8,c0,c6,c8],0x1000018b00000000000018b0000001990199001d0001e),
([d1,c7,c5,a0,n8,c0,c6,c8],0x10000000000000000302a03d002a003000000),
([d1,c7,b0,c5,l7,c0,c6,c8],0x1000000000002c003d00001c002c0002c003d0000),
([c7,b0,d4,c5,l7,c0,c6,c8],0x10000000000004c005c002d000000000000),
([c7,b0,c5,a0,z6,c0,c6,c8],0x100003a001b0000000000000000000000),
([c7,b0,c5,a0,S2,c0,c6,c8],0x10000288001b00000000000000001990019901c8000),
([c7,d0,c5,a0,k6,c0,c6,c8],0x100000000000000001f0060000000000),
([c7,b0,c5,a0,V3,c0,c6,c8],0x100003a03a01b0004800000000003a0003a000000),
([c7,b0,c5,a0,T9,c0,c6,c8],0x100006c001c900000000006c0000006c000000),
([d1,c7,c5,a0,j5,c0,c6,c8],0x10000000002c00000005902a01e002a005902a3f02a6000590),
([X6,c7,c5,a0,j5,c0,c6,c8],0x10000000002c00000005902a01e002a005902a3f02a6000590),
([e4,c7,c5,a0,j5,c0,c6,c8],0x10000000004900000001bd0002a0001bd002a602a001bd0),
([c7,d0,c5,a0,j5,c0,c6,c8],0x10000000004800000003a002d60003a03a0000002a),
([c7,w7,c5,a0,g0,c0,c6,c8],0x100002bc000002cf000002cf002bc0000001990019902cf000),
([c7,b0,c5,f4,Z3,c0,c6,c8],0x10001cd070070001cd0000075a00701cd0700002e0001a7000),
([c7,c5,a0,z6,j5,c0,c6,c8],0x100000003a002d600004800000003a003a00002a00),
([c7,b0,c5,a0,R2,c0,c6,c8],0x1000018b0000000000000000001bc01bc000001ab),
([c7,b0,c5,a0,U2,c0,c6,c8],0x100005b00000000000002af000005b000000),
([d1,c7,b0,a0,g9,c0,c6,c8],0x10000000000000000301ab03d001ab070301ab0601ab000),
([W8,c7,b0,a0,g9,c0,c6,c8],0x1000040000000000004000000401ab00001ab70),
([c7,z3,b0,a0,g9,c0,c6,c8],0x10000400000000000040180000040000001ab),
([c7,b0,d4,a0,g9,c0,c6,c8],0x100000000000404c002f000000000000007),
([c7,b0,q7,c5,e8,c0,c6,c8],0x10000280006d02e06006d001b000000069001bc00001bc0069),
([d1,c7,b0,a0,d9,c0,c6,c8],0x10000000000000000504e0504e04e0704f0184e0604e000),
([X2,c7,b0,a0,d9,c0,c6,c8],0x100004000000000000401800004e04000004e70),
([e4,c7,b0,a0,d9,c0,c6,c8],0x10000000000000000000004e04f00600070),
([c7,z5,b0,a0,d9,c0,c6,c8],0x10000400000000180000400000040000004e),
([c7,d0,b0,a0,d9,c0,c6,c8],0x100000000000000002e0060000000000),
([c7,b0,d4,a0,d9,c0,c6,c8],0x1000000000005a0002e000000000000007),
([d1,c7,b0,a0,j0,c0,c6,c8],0x1000000001a02c00000005907c01e007c0707c5907c18060000),
([e4,c7,b0,a0,j0,c0,c6,c8],0x1000000001a04900000001bd000007c01bd0060007c70),
([c7,d0,b0,a0,j0,c0,c6,c8],0x1000000001804800000003a00600003a0000007c),
([c7,g4,b0,a0,e8,c0,c6,c8],0x100004b0001e801800040180001e804018000004000007a0),
([c7,s2,b0,a0,e8,c0,c6,c8],0x1000000058018000018000040000004000000),
([c7,b0,d4,a0,j0,c0,c6,c8],0x10000000006d0002e00000000000000007),
([c7,b0,a0,x5,d9,c0,c6,c8],0x100000001a00000000000001a000001a000),
([c7,b0,a0,k6,d9,c0,c6,c8],0x1000000075a07070000000700702e000500004e700),
([c7,b0,k5,a0,x2,c0,c6,c8],0x10002d04b02aa00000700004b000000004b0002db000),
([c7,d0,b0,c5,a0,c0,c6,U7],0x100000000000000001f00202f018f00000000),
([c7,b0,c5,i9,a0,c0,c6,i4],0x1000001a02c001a3b01a3007c000059000001a005907c01e07c01a0028),
([c7,d0,b0,c5,a0,c0,c6,k8],0x100000000000000001f00604803800000000),
([d1,c7,b0,c5,a0,c0,c6,f3],0x10000000002980000000301df03d01df002d03003d01d1df01ca00),
([e9,c7,b0,c5,a0,c0,c6,f3],0x100000000029800000003c000001df03c001d001df01df2d0),
([c7,d5,b0,c5,a0,c0,c6,f3],0x1000000000200000002001d001ca0020000001df),
([c7,b0,d4,c5,a0,c0,c6,f3],0x100000000030019000501ca00000000000002d),
([c7,b0,c5,a0,c0,N0,c6,c8],0x103d02f0000000000007f00000000000000),
([c7,b0,c5,a0,c0,N6,c6,c8],0x103d0300000050000007f00003d0000501be03d03d01be002d),
([c7,b0,c5,a0,c0,N7,c6,c8],0x1000000000000000000000059029c05903d029c002d),
([c7,f6,b0,c5,a0,k9,c6,c8],0x10002b000000001b8000003c03b001d01891d005000001e90),
([c7,b0,c5,a0,c0,P3,c6,c8],0x101a903c0000000000007f000002b0000000001be),
([c7,b0,c5,a0,c0,P9,c6,c8],0x101a903c000000601d000007f000001d0003c001d00001be),
([d1,b0,c5,a0,c0,n9,c6,c8],0x103d028e0000002b01a0000000002b00003c001be0000),
([d5,b0,c5,a0,c0,s4,c6,c8],0x1000000000000000000000020001d000),
([c7,b0,c5,a0,c0,R1,c6,c8],0x1004a000000000000000000004a000000),
([c7,b0,c5,a0,c0,R4,c6,c8],0x1000000000000000000000018e0000001e),
([c7,c5,a0,j5,c0,d8,c6,c8],0x10002b00000020000060000000000001e00),
([c7,b0,a0,d9,c0,d8,c6,c8],0x1005a0000000000000000500000000005),
([c7,b0,a0,j0,c0,d8,c6,c8],0x10007a000000000000000200000000001e),
([c7,d0,b0,c5,a0,k7,c6,c8],0x100000000000000001f001b029e03800000000),
([k3,c7,b0,c5,a0,g8,c6,c8],0x100000000000000002000000201c0002ba00),
([c7,f6,b0,c5,a0,g8,c6,c8],0x10001c00000000200000201c0003800000000),
([c7,b0,c5,a0,c0,T4,c6,c8],0x107b030000000000007a000001c000000000),
([c7,b0,c5,a0,c0,T7,c6,c8],0x107b02000000601d00000200001d01c0002000000),
([c7,b0,c5,a0,c0,k7,c6,c8],0x1001b001b29e01c0000000001b00000700020001a000),
([c7,b0,c5,a0,c0,g8,c6,c8],0x1001b001b01c0000000005e000000005b0001a000),
([c7,b0,c5,a0,c0,Q0,c6,c8],0x1001b0000000000005e0002ce03e00003e000000),
([c7,b0,c5,a0,c0,W4,c6,c8],0x1001b001b00000000000002af000005b000000),
([d1,c7,c5,a0,c0,i6,c6,c8],0x103d000000000000000502a003d02a003c0003d02a1d01ce0),
([e9,c7,c5,a0,c0,i6,c6,c8],0x101a9000002a00000000003c002a00003c002a01d001ce0),
([Y2,c7,c5,a0,c0,i6,c6,c8],0x103d000000000000000502a003d02a003c0003d02a1d01ce0),
([c7,d5,c5,a0,c0,i6,c6,c8],0x107b00000000000000020001d001ce020000002a),
([c7,c5,Y3,a0,c0,i6,c6,c8],0x107b000000000020001d00000001ce02000002a0),
([c7,b0,c5,a0,c0,x9,c6,c8],0x10000003e00000000000000003e04f03e03e01e003e),
([c7,b0,c5,a0,c0,U4,c6,c8],0x10000005e00000000000000005b000000),
([c7,b0,c5,a0,c0,y1,c6,c8],0x1001b0000000000001b000000003e000000),
([c7,b0,c5,a0,c0,X9,c6,c8],0x1001b0000000000005e000000005b000000),
([c7,l9,c5,a0,c0,d3,c6,c8],0x1001b000000000000000000003e000000),
([c7,g4,c5,a0,c0,d3,c6,c8],0x1001b038a000000601b01b000000000002000000),
([c7,e6,c5,a0,c0,d3,c6,c8],0x1003000000000000000000003e0503e03e05003e),
([b0,r8,c5,a0,c0,d3,c6,c8],0x1002801c0000000000280003e003e0000028000003e),
([b0,c5,a0,s3,c0,d3,c6,c8],0x10070700003e003e000000000700000700000),
([c7,b0,a0,d9,c0,d3,c6,c8],0x10075a07000000000000007000005004e0000),
([c7,b0,a0,j0,c0,d3,c6,c8],0x100702e00000000070000070000028007c0000),
([c7,b0,c5,a0,c0,N9,c6,c8],0x1001b01b01b01b0000000001b01b000050001bf0001bf0005),
([c7,b0,c5,a0,c0,O1,c6,c8],0x1001b05d00000001b0000000000005d0000005),
([b0,c5,a0,c0,d3,U5,c6,c8],0x1003e002802803e00000000000002800002803e0000),
([d1,c7,b0,a0,c0,h8,c6,c8],0x103d0000000000000001e07f003d07f02d01e007f03d07f1ed00),
([e9,c7,b0,a0,c0,h8,c6,c8],0x101a90000000000000001e000007f01e007f01d007f2d0),
([Y4,c7,b0,a0,c0,h8,c6,c8],0x101804000000000000004000000400007f1ed07f2d0),
([c7,d5,b0,a0,c0,h8,c6,c8],0x107b0000000000000002002f01d00020000007f),
([c7,z8,b0,a0,c0,h8,c6,c8],0x10180400000000000000400002f0040000007f),
([c7,b0,d4,a0,c0,h8,c6,c8],0x104c00000000005f002f001e00000000000002d),
([c7,b0,Y5,a0,c0,h8,c6,c8],0x10180000000000400000000002f04000007f0),
([c7,b0,c5,a0,c0,y2,c6,c8],0x1000003c0000002ac0406a02ac04000000406a02ac06a06a02ac06a06a),
([c7,b0,c5,a0,c0,V8,c6,c8],0x1004b00020000004b0404b02d04000000404b000000),
([c7,b0,c5,a0,g8,e0,c6,c8],0x1001b01c01b07a0000005e07b005e05e0001b000202002ba0000),
([c7,b0,c5,a0,c0,T2,c6,c8],0x1001b001b0000000000000000002f000000),
([d1,c7,b0,c5,a0,i5,c6,c8],0x100000000000000005901a0301a00701a5901a29b01a1b005900),
([e4,c7,b0,c5,a0,i5,c6,c8],0x100000000000000001bd000001a01bd001a1b001bd01a70),
([c7,d0,b0,c5,a0,i5,c6,c8],0x100000000000000003a001b19003a003a0000001a),
([c7,b0,d4,c5,a0,i5,c6,c8],0x10000000000002e0190000000000000007),
([d1,c7,b0,c5,c0,s5,c6,c8],0x102c002c00000000000002c02b02c03d002d02c002c03d000),
([c7,b0,d4,c5,c0,s5,c6,c8],0x106d0000000000005c0000000000000002d),
([c7,b0,c5,i9,c0,h7,c6,c8],0x1000606029b00000000007e000070006c000000),
([c7,b0,c5,a0,c0,y4,c6,c8],0x1001b001b01b0000000001b0000050001bf0001bf0005),
([c7,b0,c5,a0,c0,W0,c6,c8],0x1001b001b01b0000000001b0000020005b0001a000),
([c7,b0,c5,e8,c0,h7,c6,c8],0x1001b01c901b07e006c001c901c907e07e01b01b000001b001c906c0001b001c90),
([c7,b0,a0,d9,c0,h7,c6,c8],0x1005a606060000001f9000007e0005070002f004e0000),
([c7,b0,c5,a0,d8,h7,c6,c8],0x10000000000000001b00000000000005),
([c7,b0,c5,a0,r0,i0,c6,c8],0x10001b01b0006000000001b000002bb002bb0000001dd),
([c7,b0,c5,a0,d8,i5,c6,c8],0x1000003c0000000000000020000000003),
([c7,b0,c5,a0,d3,h7,c6,c8],0x10002b0700707000000001b00000005000000),
([c7,b0,c5,a0,o6,i0,c6,c8],0x10001b01b001b06000000001b0000029e0029e000000),
([c7,b0,c5,a0,d3,i5,c6,c8],0x10000702e07000000007000700000280001a000),
([c7,b0,c5,a0,c0,Q4,c6,c8],0x1001b05d00000000000000000005d000000),
([c7,b0,c5,a0,i5,X7,c6,c8],0x10003c000000000000000200000000003),
([c7,b0,c5,a0,c0,T8,c6,c8],0x1001b01c900000000000000000006c000000),
([c7,b0,c5,a0,i5,X8,c6,c8],0x100702e00000000007000070000028001a0000),
([c7,b0,a0,c0,e3,t0,c6,c8],0x101b90001b900001f9001f901b90000002b002b000000000),
([c7,b0,c5,a0,c0,N2,c6,c8],0x10000001b0000000000000000000000),
([c7,b0,c5,a0,c0,P6,c6,c8],0x10000001b00000000000000000000001ec),
([d1,b0,c5,a0,c0,o0,c6,c8],0x100000050001a0000000002b00004f0011ec0000),
([e6,b0,c5,a0,c0,o0,c6,c8],0x1002e00005000500000002e0050505004f00130000),
([c7,b0,c5,a0,c0,T6,c6,c8],0x10000001b0000000000000000000000),
([c7,b0,k5,a0,c0,k0,c6,c8],0x1003a00002d1b000700003a0000002aa0003a002db0000),
([c7,b0,c5,a0,c0,k0,c6,c8],0x1003a00001b0000000000000000000000),
([c7,b0,c5,a0,c0,U6,c6,c8],0x102902900001b0000000000000000000000),
([c7,b0,c5,a0,e0,s6,c6,c8],0x10000001f80060005f001f8001f8000190001f805f00190000),
([c7,b0,c5,a0,c0,c6,N8,c8],0x1000001b00000000000059000005905901ec0301ec002b),
([d0,b0,c5,a0,c0,c6,s7,c8],0x100000000000000000000003a0001004d0),
([c7,b0,c5,a0,c0,c6,S4,c8],0x104a00001b00000000000188007802902bc07804a0004a000),
([c7,b0,c5,a0,c0,c6,S6,c8],0x1000001b00000000001c8000000018e000000),
([b0,c5,a0,c0,d3,c6,s7,c8],0x103e0002b03e02b00000000000002b000002b0000),
([d1,c7,b0,c5,a0,c0,o8,c8],0x10000000000059003d00003b003b0002b859003d003800),
([c7,b0,d4,c5,a0,c0,o8,c8],0x10000000000004c006d00188000000000000),
([c7,b0,c5,a0,c0,c6,p3,c8],0x1000001b000000000003f00010003f01010101e01981fc03),
([d1,c7,c5,a0,c0,c6,j6,c8],0x1000000000000000059002a0302a0059007802f02a0780),
([e4,c7,c5,a0,c0,c6,j6,c8],0x1000000000000000002a000001bd0002900780),
([Z1,c7,c5,a0,c0,c6,j6,c8],0x1000000000000000059002a0302a0059007802f02a0780),
([c7,d0,c5,a0,c0,c6,j6,c8],0x100000000000000003a0002900780000000),
([c7,b0,c5,a0,c0,c6,V7,c8],0x1000001b00000000001ae018800000019d000000),
([c7,q0,c5,a0,c0,c6,i3,c8],0x1001c0001d1c00000001c000019d0002ce00019801c00000),
([c7,c5,a0,c0,d8,c6,j6,c8],0x10000020000000007000000000300000),
([c7,c5,a0,c0,k0,c6,j6,c8],0x100003a0000002900000000078000000000),
([d1,c7,b0,c5,a0,c0,o9,c8],0x1000001a02c00000000005901a03d01a00701a5901a06001800),
([c7,b0,d4,c5,a0,c0,o9,c8],0x10000006d0000004c00000000000000007),
([b0,c5,d6,a0,e7,c0,c8,c9],0x1000000001d900001d90000002f001ad00001ad0000),
([c7,b0,c5,a0,e7,c0,c8,f8],0x1000601d901ac001ac06001d90002f01ac01d9002b01ac01ac00001d9001ac000),
([c7,b0,c5,a0,c0,c6,y3,c8],0x1000001b000000019a00404000000019a019a019a02890019a0289),
([c7,b0,c5,a0,c0,c6,V9,c8],0x103a00001b00000003a00404003a07801aa001aa03a000000),
([c7,b0,c5,a0,c0,c6,s9,c8],0x1000005d000000000000000005d05d00002cb05),
([c7,b0,c5,a0,c0,c6,W2,c8],0x102900001b000000000000000003f000000),
([c7,b0,c5,a0,c0,c6,Y0,c8],0x1000001c900000000001c900000006c000000),
([c7,b0,c5,a0,c0,c6,y5,c8],0x101b0000000001b0000000000005d0000005),
([c7,b0,c5,a0,c0,c6,W3,c8],0x101b0000000001b0000000000002000000),
([c7,b0,c5,a0,c0,c6,Y1,c8],0x101b001c90000000000001c900000006c000000),
([m9,b0,c5,a0,c0,c6,f5,c8],0x103b00000001a00003b000002000006c03b00000),
([c7,b0,c5,a0,k9,c6,f5,c8],0x103b00003b00000003b000005000003c0000003b),
([c7,b0,c5,a0,g8,c6,f5,c8],0x101c00001c00000001c0000000000502ba00000),
([b0,d4,c5,a0,c0,c6,c8,i4],0x10001c00300028000000004a04a02e04a01e004a01880280302800),
([b0,c5,a0,c0,d8,c6,c8,i4],0x10001fa04a04a03c00300001e001e000000000004a000),
([c7,b0,c5,a0,j4,c6,c8,c9],0x1002b01068068006870006801ff680001001c019001000028010101e0391fb01e),
([c7,b0,c5,f4,c0,c6,c8,c9],0x100100001000005a000001c02d80000000101005a028e),
([d5,b0,c5,k2,c0,c6,c8,c9],0x100000000000000000000000003000),
([d5,b0,f2,a0,c0,c6,c8,c9],0x1000000000000000000000002ad02ed03006b0),
([n4,b0,c5,a0,c0,c6,c8,c9],0x100000000000000000000000480020040),
([d5,e6,c5,a0,c0,c6,c8,c9],0x10050000000000000000000002c003000),
([S9,b0,c5,a0,c0,c6,c8,c9],0x10000000000000000000000004d02f00390),
([f6,b0,f2,a0,c0,c6,c8,c9],0x100000068000000000004b0000004b02ed006b04b0),
([g4,b0,c5,a0,c0,c6,c8,c9],0x100000020000004b0004004b0020039004b04d00040),
([d0,b0,f2,a0,c0,c6,c8,c9],0x1000000000000000000000003a00306b03a0),
([d0,e6,c5,a0,c0,c6,c8,c9],0x100000001e00000000000000003003000),
([y0,b0,c5,a0,c0,c6,c8,c9],0x100000000000000000000000002f00390),
([s2,b0,c5,a0,c0,c6,c8,c9],0x100000000000000040004d00039003a00100390),
([p0,b0,c5,a0,c0,c6,c8,c9],0x1000000000000000003f0000003f04d0100390),
([s8,b0,c5,a0,c0,c6,c8,c9],0x1000000000000000001880000003a00100390),
([b0,m8,c5,a0,c0,c6,c8,c9],0x100000000000000002802802802839000199280280280000),
([b0,w4,c5,a0,c0,c6,c8,c9],0x100000000000000003e02802803e0003e00280000),
([b0,q9,c5,a0,c0,c6,c8,c9],0x100000000000000003f280280198028390001981c028002802800),
([b0,c5,r5,a0,c0,c6,c8,c9],0x10000000000002ad04d02f0000006b06b0000000),
([c7,b0,f7,a0,c0,c6,c8,c9],0x1001000010500003800000040000004b0103905040),
([b0,c5,m7,a0,c0,c6,c8,c9],0x10000000000004d004d0000000390000000),
([b0,c5,x8,a0,c0,c6,c8,c9],0x1002e00790001e0000004d02f00790004007907905900000),
([b0,f2,j2,a0,c0,c6,c8,c9],0x10000000000002ee01dc000000006b00000030),
([b0,c5,n5,a0,c0,c6,c8,c9],0x10000000000005b04d05b000000039000000280),
([b0,c5,s0,a0,c0,c6,c8,c9],0x1000000000000404d0000000404000000280),
([b0,c5,d6,k2,c0,c6,c8,c9],0x10000000000002990050000004d005000000),
([b0,c5,T0,a0,c0,c6,c8,c9],0x1000000000000003c000000040500000280),
([b0,f2,d6,a0,c0,c6,c8,c9],0x10000000000005a0050000006b06b0000001e0),
([b0,c5,w9,a0,c0,c6,c8,c9],0x100000000000019d04d010000004d039000000280),
([b0,c5,x4,a0,c0,c6,c8,c9],0x10000000000005a001000000404000000280),
([b0,c5,x7,a0,c0,c6,c8,c9],0x10000000000006c04d06c0000004d04000000280),
([b0,c5,a0,n8,c0,c6,c8,c9],0x10000000302802802800000030000280030280280000),
([b0,c5,a0,k6,c0,c6,c8,c9],0x100000001e028028068280000001e000028000280028000),
([b0,c5,a0,y6,c0,c6,c8,c9],0x10000000280280280682800006d0199019900002800199280280280000),
([c7,b0,a0,g9,c0,c6,c8,c9],0x10010000040000000003000000040106804003),
([c7,b0,a0,d9,c0,c6,c8,c9],0x100000004000000000500000005a003904005),
([b0,d6,a0,d9,c0,c6,c8,c9],0x10000000000000004d001b9002f0000000005),
([b0,f2,a0,e7,c0,c6,c8,c9],0x10005f000005f00000006b00005f05f00000680500),
([b0,c5,a0,c0,w2,c6,c8,c9],0x100003e02f04d00000000000000000003e000),
([b0,c5,a0,c0,k9,c6,c8,c9],0x10000018b04d01bf018b03c00000000000005000280500),
([b0,c5,a0,c0,r0,c6,c8,c9],0x100005d0105d0000000002bb0000000500028000),
([b0,c5,a0,c0,g8,c6,c8,c9],0x100002f05b04d0205b05003000003000390200300028000),
([b0,c5,a0,c0,m5,c6,c8,c9],0x10001003000001000000000390000001000),
([c7,c5,a0,c0,i6,c6,c8,c9],0x10001050000006807000001ce00000002800506803c01eb),
([b0,c5,a0,c0,i6,c6,c8,c9],0x10002803028028000010000005000280005028028001020281eb),
([b0,c5,a0,c0,o6,c6,c8,c9],0x100002f0204d00000000029e0300039000300028000),
([b0,c5,a0,c0,x9,c6,c8,c9],0x1004f00004d03e0003e01e000003e000390003e0003e000),
([b0,c5,a0,c0,T1,c6,c8,c9],0x100003e02802800003e0000003e000280003e00280000),
([b0,c5,a0,c0,y1,c6,c8,c9],0x100003e02f04d00000000003e0003902f000003e000),
([b0,f2,a0,c0,d3,c6,c8,c9],0x100003e01bb01dc000000006b000001bb01bb003e001dc0000),
([e6,c5,a0,c0,d3,c6,c8,c9],0x1005003e03003e00005000003e0000000010000),
([b0,c5,a0,c0,s1,c6,c8,c9],0x10004d004d00000000000000400000028000),
([c7,b0,a0,c0,h8,c6,c8,c9],0x100040400000001e000001e00000005f00406801e01e),
([b0,c5,a0,e7,e0,c6,c8,c9],0x10004d03c00039019000002f003905f05f0390039039000020390039),
([b0,c5,a0,c0,y2,c6,c8,c9],0x1003c00004d06a003c002d9000006a02bd0406a0680406a000280004),
([b0,c5,a0,c0,h7,c6,c8,c9],0x100003c06c06c006c000506c0000500039006c0000280500),
([b0,c5,a0,c0,y4,c6,c8,c9],0x10000018b04d01bf018b03c00000001bf0003903c005000280500),
([b0,c5,a0,c0,k0,c6,c8,c9],0x1000003a00000200000000039000000000),
([b0,c5,a0,c0,c6,p3,c8,c9],0x1000010019801001001e000001981fc00390000303f019800100),
([b0,c5,a0,c0,c6,y7,c8,c9],0x100128028000198000682800000001980028000019828028000280280388),
([b0,f2,a0,c0,c6,i3,c8,c9],0x1001981dc01da001da00001dc00006b000001da01da00001da0001dc00),
([b0,c5,a0,c0,c6,y3,c8,c9],0x1000019a00039001000000019a0019a0040402da00280000),
([b0,c5,a0,c0,c6,s9,c8,c9],0x10000005d0005d00000005d2cb00390000500280000),
([b0,c5,a0,c0,c6,y5,c8,c9],0x1005d010005d0000000002bb05d00390000500280000),
([b0,f2,a0,c0,c6,f5,c8,c9],0x1005d1dc01ef00000000006b000001ef0000001dc0000),
([b0,c5,a0,c0,c6,c8,i4,c9],0x100004f04d04f04a02f03002c00590000000004a000000),
([b0,c5,a0,c0,c6,c8,m0,c9],0x1000000001010000490000000002e02802e0000),
([c7,b0,c5,a0,c0,c6,c8,k8],0x10001c01b064800000001f000007000001f04800000),
([c7,b0,c5,a0,c0,c6,c9,o5],0x100000000000000000000001900103903c04b0),
([c7,b0,c5,a0,c0,c6,c8,R0],0x10001c01b000000020000000000004a00000),
([c7,b0,c5,a0,c0,c6,c8,z1],0x1000000000004b04b00040000001aa004b00000),
([c7,b0,c5,a0,c0,c6,c8,f9],0x100001b02900048000038000000000003a00000),
([c7,b0,c5,a0,c0,c6,c8,S3],0x100001b0290000003000004a018807802902bc078004a004a000),
([c7,b0,c5,a0,c0,c6,c8,z2],0x100001b000000028f028f00040007801aa0028f003a00000),
([c7,b0,c5,a0,c0,c6,c8,z9],0x100001b00000000000000000003f00000),
([c7,f6,k5,a0,c0,c6,c8,d2],0x1002aa00002d02000000000003890019e2d02d4b004b00000),
([c7,l9,c5,a0,c0,c6,c8,d2],0x100001b000000020000000780001aa004a00000),
([c7,g4,c5,a0,c0,c6,c8,d2],0x1001f001b0020600004b04b0004000780004004b00000),
([c7,p0,c5,a0,c0,c6,c8,d2],0x1000000000002bf20000000780001aa03b03f00000),
([c7,b0,c5,f4,c0,c6,c8,d2],0x10029007002907070005a000070007029070701a02d800000),
([c7,e6,c5,a0,c0,c6,c8,d2],0x10000300000005900000007802d001aa04a04a02e04a02c004a),
([c7,b0,f7,a0,c0,c6,c8,d2],0x10029002d002d02000019c2d0000004b02902d0204018904000003),
([c7,b0,a0,g9,c0,c6,c8,d2],0x100290070007400000000001880702d070701ab0400000),
([c7,b0,a0,d9,c0,c6,c8,d2],0x10070070007400000000001880701aa070704e0400000),
([c7,b0,c5,a0,c0,c6,c9,f9],0x101f0000000000028f00000000001f00018a01e03a0),
([d0,b0,c5,a0,c0,c6,c9,f9],0x100000000000000000000000001f04801f0),
([c7,b0,c5,a0,c0,c6,w5,d2],0x102a00000000002a0000001902a02d02a02a001900000),
([c7,b0,c5,a0,c0,c6,m0,d2],0x102a0002a0002a00002a00000018802a018a02a02a02a02e000002a),
([b0,c5,a0,c0,s4,c6,c8,d2],0x100004a04a002d00002d000002be2d000000018802d002d02d02d),
([c7,b0,a0,c0,h8,c6,c8,d2],0x1000402d40002d0000200000018802d02d02d02d07f0400000),
([b0,c5,a0,c0,c6,c8,c9,f9],0x100000018a02001f0000480003903a03a00000301f0000),
([e6,c5,a0,c0,c6,c8,c9,d2],0x104a00002e02a90304a030002c0590005904a059000000018a018a0059),
([c7,b0,c5,a0,c0,c6,c8,O0],0x1000501b000000000006d0000000018e000001e),
([c7,b0,c5,a0,c0,c6,c8,O2],0x100001b07a02eb02e0500002ff000000000001ba000002e),
([c7,b0,c5,a0,c0,c6,c8,T3],0x100001b0000000000019e000000002ad00000),
([c7,b0,c5,a0,c0,c6,c8,R3],0x10002b901b000000000000000000018e000001e),
([c7,b0,c5,a0,c0,c6,c8,U3],0x10002ae01b00000000000000000005b00000),
([c7,b0,c5,a0,c0,c6,c8,W5],0x10000000000000004000000002ee00000),
([c7,b0,c5,f4,c0,c6,c8,f8],0x1000060601ac000005a00005a071c07000001a000000),
([c7,b0,c5,a0,c0,c6,c8,S5],0x100001b000000000002880000000018e00000),
([c7,b0,c5,a0,c0,c6,c8,V6],0x100001b0000000000019d0000000019d00000),
([c7,b0,c5,a0,c0,c6,c8,W7],0x100001b000000000004000000005a00000),
([c7,b0,c5,a0,c0,c6,c8,Y8],0x100001b000000000006c000000006c00000),
([r7,b0,c5,a0,c0,c6,c8,g6],0x1002b001ac00000002ef00002ef01c0000001cb03f00000),
([c7,b0,a0,d9,c0,c6,c8,f8],0x100180060602f001b900000001b907507000004e01b900000),
([c7,b0,c5,a0,c0,c6,c9,f8],0x100000000000000000000004f0001fd005a05),
([b0,c5,d6,a0,c0,c6,c9,f8],0x1000000000000002f00000002f00000050),
([c7,b0,c5,a0,c0,c6,m0,g6],0x1000049000029900000004902a000000049000001cb),
([c7,b0,c5,a0,c0,c6,d2,f8],0x1070000702b070000070000188007038d0070000000),
([c7,b0,c5,a0,c0,c6,f9,g6],0x101f00048000000028f0000480000000000000),
([c7,b0,a0,d9,c0,c6,c8,d7],0x1001801f8000000000001cc0072f0000004e0400000),
([c7,b0,c5,a0,c0,c6,i4,d7],0x1003b000001a0002c018d018d0018d00000000303018c03018c003),
([c7,b0,c5,a0,c0,c6,c9,f3],0x100000000500001ca003000300000190006803c05f03),
([c7,b0,c5,a0,c0,c6,m0,d7],0x100000004900049000018d002a000000010000018c),
([c7,b0,c5,a0,c0,c6,d2,f3],0x102d00002d000200001ca2d00200188002d02d02d02d01901df00000),
([c7,b0,c5,a0,c0,c6,f9,d7],0x10290000004800048028f0001f00000000000000),
([c7,b0,c5,a0,c0,c6,f8,d7],0x10062cc000060060000006007000000000000),
([c7,b0,c5,a0,c0,c6,c8,N1],0x10001fa0000000018d00018d0000000002f00000),
([c7,b0,c5,a0,c0,c6,c8,P4],0x10002b90000000000018d00000000018b0000018c),
([c7,b0,c5,a0,c0,c6,c8,R5],0x100001b0100050000298000002b000001ba01ba0000028e),
([c7,b0,c5,a0,c0,c6,c8,R7],0x100000000001b000000000000010000018c),
([c7,b0,c5,a0,c0,c6,f3,p4],0x10000000500001ca0003003000000019006803c028c03),
([c7,b0,c5,a0,c0,c6,c8,T5],0x10002ae000000000001b0000000005b00000),
([c7,b0,c5,a0,c0,c6,c8,y9],0x100001b0290005000038b00000000000300000),
([c7,b0,c5,a0,c0,c6,c8,U9],0x100000000001b0000000000000200000),
([c7,b0,c5,a0,c0,c6,f3,Y6],0x100002d000200001ca2d000200018802d02d02d02d01df01900000),
([c7,b0,c5,a0,c0,c6,c8,X4],0x1001b000001b000000001b000000006c00000),
([c7,b0,c5,a0,c0,c6,i4,g5],0x1028d0003b01fa01fa01a3b003b0028d028d03b000188003b00003b04f03b01fa03b001c),
([c7,b0,c5,a0,c0,c6,w3,g5],0x1028d00002b902b903b00000028d000003b000000000028d),
([c7,b0,c5,a0,c0,c6,r6,g5],0x101c00002ae02ae01c0000001c000001c0000000000),
([c7,b0,c5,a0,k9,c6,c8,d7],0x1003b01a90000000018d000005000000018b0000018c),
([c7,b0,c5,a0,g8,c6,c8,d7],0x1001c07b000000001b000000000002ba05b00000),
([c7,b0,c5,a0,e0,c6,c8,f3],0x1000000005f1d0001ca01ca00000200000190300000),
([c7,b0,c5,a0,h7,c6,c8,d7],0x10000001b01b0600000001b0700000006c00000),
([b0,c5,a0,c0,c6,c9,d2,d7],0x101901903018a010000000000000000019003018a018a00),
([b0,c5,a0,c0,c6,c8,c9,n6],0x10000280018a00000000002801bb00000030028000),
([b0,c5,a0,c0,c6,c9,d2,g5],0x1018a1f02e04f000018a018a0018a018a00000000000188002a9018a018a00),
([c7,g4,b0,c5,d6,a0,c0,c6,c8],0x10002000000000001800000000000038e0000000000),
([e6,b0,c5,a0,c0,c6,c8,c9,g5],0x102e00000000000000000000001ba02a9000004d004f04d0000),
([c7,b0,c5,a0,c0,c6,c9,d2,g5],0x1002a028d000000002d80000000000000018a00002b80000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b27_P b27_d 900 p.2 b27_d)
noncomputable def b27_D7 : List StD := ([
([c7,b0,c5,a0,c0,Z5,c8],0x100006000001b01b0002b000000002b),
([a0i,b0,c5,a0,c0,e3,c8],0x100002ea02b0002b002ab0000002ea000001fe),
([c7,a0c,c5,a0,c0,e3,c8],0x100002fb0000002ab000000000001fe),
([b0,a0g,c5,a0,c0,e3,c8],0x100002fc0000002e900000000000),
([c7,b0,a0d,a0,c0,e3,c8],0x100002e80000002ab00000000000),
([c7,b0,a0h,a0,c0,e3,c8],0x100002e80000005800000000000),
([c7,b0,c5,a0,c0,e3,a0f],0x100004f0000002ab000000000001fe),
([c7,b0,c5,a0,c0,e3,A4],0x100001f0000004800000000000),
([c7,b0,c5,a0,a0e,e3,c8],0x1000060000002ab000000000001fe),
([c7,b0,c5,a0,k7,e3,c8],0x1000060000001b00000000000),
([a0k,b0,c5,f4,c0,c6,c8],0x10002fe001a000001a00000029f4f029f000029f),
([d5,e6,c5,k2,c0,c6,c8],0x10000000000000000299003000),
([e6,m8,c5,a0,c0,c6,c8],0x10000000000028002800000000),
([e6,q9,c5,a0,c0,c6,c8],0x10000000000028002800000000),
([c7,b0,A0,a0,c0,c6,c8],0x1000680000000040000001dc00500),
([d1,d4,f7,a0,c0,c6,c8],0x1000680000000001c00500300000),
([d1,d4,c5,l7,c0,c6,c8],0x10000000000001c002ca002a800000),
([b0,c5,a0,a03,c0,c6,c8],0x1000000000000000028002802800),
([e6,c5,a0,y6,c0,c6,c8],0x100002800280002a801990000002800000),
([c7,b0,a0,A1,c0,c6,c8],0x1000000000000000000000),
([c7,b0,a0,a09,c0,c6,c8],0x100000000000000700400000),
([c7,b0,a0,A2,c0,c6,c8],0x1000000000000000000390005),
([c7,b0,a0,a0a,c0,c6,c8],0x1000000000000701aa0700400000),
([z4,b0,a0,d9,c0,c6,c8],0x100000000000000004f04e00004e),
([c7,b0,c5,f4,c0,c6,i4],0x10001fa001a0029f0001a0000004f01a01fa01a001c),
([c7,b0,a0,j0,c0,c6,i4],0x100007c00001a02c00000005907c01e007c028),
([c7,b0,c5,a0,c0,c6,Z7],0x1000000000000000000000),
([c7,b0,c5,a0,c0,c6,Z8],0x1000000000000000000000),
([c7,b0,c5,a0,c0,c6,A4],0x1000000000000000000000),
([c7,b0,c5,a0,c0,c6,Z4],0x1000000000298000000000000),
([c7,b0,c5,a0,c0,c6,Z6],0x10000000002980000000000001df),
([c7,b0,c5,a0,c0,c6,a06],0x10000000003000000000000),
([c7,b0,f7,a0,k9,c6,c8],0x10001a9000000001b800000500001890189),
([c7,g4,c5,a0,g8,c6,c8],0x10001c000038000600000000000),
([c7,b0,f7,a0,g8,c6,c8],0x10001c0000000020000000000),
([c7,b0,a0,c0,A3,c6,c8],0x1000000000000000000000),
([c7,b0,a0,c0,a0b,c6,c8],0x100000000000002d000400000),
([c7,b0,j0,c0,h7,c6,c8],0x10007e0607e0000000007006c00000),
([c7,b0,c5,a0,i5,c6,i4],0x10000000590000000005901a0301a0028),
([d1,d4,c5,a0,c0,o8,c8],0x10000000000003b002a80018800000),
([b0,f2,a0,c0,c6,p3,c8],0x10000000000001fc00001fc0001dc00),
([e6,c5,a0,c0,c6,y7,c8],0x1028000028000000000002800000),
([c7,b0,c5,a0,c0,o9,i4],0x1000001a02c0590000000005901a01fa01a001c),
([b0,c5,a0,e7,c0,c9,f8],0x100000001fd0000002f001d90001fd000),
([b0,f2,a0,c0,c6,s9,c8],0x10000000000002cb000000000),
([b0,f2,a0,j4,c6,c8,c9],0x10001fb006800000680000680001fb006800),
([b0,A0,a0,c0,c6,c8,c9],0x1001dc00006805000000000040000),
([b0,Z9,a0,c0,c6,c8,c9],0x100000068000000000004b0000),
([c5,a0,a04,c0,c6,c8,c9],0x100000002800000000000000),
([b0,a0,A1,c0,c6,c8,c9],0x1000000000000000000000),
([b0,a0,a00,c0,c6,c8,c9],0x1000000000000000000000),
([b0,a0,A2,c0,c6,c8,c9],0x1000039000000000000500000),
([b0,a0,a01,c0,c6,c8,c9],0x1000000000000000000000),
([b0,f4,m6,c0,c6,c8,c9],0x10000002df004d00005a002df00029a0000),
([b0,c5,a0,k7,c6,c8,c9],0x1000000000000000000000),
([f2,a0,c0,i6,c6,c8,c9],0x10001eb00000006800000000001eb0),
([b0,a0,c0,A3,c6,c8,c9],0x1000000000000000000000),
([b0,a0,c0,a02,c6,c8,c9],0x10005f000000000000000000),
([b0,c5,a0,a05,c6,c8,c9],0x10000000000000000500000),
([b0,c5,a0,c0,c6,c9,k8],0x1000000000000000000000),
([b0,f2,a0,c0,c6,c9,o5],0x1000000000000000000000),
([b0,c5,a0,c0,c6,c9,z1],0x1000000000004b000040000004b),
([c7,a08,a0,c0,c6,c8,d2],0x1002aa002d002d020000000002d04b0000),
([b0,f2,a0,c0,c6,c9,f9],0x1000000000000000000000),
([e6,c5,a0,c0,c6,c9,f9],0x1000000000000000000000),
([b0,c5,a0,c0,c6,c9,f9],0x1000000000000000000000),
([b0,c5,a0,c0,c6,c9,z2],0x1000000000003a0000400018a0003a),
([b0,c5,a0,c0,c6,c9,z9],0x1000000000000000000000),
([b0,c5,f4,c0,c6,c9,d2],0x104f0000018a029a00005a05a00029a002a9029a018a029a05a),
([b0,c5,a0,c0,c6,k8,a07],0x1000000000000000000000),
([c7,b0,m6,c0,c6,c8,f8],0x1005a02cc060602fd05a05a00007000005a0000),
([b0,f2,a0,c0,c6,c9,f8],0x10000000000000005a000000),
([b0,c5,f4,c0,c6,c9,f8],0x10000001fd000005a00005a029a00000),
([b0,a0,d9,c0,c6,c9,f8],0x10000000000000001b9000000),
([b0,f2,a0,c0,c6,c9,f3],0x1000000000000005f0000000),
([b0,a0j,a0,c0,c6,f3,p4],0x10000000000000028c0000000),
([b0,c5,a0,c0,c6,c9,y9],0x1000000000000000000000),
([b0,c5,a0,e0,c6,c9,f3],0x103900000000005f05f039003900000039),
([b0,c5,a0,e0,c6,f3,p4],0x100003000000028c028c039003900000039),
([e6,b0,c5,f4,c0,c6,c8,c9],0x1000000000000000002a90000004f04d0000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b27_P b27_d 900 p.2 b27_d)
noncomputable def b27_D6 : List StD := ([
([b0,c5,f4,c0,c6,a0l],0x10002fa001a0029f0001a00000),
([b0,m6,c0,c6,c9,f8],0x10000002f905a00000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b27_P b27_d 900 p.2 b27_d)
def b27_D5 : List StD := []
theorem b27_I5 : LevelN false b27_T 5 b27_D5 := by intro s h; cases h
theorem b27_C6x0:lv false b27_T b27_t 5 b27_D5 b27_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b27_I6 : LevelN false b27_T 6 b27_D6 := levelStep b27_B b27_W b27_I5 (chunks 24 b27_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b27_C6x0
  ))
theorem b27_C7x0:lv false b27_T b27_t 6 b27_D6 b27_D7 0:=lF (by decide +kernel)
theorem b27_C7x1:lv false b27_T b27_t 6 b27_D6 b27_D7 1:=lF (by decide +kernel)
theorem b27_C7x2:lv false b27_T b27_t 6 b27_D6 b27_D7 2:=lF (by decide +kernel)
theorem b27_C7x3:lv false b27_T b27_t 6 b27_D6 b27_D7 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b27_I7 : LevelN false b27_T 7 b27_D7 := levelStep b27_B b27_W b27_I6 (chunks 24 b27_D7 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b27_C7x0
  · exact b27_C7x1
  · exact b27_C7x2
  · exact b27_C7x3
  ))
theorem b27_C8x0:lv false b27_T b27_t 7 b27_D7 b27_D8 0:=lF (by decide +kernel)
theorem b27_C8x1:lv false b27_T b27_t 7 b27_D7 b27_D8 1:=lF (by decide +kernel)
theorem b27_C8x2:lv false b27_T b27_t 7 b27_D7 b27_D8 2:=lF (by decide +kernel)
theorem b27_C8x3:lv false b27_T b27_t 7 b27_D7 b27_D8 3:=lF (by decide +kernel)
theorem b27_C8x4:lv false b27_T b27_t 7 b27_D7 b27_D8 4:=lF (by decide +kernel)
theorem b27_C8x5:lv false b27_T b27_t 7 b27_D7 b27_D8 5:=lF (by decide +kernel)
theorem b27_C8x6:lv false b27_T b27_t 7 b27_D7 b27_D8 6:=lF (by decide +kernel)
theorem b27_C8x7:lv false b27_T b27_t 7 b27_D7 b27_D8 7:=lF (by decide +kernel)
theorem b27_C8x8:lv false b27_T b27_t 7 b27_D7 b27_D8 8:=lF (by decide +kernel)
theorem b27_C8x9:lv false b27_T b27_t 7 b27_D7 b27_D8 9:=lF (by decide +kernel)
theorem b27_C8x10:lv false b27_T b27_t 7 b27_D7 b27_D8 10:=lF (by decide +kernel)
theorem b27_C8x11:lv false b27_T b27_t 7 b27_D7 b27_D8 11:=lF (by decide +kernel)
theorem b27_C8x12:lv false b27_T b27_t 7 b27_D7 b27_D8 12:=lF (by decide +kernel)
theorem b27_C8x13:lv false b27_T b27_t 7 b27_D7 b27_D8 13:=lF (by decide +kernel)
theorem b27_C8x14:lv false b27_T b27_t 7 b27_D7 b27_D8 14:=lF (by decide +kernel)
theorem b27_C8x15:lv false b27_T b27_t 7 b27_D7 b27_D8 15:=lF (by decide +kernel)
theorem b27_C8x16:lv false b27_T b27_t 7 b27_D7 b27_D8 16:=lF (by decide +kernel)
theorem b27_C8x17:lv false b27_T b27_t 7 b27_D7 b27_D8 17:=lF (by decide +kernel)
theorem b27_C8x18:lv false b27_T b27_t 7 b27_D7 b27_D8 18:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b27_I8 : LevelN false b27_T 8 b27_D8 := levelStep b27_B b27_W b27_I7 (chunks 24 b27_D8 19 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b27_C8x0
  · exact b27_C8x1
  · exact b27_C8x2
  · exact b27_C8x3
  · exact b27_C8x4
  · exact b27_C8x5
  · exact b27_C8x6
  · exact b27_C8x7
  · exact b27_C8x8
  · exact b27_C8x9
  · exact b27_C8x10
  · exact b27_C8x11
  · exact b27_C8x12
  · exact b27_C8x13
  · exact b27_C8x14
  · exact b27_C8x15
  · exact b27_C8x16
  · exact b27_C8x17
  · exact b27_C8x18
  ))
theorem b27_C9x0:lv false b27_T b27_t 8 b27_D8 b27_D9 0:=lF (by decide +kernel)
theorem b27_C9x1:lv false b27_T b27_t 8 b27_D8 b27_D9 1:=lF (by decide +kernel)
theorem b27_C9x2:lv false b27_T b27_t 8 b27_D8 b27_D9 2:=lF (by decide +kernel)
theorem b27_C9x3:lv false b27_T b27_t 8 b27_D8 b27_D9 3:=lF (by decide +kernel)
theorem b27_C9x4:lv false b27_T b27_t 8 b27_D8 b27_D9 4:=lF (by decide +kernel)
theorem b27_C9x5:lv false b27_T b27_t 8 b27_D8 b27_D9 5:=lF (by decide +kernel)
theorem b27_C9x6:lv false b27_T b27_t 8 b27_D8 b27_D9 6:=lF (by decide +kernel)
theorem b27_C9x7:lv false b27_T b27_t 8 b27_D8 b27_D9 7:=lF (by decide +kernel)
theorem b27_C9x8:lv false b27_T b27_t 8 b27_D8 b27_D9 8:=lF (by decide +kernel)
theorem b27_C9x9:lv false b27_T b27_t 8 b27_D8 b27_D9 9:=lF (by decide +kernel)
theorem b27_C9x10:lv false b27_T b27_t 8 b27_D8 b27_D9 10:=lF (by decide +kernel)
theorem b27_C9x11:lv false b27_T b27_t 8 b27_D8 b27_D9 11:=lF (by decide +kernel)
theorem b27_C9x12:lv false b27_T b27_t 8 b27_D8 b27_D9 12:=lF (by decide +kernel)
theorem b27_C9x13:lv false b27_T b27_t 8 b27_D8 b27_D9 13:=lF (by decide +kernel)
theorem b27_C9x14:lv false b27_T b27_t 8 b27_D8 b27_D9 14:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b27_I9 : LevelN false b27_T 9 b27_D9 := levelStep b27_B b27_W b27_I8 (chunks 24 b27_D9 15 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b27_C9x0
  · exact b27_C9x1
  · exact b27_C9x2
  · exact b27_C9x3
  · exact b27_C9x4
  · exact b27_C9x5
  · exact b27_C9x6
  · exact b27_C9x7
  · exact b27_C9x8
  · exact b27_C9x9
  · exact b27_C9x10
  · exact b27_C9x11
  · exact b27_C9x12
  · exact b27_C9x13
  · exact b27_C9x14
  ))
theorem b27_C10x0:lv false b27_T b27_t 9 b27_D9 b27_D10 0:=lF (by decide +kernel)
theorem b27_C10x1:lv false b27_T b27_t 9 b27_D9 b27_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b27_I10 : LevelN false b27_T 10 b27_D10 := levelStep b27_B b27_W b27_I9 (chunks 24 b27_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b27_C10x0
  · exact b27_C10x1
  ))
theorem b27_C11x0:lv false b27_T b27_t 10 b27_D10 b27_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b27_I11 : LevelN false b27_T 11 b27_D11 := levelStep b27_B b27_W b27_I10 (chunks 24 b27_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b27_C11x0
  ))
theorem b27_L : LowN false b27_R b27_T 12 := lowSearch b27_B b27_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b27_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b27_T
theorem graph_proper : proper graph := (baseOK_ok b27_B).prop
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
  have b := baseOK_ok b27_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b27_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b27_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340282365732512398695249519296278724736 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [13, 5]⟩, ⟨GateOp.or, [16, 17]⟩]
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
  exact excludes b27_L k (lt_of_le_of_lt (hk.trans le) small) run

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

end PEqualNP.Outside.V_meta_109741__k12

theorem PEqualNP.Outside.V_meta_109741__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732512398695249519296278724736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732512398695249519296278724736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_109741__k12.wg, 18⟩, PEqualNP.Outside.V_meta_109741__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_109741__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_109741__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
