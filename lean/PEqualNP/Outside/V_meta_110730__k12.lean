import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110730__k12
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
  bif Nat.blt i 254 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 261 then (match t.seps[i-254]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 300 then (match t.kws[i-261]? with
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
  | i::l,c => bif Nat.blt i 254 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 261 then (match t.seps[i-254]? with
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
    cases h1 : Nat.blt i 254
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 261
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-254]? with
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
      cases h1 : Nat.blt i 254
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 261
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 300
          · rw [h3,cond_false] at hi
            obtain ⟨q,hq,hk⟩ := srch_ok hi
            rw [←kid_fin]
            exact hn q hq _ hk
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-261]? with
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
          cases hg : t.seps[i-254]? with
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
    (fun i _ ih c => bi (Nat.blt i 254)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 261)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 254))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 254)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 261)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 254))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 254 = i - 254 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-254]? <;> rfl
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
  bi (Nat.blt i 300) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => srchF key kd nk)
theorem hintF_eq (u : Bool) (k : Nat) (next : List (Nat × List (List Nat))) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (toF next) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 300
  · have g : ¬ i < 300 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 254 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 261 = false := by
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

def c5:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def c8:=0xcccccccccccccccccccccccccccccccc
def c7:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def b0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def a0:=0xffff0000ffff0000ffff0000ffff0000
def c0:=0xffffffff00000000ffffffff00000000
def c6:=0xffffffffffffffff0000000000000000
def Y0:=oA c8 c5
def K9:=oD c8 c5
def m7:=oA c7 c5
def k6:=oO c7 c5
def G1:=oD c7 c5
def n6:=oA c7 c8
def d0:=oO c7 c8
def j2:=oA b0 c5
def i3:=oO b0 c5
def F9:=oD b0 c5
def G2:=oD c5 b0
def h8:=oA b0 c8
def i8:=oD c8 b0
def d7:=oA b0 c7
def q4:=oO b0 c7
def s7:=oD c7 b0
def k7:=oA a0 c5
def l0:=oO a0 c5
def S7:=oD a0 c5
def p3:=oA a0 c8
def u8:=oD c8 a0
def d4:=oA a0 c7
def w8:=oO a0 c7
def r6:=oD c7 a0
def d3:=oA a0 b0
def i6:=oO a0 b0
def k9:=oD a0 b0
def k8:=oD b0 a0
def e3:=oA c0 c5
def w5:=oO c0 c5
def y2:=oD c0 c5
def G3:=oD c5 c0
def f6:=oA c0 c8
def l4:=oD c8 c0
def c9:=oA c0 c7
def j3:=oD c7 c0
def d8:=oA c0 b0
def r7:=oO c0 b0
def r8:=oD c0 b0
def f8:=oD b0 c0
def e5:=oA c0 a0
def k0:=oA c6 c5
def g4:=oO c6 c5
def e4:=oA c6 c7
def i9:=oO c6 c7
def d2:=oA c6 b0
def i5:=oO c6 b0
def d6:=oA c6 a0
def g7:=oO c6 a0
def d1:=oA c6 c0
def B8:=oO m7 c8
def t8:=oA m7 c0
def N1:=oA m7 c6
def M8:=oO m7 c6
def C3:=oO m7 Y0
def B9:=oA k6 b0
def C0:=oA k6 a0
def H1:=oA k6 c0
def C1:=oA k6 c6
def p9:=oO n6 c5
def Y7:=oD c5 n6
def u9:=oA n6 b0
def J8:=oO n6 b0
def T4:=oD n6 b0
def J9:=oD b0 n6
def T5:=oA n6 a0
def K0:=oO n6 a0
def T6:=oD n6 a0
def K1:=oD a0 n6
def v1:=oA n6 c0
def Y8:=oD n6 c0
def v7:=oA d0 b0
def s3:=oA d0 a0
def d5:=oA d0 c0
def d9:=oA d0 c6
def t7:=oO j2 c8
def Y1:=oO j2 c0
def Y2:=oD c0 j2
def H2:=oO j2 c6
def C4:=oO j2 m7
def l5:=oA i3 c7
def f3:=oA i3 a0
def S8:=oD i3 a0
def m8:=oA i3 c0
def Y3:=oD i3 c0
def w9:=oA i3 c6
def e8:=oA i3 k6
def S9:=oO F9 a0
def T0:=oD a0 F9
def Z3:=oA F9 c0
def A7:=oD k6 F9
def Y4:=oO G2 c0
def L0:=oD c0 G2
def A5:=oO h8 c5
def T7:=oD c7 h8
def T8:=oA h8 a0
def K2:=oO h8 a0
def T9:=oD h8 a0
def U0:=oD a0 h8
def p4:=oA h8 c0
def L2:=oD h8 c0
def Y9:=oO i8 c5
def Z0:=oD c5 i8
def n7:=oD c7 i8
def U1:=oA i8 a0
def U2:=oO i8 a0
def U3:=oD i8 a0
def K3:=oD a0 i8
def G4:=oO i8 c0
def Z1:=oD c0 i8
def n8:=oD c5 d7
def j4:=oO d7 c8
def q0:=oD c8 d7
def j8:=oA d7 a0
def U8:=oO d7 a0
def U9:=oD d7 a0
def V0:=oD a0 d7
def f2:=oA d7 c0
def s0:=oO d7 c0
def B3:=oD d7 c0
def i4:=oD c0 d7
def m5:=oA d7 c6
def H3:=oO d7 c6
def q5:=oA q4 a0
def H4:=oA q4 c0
def y6:=oA q4 c6
def V1:=oD c8 s7
def V2:=oA s7 a0
def K6:=oO s7 a0
def V3:=oD s7 a0
def K7:=oD a0 s7
def L3:=oA s7 c0
def Z2:=oO s7 c0
def B4:=oD c0 s7
def y5:=oO k7 c6
def m0:=oO k7 j2
def x2:=oA l0 c7
def h9:=oA l0 b0
def T1:=oD l0 b0
def C2:=oA l0 c0
def v3:=oA l0 c6
def A8:=oA l0 k6
def e6:=oA l0 i3
def O2:=oA l0 d7
def T2:=oO S7 b0
def T3:=oD b0 S7
def w4:=oO S7 F9
def U4:=oD c7 p3
def U5:=oO p3 b0
def U6:=oD b0 p3
def p0:=oO p3 h8
def V9:=oO p3 i8
def A6:=oO u8 c5
def U7:=oD c7 u8
def K4:=oO u8 b0
def K5:=oD b0 u8
def W2:=oO u8 h8
def r0:=oO u8 i8
def j5:=oO d4 c8
def V4:=oD c8 d4
def K8:=oO d4 b0
def V5:=oD b0 d4
def e7:=oA d4 c0
def l8:=oA d4 c6
def o0:=oO d4 c6
def x5:=oA d4 i3
def k2:=oO d4 d7
def W0:=oO d4 s7
def C5:=oA w8 b0
def N0:=oA w8 c0
def y7:=oA w8 c6
def v0:=oA w8 q4
def V6:=oD c8 r6
def V7:=oO r6 b0
def V8:=oD b0 r6
def W3:=oO r6 d7
def r5:=oO r6 s7
def G0:=oD c5 d3
def g6:=oO d3 c8
def q8:=oA d3 c0
def h7:=oA d3 c6
def q9:=oO d3 c6
def a0Y:=oA d3 k6
def a1r:=oA d3 d0
def I1:=oO d3 d0
def A9:=oD i6 c8
def B0:=oD i6 c7
def C7:=oA i6 c0
def x4:=oA i6 c6
def B1:=oD i6 d3
def M9:=oO e3 c7
def H5:=oA e3 c6
def v4:=oO e3 c6
def a1s:=oA e3 d0
def Z4:=oO e3 j2
def O6:=oO e3 d7
def o6:=oO e3 d3
def Y5:=oA w5 b0
def q6:=oA w5 k6
def m9:=oA w5 i3
def Z6:=oD w5 G2
def L5:=oD w5 e3
def L1:=oD b0 y2
def q1:=oD k6 y2
def Z5:=oO y2 F9
def Y6:=oD c7 G3
def q3:=oO G3 G2
def p5:=oO f6 c5
def w6:=oD c5 f6
def s8:=oD c7 f6
def r9:=oD b0 f6
def s1:=oO f6 h8
def w7:=oO f6 i8
def Z8:=oA f6 d7
def B7:=oO f6 d7
def a0g:=oD f6 d7
def a0d:=oD d7 f6
def B2:=oD c7 l4
def y3:=oD b0 l4
def s9:=oO l4 i8
def a0m:=oO l4 d7
def a0h:=oD d7 l4
def e0:=oO c9 c8
def n9:=oD c8 c9
def l6:=oO c9 b0
def p6:=oD b0 c9
def q7:=oO c9 a0
def j0:=oA c9 c6
def g8:=oO c9 c6
def N7:=oO c9 j2
def D7:=oA c9 i3
def a07:=oD h8 c9
def M0:=oO c9 i8
def G7:=oD c9 i8
def G6:=oO c9 d7
def v2:=oO c9 s7
def O1:=oO c9 k7
def D8:=oA c9 l0
def P5:=oA c9 d3
def E5:=oO c9 d3
def E6:=oA c9 i6
def G5:=oD c5 j3
def y4:=oD c8 j3
def L4:=oO j3 b0
def q2:=oD b0 j3
def a08:=oD h8 j3
def a0b:=oO j3 i8
def L9:=oD j3 i8
def B5:=oO j3 d7
def k5:=oO j3 s7
def a0T:=oO d8 c7
def a0U:=oO d8 a0
def t9:=oA d8 c6
def C8:=oO d8 c6
def a0Z:=oA d8 k6
def a02:=oD n6 d8
def H8:=oA d8 d0
def a0c:=oO d8 i8
def a0r:=oD q4 d8
def O3:=oA d8 l0
def a1A:=oA d8 w8
def a0v:=oO d8 j3
def s2:=oA r7 a0
def a0p:=oD r7 d7
def M4:=oD r7 c9
def G9:=oD r7 d8
def a0w:=oO r8 j3
def a03:=oD n6 f8
def a0R:=oO f8 k8
def M5:=oO f8 c9
def u2:=oA e5 c6
def D1:=oO e5 c6
def a18:=oA e5 k6
def H9:=oA e5 d0
def N8:=oA e5 i3
def Q0:=oA e5 q4
def C6:=oO k0 m7
def a1t:=oA k0 d0
def p8:=oO k0 k7
def E0:=oO k0 c9
def v5:=oA g4 c7
def x3:=oA g4 b0
def v6:=oA g4 a0
def k4:=oA g4 c0
def f9:=oA g4 k6
def x6:=oA g4 d0
def a0V:=oA g4 i3
def a1m:=oA g4 d7
def g5:=oA g4 l0
def a1n:=oA g4 d4
def a1o:=oA g4 d3
def D2:=oA g4 w5
def O7:=oA g4 c9
def a1p:=oA g4 d8
def a1q:=oA g4 e5
def i0:=oO e4 c8
def a0S:=oO e4 b0
def N2:=oO e4 a0
def a1d:=oA e4 i3
def D0:=oO e4 d7
def a1h:=oO e4 k7
def a1j:=oA e4 l0
def f7:=oO e4 d4
def a1v:=oA e4 d3
def a1L:=oO e4 d3
def a1M:=oA e4 i6
def v8:=oO e4 e3
def P7:=oA e4 d8
def a1N:=oO e4 d8
def Q2:=oA e4 e5
def m6:=oA i9 b0
def g9:=oA i9 a0
def e9:=oA i9 c0
def y8:=oA i9 q4
def N3:=oA i9 w8
def x8:=oA i9 d3
def s5:=oA i9 e3
def z9:=oA i9 d8
def x9:=oA i9 e5
def C9:=oO d2 a0
def a17:=oA d2 k6
def O8:=oA d2 d0
def O4:=oA d2 l0
def E4:=oO d2 d4
def a1B:=oA d2 w8
def i7:=oO d2 d3
def u4:=oO d2 c9
def a1O:=oA d2 e5
def p7:=oA i5 a0
def o5:=oA i5 c0
def E1:=oA i5 d0
def a1z:=oA i5 d4
def a0W:=oA i5 i6
def Q4:=oA i5 c9
def D4:=oA i5 r7
def a1V:=oA i5 e5
def a19:=oA d6 k6
def O9:=oA d6 d0
def N9:=oA d6 i3
def Q1:=oA d6 q4
def v9:=oO d6 e3
def z6:=oO d6 c9
def a1U:=oO d6 d8
def f4:=oA g7 c0
def y9:=oA g7 d0
def I4:=oA g7 d7
def j7:=oA g7 c9
def F1:=oA g7 d8
def D3:=oO d1 c7
def D5:=oO d1 a0
def a1a:=oA d1 k6
def n0:=oA d1 d0
def a1e:=oA d1 i3
def a1x:=oA d1 q4
def a1i:=oO d1 k7
def a1k:=oA d1 l0
def a1C:=oA d1 w8
def Q9:=oO d1 d3
def a1R:=oA d1 i6
def a0X:=oA B8 c0
def N4:=oA B8 c6
def Q5:=oO t8 c8
def w1:=oO t8 b0
def Q6:=oO t8 c6
def a1H:=oO t8 Y0
def z5:=oO t8 j2
def j1:=oO t8 k0
def O5:=oO t8 e4
def N5:=oO t8 d1
def a1E:=oA B9 w5
def a1F:=oA C0 w5
def a1b:=oO H1 c6
def u3:=oA H1 i3
def a25:=oO H1 f6
def z8:=oA H1 g4
def a2B:=oA H1 i9
def a1X:=oO C1 k7
def a1Y:=oO C1 e3
def a1G:=oA C1 w5
def Z7:=oA p9 i3
def L6:=oA p9 w5
def a0E:=oD p9 d8
def W8:=oO u9 a0
def W9:=oD a0 u9
def Z9:=oD c0 u9
def X7:=oO u9 p3
def M2:=oO u9 f6
def a0o:=oO u9 l4
def X0:=oA J8 i6
def X4:=oO T4 r6
def a09:=oO T4 c9
def a0a:=oO T4 j3
def X1:=oO J9 k8
def a01:=oO J9 d8
def a00:=oO J9 f8
def X5:=oO T5 d7
def X9:=oO T6 i8
def a0s:=oO v1 i8
def a0f:=oO v1 s7
def a0u:=oO Y8 i8
def a0l:=oO Y8 s7
def w0:=oO v7 c5
def P0:=oO d5 c5
def P1:=oO d5 b0
def P2:=oO d5 a0
def I0:=oO d5 c6
def S2:=oO d5 d3
def a2a:=oA d5 g4
def F5:=oA d5 i9
def a2h:=oA d5 i5
def S3:=oA d5 g7
def o8:=oO d9 c5
def P3:=oO d9 b0
def a1u:=oO d9 a0
def y1:=oO d9 d4
def a2k:=oO d9 d3
def R8:=oO d9 e3
def D6:=oA t7 c0
def H6:=oA t7 c6
def D9:=oO t7 d3
def a1c:=oA H2 c7
def N6:=oA H2 c0
def a21:=oA H2 d0
def W4:=oD c7 f3
def O0:=oO f3 c6
def a1f:=oO m8 c6
def u5:=oA m8 l0
def z0:=oA e8 l0
def k3:=oA e8 w5
def a0D:=oO e8 j3
def a0J:=oD e8 d8
def E2:=oA e8 g4
def a2o:=oA e8 g7
def W5:=oA S9 c8
def L7:=oA A5 w5
def X2:=oO T7 r6
def a06:=oO T7 c9
def a05:=oO T7 j3
def a04:=oD c5 p4
def a0z:=oO Y9 f6
def a0A:=oD Z0 f6
def L8:=oO n7 c0
def B6:=oD c0 n7
def X3:=oO n7 d4
def a0B:=oD n7 f6
def a0x:=oD n7 l4
def G8:=oO n8 G3
def I2:=oA j4 c0
def x7:=oA j4 c6
def a2p:=oA j4 d1
def M1:=oD c0 q0
def X6:=oO q0 u8
def a0n:=oO q0 f6
def l7:=oO q0 l4
def P4:=oO j8 c8
def P6:=oO j8 c6
def a26:=oO j8 e3
def a1Q:=oO j8 e4
def E3:=oO j8 d2
def a1w:=oO j8 d6
def t0:=oO f2 c8
def j9:=oD a0 f2
def I3:=oO f2 c6
def a1I:=oO f2 h8
def M6:=oD k7 f2
def a0L:=oD S7 f2
def M7:=oD p3 f2
def a1K:=oO f2 d3
def H0:=oD r7 f2
def a1S:=oO f2 e4
def g0:=oO f2 d2
def P9:=oO f2 d1
def a0I:=oD e8 f2
def a2v:=oO f2 A5
def a0N:=oD s0 c9
def a0K:=oD s0 f2
def P8:=oO m5 c8
def R0:=oO m5 d4
def a27:=oO m5 e3
def w2:=oA q5 r7
def s6:=oA q5 i9
def a1y:=oO H4 c6
def Q7:=oA y6 r7
def X8:=oO V1 p3
def a0C:=oD V1 c9
def a0y:=oD V1 j3
def a0q:=oO B4 c5
def a1g:=oA y5 c7
def H7:=oA y5 c0
def a24:=oA y5 d0
def W6:=oD c8 h9
def F2:=oA C2 g4
def z4:=oA A8 g4
def E8:=oA e6 w5
def A0:=oA e6 g4
def a1W:=oO e6 d6
def W7:=oA T2 c7
def I5:=oA j5 c0
def z1:=oA j5 c6
def A4:=oO j5 e4
def a2s:=oA j5 d1
def z2:=oO e7 c8
def z3:=oO e7 c6
def a1J:=oO e7 p3
def y0:=oO e7 e4
def o9:=oO e7 d2
def f5:=oO e7 d6
def k1:=oO e7 d1
def a2I:=oO e7 d9
def Q3:=oO l8 c8
def a28:=oO l8 e3
def J5:=oA o0 e3
def F8:=oA o0 d5
def R5:=oO x5 e4
def a1D:=oO y7 c5
def A2:=oA v0 i9
def I6:=oA g6 c0
def u6:=oA g6 c6
def a2D:=oA g6 d1
def a2z:=oO g6 e7
def E9:=oO q8 c8
def a1P:=oO q8 c6
def I8:=oO q8 d2
def a1T:=oO q8 d6
def I7:=oO q8 d1
def A1:=oO h7 c8
def F0:=oO h7 c0
def a29:=oO h7 e3
def S5:=oO h7 c9
def J3:=oO h7 d9
def u7:=oO h7 e7
def a2l:=oA q9 d0
def a2C:=oA I1 i9
def a1l:=oA M9 c6
def I9:=oO H5 a0
def R1:=oO H5 m7
def R2:=oO H5 k7
def R7:=oA v4 d0
def a2c:=oO a1s b0
def a2f:=oO a1s j2
def a2g:=oO a1s k0
def n4:=oA q6 g4
def a0G:=oO w6 p4
def a0e:=oD b0 s8
def a0t:=oD r9 q0
def a0F:=oD a0 Z8
def a0i:=oD b0 B2
def a0j:=oO y3 c5
def a0k:=oD c5 y3
def M3:=oD y3 q0
def a0H:=oD a0 a0h
def j6:=oA e0 c6
def a2b:=oA e0 g4
def a2w:=oA e0 i5
def a2x:=oA e0 g7
def a2J:=oA e0 o0
def n5:=oA l6 i5
def a0P:=oD l6 f2
def Q8:=oA q7 c6
def l9:=oA q7 g7
def s4:=oO j0 c8
def R3:=oO j0 d4
def E7:=oO j0 f6
def S4:=oA g8 q9
def a22:=oO D7 e4
def J4:=oO P5 d2
def R4:=oO t9 d3
def a2m:=oA C8 d0
def a1Z:=oO a0Z d2
def a2e:=oO H8 c5
def R9:=oO H8 e3
def J0:=oO H8 d2
def R6:=oO O3 f6
def S0:=oA s2 I1
def A3:=oO u2 c5
def a2n:=oA D1 d0
def a20:=oO a18 d6
def J1:=oO H9 d6
def a23:=oO N8 d6
def F3:=oO N8 d1
def a2r:=oO Q0 d6
def a2F:=oO i0 e7
def a2i:=oO O8 c5
def a2j:=oO O9 c5
def S6:=oO I4 c5
def J7:=oO j7 c8
def a2G:=oO j7 f6
def J2:=oO n0 c5
def F6:=oO n0 b0
def F7:=oO n0 a0
def w3:=oO n0 e3
def a2d:=oO n0 k0
def S1:=oO n0 d2
def a2u:=oA N4 e0
def a2H:=oO H6 c9
def F4:=oO H6 h7
def a2q:=oO E2 N4
def a0Q:=oD L8 G7
def a2y:=oA x7 e0
def a0M:=oD a0 t0
def a0O:=oD j9 U6
def a2t:=oO z4 N4
def a2E:=oO A0 N4
def a2A:=oA z1 e0
def a2K:=oA z3 e0
def a2L:=oO u6 c9
def J6:=oO n4 N4
def b0_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b0_R : List Nat := [0, 1, 2]
def b0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],([(0,1),(0,2),(0,4)],0x6060606060606060606060606060606000000000000000000000000000000000484848484848484848484848484848480000000000000000000000000000000028282828282828282828282828282828))
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := []
def b0_P : List Nat := []
noncomputable def b0_D3 : List StD := ([
([c5,c8,c7],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D2 : List StD := []
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := by intro s h; cases h
theorem b0_C3x0:lv true b0_T b0_t 2 b0_D2 b0_D3 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 24 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_L : LowN true b0_R b0_T 4 := lowSearch b0_B b0_I3 (by decide +kernel)
def b1_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b1_R : List Nat := [0, 1, 2, 3, 4]
def b1_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S1 : SliceN true b1_R b1_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S2 : SliceN true b1_R b1_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x88888888,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,b1_S1,b1_S2,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fe000003fe000003fe000003fe00000000000000000000000000000000000001f20c0001f20c0001f20c0001f20c0000000000000000000000000000000000001e0c00001e0c00001e0c00001e0c000000000000000000000000000000000000060c0000060c0000060c0000060c0000000000000000000000000000000000000204000002040000020400000204000))
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [0,1,2,300]
def b1_P : List Nat := []
noncomputable def b1_D6 : List StD := ([
([c5,c8,c7,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D5 : List StD := ([
([k8,c5,c8,c7,b0,a0],0x1000000000000000),
([k9,c5,c8,c7,b0,a0],0x1000000000000000),
([c5,c8,c7,d3,b0,a0],0x1000000000000000),
([c5,c8,c7,b0,a0,i6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D4 : List StD := ([
([k8,k9,c5,c8,c7],0x10000000000),
([r5,c5,c8,b0,a0],0x10000000000),
([r0,c5,c7,b0,a0],0x10000000000),
([c5,c8,k2,b0,a0],0x10000000000),
([c5,p0,c7,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D3 : List StD := []
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := by intro s h; cases h
theorem b1_C4x0:lv true b1_T b1_t 3 b1_D3 b1_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 24 b1_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
  ))
theorem b1_C5x0:lv true b1_T b1_t 4 b1_D4 b1_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := levelStep b1_B b1_W b1_I4 (chunks 24 b1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C5x0
  ))
theorem b1_C6x0:lv true b1_T b1_t 5 b1_D5 b1_D6 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := levelStep b1_B b1_W b1_I5 (chunks 24 b1_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C6x0
  ))
theorem b1_L : LowN true b1_R b1_T 7 := lowSearch b1_B b1_I6 (by decide +kernel)
def b2_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b2_R : List Nat := [0, 1, 2, 3]
def b2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
def b2_Z : List SliceD := []
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  intro s h; cases h
def b2_C : List (Nat × List (Nat × Nat × Nat)) := []
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3a003a003a003a003a003a003a003a000000000000000000000000000000000052c052c052c052c052c052c052c052c00000000000000000000000000000000010c010c010c010c010c010c010c010c0000000000000000000000000000000000a400a400a400a400a400a400a400a40))
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := []
noncomputable def b2_D3 : List StD := ([
([c5,c8,c7,b0],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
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
def b3_T : Nat := 0xffc8e000ffc8e000ffc8e000ffc8e000
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0xaaaaaaaa,4,[1, 2, 3, 4]) := mkSlice (w:=1) b3_B b2_B b2_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S2 : SliceN true b3_R b3_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0xaaaaaaaa,4,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,b3_S2,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(8,0),(0,12),(0,6)],0xdc0e0000dc0e0000dc0e0000dc0e0000000000000000000000000000000000071c8e00071c8e00071c8e00071c8e00000000000000000000000000000000000002000ff002000ff002000ff00200000000000000000000000000000000000001fc800001fc800001fc800001fc80000000000000000000000000000000000003708e0003708e0003708e0003708e000000000000000000000000000000000000340e0000340e0000340e0000340e0000000000000000000000000000000000000c8600000c8600000c8600000c860000000000000000000000000000000000000482000004820000048200000482000))
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,2,300]
def b3_P : List Nat := []
noncomputable def b3_D7 : List StD := ([
([c5,c8,c7,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D6 : List StD := ([
([u8,c5,c8,c7,b0,a0],0x1000000000000000),
([r6,c5,c8,c7,b0,a0],0x1000000000000000),
([k8,c5,c8,c7,b0,a0],0x1000000000000000),
([i8,c5,c8,c7,b0,a0],0x1000000000000000),
([s7,c5,c8,c7,b0,a0],0x1000000000000000),
([k9,c5,c8,c7,b0,a0],0x1000000000000000),
([F9,c5,c8,c7,b0,a0],0x1000000000000000),
([S7,c5,c8,c7,b0,a0],0x1000000000000000),
([c5,n6,c8,c7,b0,a0],0x1000000000000000),
([c5,h8,c8,c7,b0,a0],0x1000000000000000),
([c5,p3,c8,c7,b0,a0],0x1000000000000000),
([c5,c8,d7,c7,b0,a0],0x1000000000000000),
([c5,c8,d4,c7,b0,a0],0x1000000000000000),
([c5,c8,c7,d3,b0,a0],0x1000000000000000),
([c5,c8,c7,b0,i3,a0],0x1000000000000000),
([c5,c8,c7,b0,a0,l0],0x1000000000000000),
([c5,c8,c7,b0,a0,i6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([k8,k9,c5,c8,c7],0x10000000000),
([r5,c5,c8,b0,a0],0x10000000000),
([r0,c5,c7,b0,a0],0x10000000000),
([c5,c8,k2,b0,a0],0x10000000000),
([w4,c8,c7,b0,a0],0x10000000000),
([c5,p0,c7,b0,a0],0x10000000000),
([A6,c8,c7,b0,a0],0x10000000000),
([A7,c8,c7,b0,a0],0x10000000000),
([c8,p9,c7,b0,a0],0x10000000000),
([c8,A5,c7,b0,a0],0x10000000000),
([c8,c7,A8,b0,a0],0x10000000000),
([c8,c7,b0,e6,a0],0x10000000000),
([u8,k8,c5,c8,c7,b0],0x1000000000000000),
([k8,k9,c5,c8,c7,b0],0x1000000000000000),
([k8,c5,p3,c8,c7,b0],0x1000000000000000),
([u8,c5,c8,c7,d3,b0],0x1000000000000000),
([k9,c5,c8,c7,d3,b0],0x1000000000000000),
([c5,p3,c8,c7,d3,b0],0x1000000000000000),
([k8,k9,c5,c8,c7,a0],0x1000000000000000),
([s7,k9,c5,c8,c7,a0],0x1000000000000000),
([k9,c5,c8,d7,c7,a0],0x1000000000000000),
([k8,c5,c8,c7,d3,a0],0x1000000000000000),
([s7,c5,c8,c7,d3,a0],0x1000000000000000),
([c5,c8,d7,c7,d3,a0],0x1000000000000000),
([r6,s7,c5,c8,b0,a0],0x1000000000000000),
([r6,c5,n6,c8,b0,a0],0x1000000000000000),
([s7,c5,c8,d7,b0,a0],0x1000000000000000),
([c5,n6,c8,d7,b0,a0],0x1000000000000000),
([r6,c5,c8,d4,b0,a0],0x1000000000000000),
([c5,c8,d7,d4,b0,a0],0x1000000000000000),
([u8,i8,c5,c7,b0,a0],0x1000000000000000),
([i8,c5,n6,c7,b0,a0],0x1000000000000000),
([i8,c5,h8,c7,b0,a0],0x1000000000000000),
([u8,c5,p3,c7,b0,a0],0x1000000000000000),
([c5,n6,p3,c7,b0,a0],0x1000000000000000),
([c5,h8,p3,c7,b0,a0],0x1000000000000000),
([U3,c5,c8,c7,b0,a0],0x1000000000000000),
([V3,c5,c8,c7,b0,a0],0x1000000000000000),
([T6,c5,c8,c7,b0,a0],0x1000000000000000),
([T9,c5,c8,c7,b0,a0],0x1000000000000000),
([U9,c5,c8,c7,b0,a0],0x1000000000000000),
([k8,c5,c8,c7,b0,a0],0x1000000000000000),
([S8,c5,c8,c7,b0,a0],0x1000000000000000),
([T4,c5,c8,c7,b0,a0],0x1000000000000000),
([U1,c5,c8,c7,b0,a0],0x1000000000000000),
([r0,c5,c8,c7,b0,a0],0x1000000000000000),
([V2,c5,c8,c7,b0,a0],0x1000000000000000),
([r5,c5,c8,c7,b0,a0],0x1000000000000000),
([k9,c5,c8,c7,b0,a0],0x1000000000000000),
([T1,c5,c8,c7,b0,a0],0x1000000000000000),
([V4,c5,c8,c7,b0,a0],0x1000000000000000),
([q0,c5,c8,c7,b0,a0],0x1000000000000000),
([V5,c5,c8,c7,b0,a0],0x1000000000000000),
([V0,c5,c8,c7,b0,a0],0x1000000000000000),
([U4,c5,c8,c7,b0,a0],0x1000000000000000),
([T7,c5,c8,c7,b0,a0],0x1000000000000000),
([U6,c5,c8,c7,b0,a0],0x1000000000000000),
([U0,c5,c8,c7,b0,a0],0x1000000000000000),
([J9,c5,c8,c7,b0,a0],0x1000000000000000),
([K1,c5,c8,c7,b0,a0],0x1000000000000000),
([T3,c5,c8,c7,b0,a0],0x1000000000000000),
([u8,A6,c8,c7,b0,a0],0x1000000000000000),
([s7,A7,c8,c7,b0,a0],0x1000000000000000),
([c5,T0,c8,c7,b0,a0],0x1000000000000000),
([c5,u9,c8,c7,b0,a0],0x1000000000000000),
([c5,T5,c8,c7,b0,a0],0x1000000000000000),
([c5,T8,c8,c7,b0,a0],0x1000000000000000),
([c5,W2,c8,c7,b0,a0],0x1000000000000000),
([c5,V1,c8,c7,b0,a0],0x1000000000000000),
([c5,V9,c8,c7,b0,a0],0x1000000000000000),
([c5,V6,c8,c7,b0,a0],0x1000000000000000),
([c5,p0,c8,c7,b0,a0],0x1000000000000000),
([n6,c8,p9,c7,b0,a0],0x1000000000000000),
([h8,c8,A5,c7,b0,a0],0x1000000000000000),
([c5,c8,j8,c7,b0,a0],0x1000000000000000),
([c5,c8,W3,c7,b0,a0],0x1000000000000000),
([c5,c8,n7,c7,b0,a0],0x1000000000000000),
([c5,c8,W0,c7,b0,a0],0x1000000000000000),
([c5,c8,U7,c7,b0,a0],0x1000000000000000),
([c5,c8,k2,c7,b0,a0],0x1000000000000000),
([c8,d4,c7,A8,b0,a0],0x1000000000000000),
([r5,c5,c8,d3,b0,a0],0x1000000000000000),
([r0,c5,c7,d3,b0,a0],0x1000000000000000),
([G0,c8,c7,d3,b0,a0],0x1000000000000000),
([c5,c8,c7,d3,b0,a0],0x1000000000000000),
([c5,c8,c7,V8,b0,a0],0x1000000000000000),
([c5,c8,c7,K5,b0,a0],0x1000000000000000),
([c5,c8,c7,h9,b0,a0],0x1000000000000000),
([c5,c8,c7,b0,K4,a0],0x1000000000000000),
([c5,c8,c7,b0,V7,a0],0x1000000000000000),
([c5,c8,c7,b0,K7,a0],0x1000000000000000),
([c5,c8,c7,b0,K3,a0],0x1000000000000000),
([c5,c8,c7,b0,T2,a0],0x1000000000000000),
([c5,c8,c7,b0,f3,a0],0x1000000000000000),
([c8,c7,d3,b0,e6,a0],0x1000000000000000),
([c5,c8,c7,b0,J8,a0],0x1000000000000000),
([c5,c7,d3,b0,g6,a0],0x1000000000000000),
([c5,c8,c7,b0,U5,a0],0x1000000000000000),
([c5,c8,d3,b0,v0,a0],0x1000000000000000),
([c5,c8,c7,b0,K8,a0],0x1000000000000000),
([c5,c8,c7,b0,a0,U2],0x1000000000000000),
([c5,c8,c7,b0,a0,K6],0x1000000000000000),
([c5,c8,c7,b0,a0,S9],0x1000000000000000),
([c5,c8,c7,b0,a0,K0],0x1000000000000000),
([c5,c8,c7,b0,a0,K2],0x1000000000000000),
([c5,c8,c7,b0,a0,U8],0x1000000000000000),
([k8,c5,c8,c7,b0,i6],0x1000000000000000),
([c5,c8,c7,d3,b0,i6],0x1000000000000000),
([k9,c5,c8,c7,a0,i6],0x1000000000000000),
([c5,c8,c7,d3,a0,i6],0x1000000000000000),
([B0,c5,c8,b0,a0,i6],0x1000000000000000),
([A9,c5,c7,b0,a0,i6],0x1000000000000000),
([c5,c8,k2,b0,a0,i6],0x1000000000000000),
([w4,c8,c7,b0,a0,i6],0x1000000000000000),
([c5,p0,c7,b0,a0,i6],0x1000000000000000),
([m0,c8,c7,b0,a0,i6],0x1000000000000000),
([c5,c8,c7,b0,a0,i6],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D4 : List StD := ([
([k8,k9,c5,c8,c7],0x10000000000),
([k8,B1,c5,c8,c7],0x10000000000),
([k9,B1,c5,c8,c7],0x10000000000),
([r6,K1,c5,c8,b0],0x10000000000),
([k8,c5,p0,c7,b0],0x10000000000),
([B1,c5,c8,c7,b0],0x10000000000),
([W9,c5,c8,c7,b0],0x10000000000),
([k8,c5,c8,c7,K4],0x10000000000),
([c5,p0,c7,d3,b0],0x10000000000),
([r6,c5,c8,b0,K7],0x10000000000),
([u8,c5,c7,b0,K3],0x10000000000),
([i8,J9,c5,c7,a0],0x10000000000),
([k9,c5,c8,k2,a0],0x10000000000),
([B1,c5,c8,c7,a0],0x10000000000),
([X1,c5,c8,c7,a0],0x10000000000),
([c5,c8,k2,d3,a0],0x10000000000),
([i8,c5,c7,K5,a0],0x10000000000),
([r0,r5,c5,b0,a0],0x10000000000),
([B0,A9,c5,b0,a0],0x10000000000),
([G0,r5,c8,b0,a0],0x10000000000),
([B0,w4,c8,b0,a0],0x10000000000),
([B0,c5,p0,b0,a0],0x10000000000),
([W4,c5,c8,b0,a0],0x10000000000),
([X4,c5,c8,b0,a0],0x10000000000),
([r5,c5,c8,b0,a0],0x10000000000),
([X2,c5,c8,b0,a0],0x10000000000),
([r6,A7,c8,b0,a0],0x10000000000),
([r6,c8,p9,b0,a0],0x10000000000),
([A7,c8,d7,b0,a0],0x10000000000),
([c8,p9,d7,b0,a0],0x10000000000),
([c5,c8,W7,b0,a0],0x10000000000),
([c5,c8,X5,b0,a0],0x10000000000),
([G0,r0,c7,b0,a0],0x10000000000),
([A9,w4,c7,b0,a0],0x10000000000),
([A9,c5,k2,b0,a0],0x10000000000),
([W6,c5,c7,b0,a0],0x10000000000),
([X9,c5,c7,b0,a0],0x10000000000),
([r0,c5,c7,b0,a0],0x10000000000),
([X6,c5,c7,b0,a0],0x10000000000),
([i8,A6,c7,b0,a0],0x10000000000),
([w4,c8,k2,b0,a0],0x10000000000),
([c5,p0,k2,b0,a0],0x10000000000),
([m0,c8,k2,b0,a0],0x10000000000),
([c5,c8,k2,b0,a0],0x10000000000),
([c5,c8,X3,b0,a0],0x10000000000),
([A6,p3,c7,b0,a0],0x10000000000),
([c5,W5,c7,b0,a0],0x10000000000),
([c5,X7,c7,b0,a0],0x10000000000),
([w4,p0,c7,b0,a0],0x10000000000),
([m0,p0,c7,b0,a0],0x10000000000),
([c5,p0,c7,b0,a0],0x10000000000),
([c5,X8,c7,b0,a0],0x10000000000),
([i8,p9,c7,b0,a0],0x10000000000),
([p3,p9,c7,b0,a0],0x10000000000),
([i8,A5,c7,b0,a0],0x10000000000),
([p3,A5,c7,b0,a0],0x10000000000),
([r6,c8,A8,b0,a0],0x10000000000),
([c8,d7,A8,b0,a0],0x10000000000),
([k9,c5,c8,c7,K6],0x10000000000),
([r5,c8,b0,e6,a0],0x10000000000),
([r0,c7,b0,e6,a0],0x10000000000),
([c5,c8,c7,X0,a0],0x10000000000),
([c5,c8,d7,J8,a0],0x10000000000),
([r5,c5,b0,g6,a0],0x10000000000),
([c7,b0,e6,g6,a0],0x10000000000),
([r0,c5,b0,v0,a0],0x10000000000),
([c8,b0,e6,v0,a0],0x10000000000),
([c5,b0,g6,v0,a0],0x10000000000),
([c5,c8,d7,K8,a0],0x10000000000),
([c5,c8,c7,b0,W8],0x10000000000),
([c5,p3,c7,b0,K0],0x10000000000),
([c5,p3,c7,b0,K2],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D3 : List StD := []
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := by intro s h; cases h
theorem b3_C4x0:lv true b3_T b3_t 3 b3_D3 b3_D4 0:=lF (by decide +kernel)
theorem b3_C4x1:lv true b3_T b3_t 3 b3_D3 b3_D4 1:=lF (by decide +kernel)
theorem b3_C4x2:lv true b3_T b3_t 3 b3_D3 b3_D4 2:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 24 b3_D4 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  · exact b3_C4x1
  · exact b3_C4x2
  ))
theorem b3_C5x0:lv true b3_T b3_t 4 b3_D4 b3_D5 0:=lF (by decide +kernel)
theorem b3_C5x1:lv true b3_T b3_t 4 b3_D4 b3_D5 1:=lF (by decide +kernel)
theorem b3_C5x2:lv true b3_T b3_t 4 b3_D4 b3_D5 2:=lF (by decide +kernel)
theorem b3_C5x3:lv true b3_T b3_t 4 b3_D4 b3_D5 3:=lF (by decide +kernel)
theorem b3_C5x4:lv true b3_T b3_t 4 b3_D4 b3_D5 4:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 24 b3_D5 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  · exact b3_C5x1
  · exact b3_C5x2
  · exact b3_C5x3
  · exact b3_C5x4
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
def b4_T : Nat := 0xf880f880f880f880f880f880f880f880
def b4_R : List Nat := [0, 1, 2, 3]
def b4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b4_B b0_B b0_L (by decide +kernel)
def b4_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x78007800780078007800780078007800000000000000000000000000000000007080708070807080708070807080708000000000000000000000000000000000188018801880188018801880188018800000000000000000000000000000000008800880088008800880088008800880))
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D4 : List StD := ([
([c5,c8,c7,b0],0x10000001)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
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
def b5_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b5_R : List Nat := [0, 1, 2, 3]
def b5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b5_B b0_B b0_L (by decide +kernel)
def b5_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x7c007c007c007c007c007c007c007c000000000000000000000000000000000034803480348034803480348034803480000000000000000000000000000000000c800c800c800c800c800c800c800c800000000000000000000000000000000004800480048004800480048004800480))
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := []
def b5_P : List Nat := [0]
noncomputable def b5_D4 : List StD := ([
([c5,c8,c7,b0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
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
def b6_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b6_R : List Nat := [0, 1, 2, 3]
def b6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b6_B b0_B b0_L (by decide +kernel)
def b6_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],([(0,1),(0,2),(0,4),(0,8)],0x3e003e003e003e003e003e003e003e000000000000000000000000000000000012c012c012c012c012c012c012c012c00000000000000000000000000000000004c004c004c004c004c004c004c004c00000000000000000000000000000000002400240024002400240024002400240))
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D4 : List StD := ([
([c5,c8,c7,b0],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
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
def b7_T : Nat := 0xfcecf000c8000000fcecf000c8000000
def b7_R : List Nat := [0, 1, 2, 3, 4, 5]
def b7_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,26,30),(3,19,27),(4,11,27),(5,12,44)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0xcccccccccccccccc,7,[0, 2, 3, 5, 4]) := mkSlice (w:=2) b7_B b1_B b1_L (by decide +kernel)
theorem b7_S1 : SliceN true b7_R b7_T (0xf0f0f0f0f0f0f0f0,7,[0, 1, 4, 3, 5]) := mkSlice (w:=4) b7_B b1_B b1_L (by decide +kernel)
theorem b7_S2 : SliceN true b7_R b7_T (0xffff0000ffff0000,8,[0, 2, 3, 1, 5]) := mkSlice (w:=16) b7_B b3_B b3_L (by decide +kernel)
theorem b7_S3 : SliceN true b7_R b7_T (0x4444444444444444,5,[2, 3, 4, 5]) := mkSlice (w:=2) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S4 : SliceN true b7_R b7_T (0x8888888888888888,5,[2, 3, 5, 4]) := mkSlice (w:=3) b7_B b5_B b5_L (by decide +kernel)
theorem b7_S5 : SliceN true b7_R b7_T (0x5050505050505050,5,[1, 4, 3, 5]) := mkSlice (w:=4) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S6 : SliceN true b7_R b7_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]) := mkSlice (w:=5) b7_B b5_B b5_L (by decide +kernel)
theorem b7_S7 : SliceN true b7_R b7_T (0x5500550055005500,5,[1, 4, 2, 5]) := mkSlice (w:=8) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S8 : SliceN true b7_R b7_T (0x5555000055550000,5,[2, 3, 1, 5]) := mkSlice (w:=16) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S9 : SliceN true b7_R b7_T (0xaaaa0000aaaa0000,4,[2, 3, 1, 5]) := mkSlice (w:=17) b7_B b2_B b2_L (by decide +kernel)
theorem b7_S10 : SliceN true b7_R b7_T (0xaaaaaaaa00000000,4,[1, 3, 2, 4]) := mkSlice (w:=33) b7_B b2_B b2_L (by decide +kernel)
theorem b7_S11 : SliceN true b7_R b7_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b7_B b0_B b0_L (by decide +kernel)
theorem b7_S12 : SliceN true b7_R b7_T (0xcc00cc00cc00cc00,5,[0, 2, 5, 4]) := mkSlice (w:=10) b7_B b6_B b6_L (by decide +kernel)
theorem b7_S13 : SliceN true b7_R b7_T (0xff000000ff000000,5,[0, 2, 5, 1]) := mkSlice (w:=24) b7_B b6_B b6_L (by decide +kernel)
def b7_Z : List SliceD := [(0xcccccccccccccccc,7,[0, 2, 3, 5, 4]),(0xf0f0f0f0f0f0f0f0,7,[0, 1, 4, 3, 5]),(0xffff0000ffff0000,8,[0, 2, 3, 1, 5]),(0x4444444444444444,5,[2, 3, 4, 5]),(0x8888888888888888,5,[2, 3, 5, 4]),(0x5050505050505050,5,[1, 4, 3, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 4, 5]),(0x5500550055005500,5,[1, 4, 2, 5]),(0x5555000055550000,5,[2, 3, 1, 5]),(0xaaaa0000aaaa0000,4,[2, 3, 1, 5]),(0xaaaaaaaa00000000,4,[1, 3, 2, 4]),(0x4040404040404040,4,[3, 4, 5]),(0xcc00cc00cc00cc00,5,[0, 2, 5, 4]),(0xff000000ff000000,5,[0, 2, 5, 1])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,b7_S1,b7_S2,b7_S3,b7_S4,b7_S5,b7_S6,b7_S7,b7_S8,b7_S9,b7_S10,b7_S11,b7_S12,b7_S13,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(3,[]),(4,[]),(10,[]),(11,[]),(5,[]),(13,[]),(12,[]),(1,[]),(0,[]),(6,[]),(8,[]),(2,[]),(2,[(3,0,3)]),(2,[(3,0,1)]),(2,[(3,0,2)]),(2,[(1,0,4)]),(2,[(3,0,4)]),(2,[(0,1,3)]),(2,[(0,2,3)]),(2,[(0,3,4)]),(2,[(2,3,4)]),(2,[(0,1,2)]),(2,[(0,1,4)]),(2,[(2,1,4)]),(1,[(0,3,4)]),(2,[(0,2,4)]),(1,[(1,3,4)]),(1,[(2,3,4)]),(2,[(2,2,4)]),(1,[(3,3,4)]),(2,[(3,0,1),(0,1,4)]),(2,[(1,0,4),(0,2,5)]),(2,[(3,0,4),(2,2,5)]),(2,[(0,1,3),(1,0,5)]),(12,[(1,0,1)]),(2,[(0,1,3),(0,2,5)]),(2,[(0,1,3),(0,4,5)]),(2,[(0,1,3),(3,4,5)]),(2,[(0,1,3),(0,1,4)]),(2,[(0,2,3),(0,4,5)]),(2,[(0,2,3),(3,4,5)]),(2,[(0,2,3),(0,3,4)]),(2,[(0,2,3),(0,1,2)]),(2,[(0,2,3),(0,2,4)]),(12,[(1,0,2)]),(2,[(0,3,4),(1,0,5)]),(2,[(0,3,4),(2,0,5)]),(2,[(0,3,4),(2,3,5)]),(2,[(0,3,4),(2,1,5)]),(2,[(0,3,4),(2,2,5)]),(2,[(0,3,4),(0,1,4)]),(2,[(0,3,4),(2,1,4)]),(2,[(2,3,4),(2,1,5)]),(2,[(2,3,4),(2,2,5)]),(2,[(2,3,4),(0,1,4)]),(2,[(2,3,4),(2,1,4)]),(2,[(0,1,2),(1,0,5)]),(2,[(0,1,2),(2,0,5)]),(2,[(0,1,2),(2,3,5)]),(2,[(0,1,2),(0,4,5)]),(2,[(0,1,2),(1,4,5)]),(2,[(0,1,2),(3,4,5)]),(2,[(0,1,2),(2,4,5)]),(2,[(0,1,2),(0,1,4)]),(2,[(0,1,2),(2,2,4)]),(2,[(0,1,4),(2,3,5)]),(2,[(0,1,4),(2,1,5)]),(2,[(0,1,4),(2,2,5)]),(2,[(2,1,4),(1,0,5)]),(2,[(2,1,4),(2,0,5)]),(2,[(2,1,4),(2,3,5)]),(2,[(2,1,4),(2,2,5)]),(2,[(0,2,4),(1,0,5)]),(2,[(0,2,4),(2,0,5)]),(2,[(0,2,4),(2,3,5)]),(1,[(0,3,4),(2,1,5)]),(2,[(0,2,4),(2,1,5)]),(2,[(0,2,4),(2,2,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(0,2,5)]),(2,[(2,2,4),(2,3,5)]),(2,[(2,2,4),(2,1,5)]),(1,[(2,3,4),(3,3,4)]),(2,[(0,1,3),(1,0,5),(0,1,4)]),(4,[(0,0,1)]),(6,[(2,0,3)]),(4,[(0,0,2)]),(2,[(0,1,2),(1,0,5),(0,1,4)]),(9,[]),(2,[(0,1,2),(0,4,5),(1,3,6)]),(2,[(0,1,2),(0,4,5),(2,3,6)]),(2,[(0,1,2),(1,4,5),(0,1,4)]),(2,[(0,1,2),(2,4,5),(2,2,4)]),(2,[(0,1,4),(2,1,5),(1,0,6)]),(1,[(0,3,4),(2,2,5)]),(1,[(3,3,4),(2,3,4)])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,24),(30,0),(0,7)],0x8884f000c80000008884f000c80000000000000000000000000000000000000002000000373b3c00020000000000000000000000000000000000000000000000fc24f000c8000000fc24f000c80000000000000000000000000000000000000034ecf0000000000034ecf00000000000000000000000000000000000000000000cec3000c80000000cec3000c800000000000000000000000000000000000000100cf000c8000000100cf000c8000000000000000000000000000000000000003020f000480000003020f00048000000000000000000000000000000000000000c4c3000c80000000c4c3000c80000000000000000000000000000000000000004241000480000000424100048000000))
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,300]
def b7_P : List Nat := [25,28,73,57,30,23,69,46,60,27,64,20,21,22,26,12,58,63,65,68,72,74,77,82,16,17,18,19,24,29,85,87,34,39,43,44,49,50,51,53,54,55,62,67,78,84,88,91,92,93,94,76,83,32,36,37,40,41,42,47,48,52,59,61,66,70,71,75,81,13,14,79,80,31,33,35,38,45,56,15,86,89,90,95,96]
noncomputable def b7_D9 : List StD := ([
([c5,c8,c7,b0,a0,c0],0x10280028002800028000028000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D8 : List StD := ([
([G3,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([l4,c5,c8,c7,b0,a0,c0],0x101d001d001d0001d00001d000001d0000),
([j3,c5,c8,c7,b0,a0,c0],0x103d003d000003d00003d000003d0000),
([f8,c5,c8,c7,b0,a0,c0],0x103e000203e02003e002003e000003e00200),
([G2,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([i8,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([s7,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([r8,c5,c8,c7,b0,a0,c0],0x10000500000000000000000),
([K9,c5,c8,c7,b0,a0,c0],0x1018e0018e0000018e0000000000000),
([G1,c5,c8,c7,b0,a0,c0],0x1018f0018f0000018f0000000000000),
([F9,c5,c8,c7,b0,a0,c0],0x101a800000001a80000000000000),
([y2,c5,c8,c7,b0,a0,c0],0x103a003a000003a00003a000003a0000),
([Y0,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([m7,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([j2,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([e3,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,n6,c8,c7,b0,a0,c0],0x103b003b000003b00003b000003b0000),
([c5,h8,c8,c7,b0,a0,c0],0x103c00003c0003c00003c000003c0000),
([c5,f6,c8,c7,b0,a0,c0],0x101c001c001c0001c00001c000001c0000),
([c5,c8,d7,c7,b0,a0,c0],0x101e001e001e0001e00001e000001e0000),
([c5,c8,c9,c7,b0,a0,c0],0x1060060060006000060000060000),
([c5,c8,c7,d8,b0,a0,c0],0x101f001f001f00101f0101001f0001001f00010),
([c5,c8,c7,b0,i3,a0,c0],0x1000000000000000000000),
([c5,c8,c7,b0,a0,c0,w5],0x10039039000390000000390000039000),
([c5,c8,c7,b0,a0,c0,r7],0x100280000001a0000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D7 : List StD := ([
([f8,r8,c5,c8,c7,a0],0x10000000000006d000),
([G3,y2,c8,c7,b0,a0],0x1000000000000000),
([G2,F9,c8,c7,a0,c0],0x1000000000000000),
([c5,c8,c7,b0,s2,c0],0x1000019900000000000),
([c5,c8,n7,b0,a0,c0],0x1000000000000000),
([c5,c8,l5,b0,a0,c0],0x1000000000000000),
([c5,c8,Y6,b0,a0,c0],0x1000000000000000),
([c5,c8,G6,b0,a0,c0],0x100001a00000000000),
([q3,c8,c7,b0,a0,c0],0x1000000000000000),
([n8,c8,c7,b0,a0,c0],0x1000000000000000),
([w6,c8,c7,b0,a0,c0],0x1000000000000000),
([Y7,c8,c7,b0,a0,c0],0x1000000000000000),
([Z5,c8,c7,b0,a0,c0],0x1000000000000000),
([Z0,c8,c7,b0,a0,c0],0x1000000000000000),
([c5,s1,c7,b0,a0,c0],0x1000019800000000000),
([G5,c8,c7,b0,a0,c0],0x1000000000000000),
([Z4,c8,c7,b0,a0,c0],0x1000000000000000),
([q1,c8,c7,b0,a0,c0],0x10700700000700007000),
([Y9,c8,c7,b0,a0,c0],0x1000000000000000),
([c8,p9,c7,b0,a0,c0],0x1049019c0490000049000049000),
([c8,p5,c7,b0,a0,c0],0x1018019e0180000018000018000),
([c8,c7,e8,b0,a0,c0],0x10400400400000004000),
([c8,c7,b0,m9,a0,c0],0x103003030300000003000),
([e3,c8,c7,b0,a0,w5],0x1000000000000000),
([l4,j3,c5,c8,c7,b0,a0],0x1000019f00000000000019f00000),
([j3,c5,f6,c8,c7,b0,a0],0x100007e0007e00007e0000000000),
([l4,c5,c8,c9,c7,b0,a0],0x1005a000005a00005a000005a00000),
([c5,f6,c8,c9,c7,b0,a0],0x1004f000004f00004f000004f00000),
([f8,s7,c5,c8,c7,a0,c0],0x1000000000000000000000),
([f8,r8,c5,c8,c7,a0,c0],0x1006d0000000000000000000),
([f8,c5,c8,d7,c7,a0,c0],0x102b0202b000002b00002b000002b020200),
([i8,c5,c8,d7,c7,a0,c0],0x1000000000000000000000),
([c5,h8,c8,d7,c7,a0,c0],0x10004b000004b00004b000004b0000),
([f8,c5,c8,c7,d8,a0,c0],0x105d00000005d00005d000005d0000),
([i8,c5,c8,c7,d8,a0,c0],0x1000000000000000000000),
([c5,h8,c8,c7,d8,a0,c0],0x104c00000004c00004c000004c0000),
([j3,c5,c8,c9,b0,a0,c0],0x105c00000005c00005c000005c0000),
([G1,c5,c8,c9,b0,a0,c0],0x1019a000000019a0000000000000),
([c5,n6,c8,c9,b0,a0,c0],0x104a00000004a00004a000004a0000),
([G3,y2,c8,c7,b0,a0,c0],0x1000000000000000000000),
([y2,j2,c8,c7,b0,a0,c0],0x1000000000000000000000),
([l4,c5,f6,c7,b0,a0,c0],0x1000000007d00007d000007d0000),
([j3,G5,c8,c7,b0,a0,c0],0x1018a000000018a00000000018a0000),
([Y8,c5,c8,c7,b0,a0,c0],0x10000000019d00000000019d0000),
([L2,c5,c8,c7,b0,a0,c0],0x1000000007a00007a000007a0000),
([B3,c5,c8,c7,b0,a0,c0],0x105b00000005b00005b000005b00200),
([f8,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([Y3,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([j3,q1,c8,c7,b0,a0,c0],0x10700000007000070000070000),
([s9,c5,c8,c7,b0,a0,c0],0x10000000018c006c0018c0000018c0000),
([k5,c5,c8,c7,b0,a0,c0],0x102f002f01001002f00002f000002f0000),
([n9,c5,c8,c7,b0,a0,c0],0x1000000001890000189000001890000),
([q0,c5,c8,c7,b0,a0,c0],0x1000000007f00007f000007f0000),
([p6,c5,c8,c7,b0,a0,c0],0x102c00002c02002c00002c000002c00200),
([i4,c5,c8,c7,b0,a0,c0],0x10002a0502a0002a00002a000002a05000),
([s8,c5,c8,c7,b0,a0,c0],0x1000004d0004d00004d000004d0000),
([r9,c5,c8,c7,b0,a0,c0],0x10004e000004e00004e000004e0000),
([Y2,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([L1,c5,c8,c7,b0,a0,c0],0x10000000019b00000000019b0000),
([c5,u9,c8,c7,b0,a0,c0],0x1000000006f00006f000006f0000),
([c5,v1,c8,c7,b0,a0,c0],0x1000000007800007800000780000),
([c5,h8,f6,c7,b0,a0,c0],0x1000000007b00007b000007b0000),
([c5,p4,c8,c7,b0,a0,c0],0x1000000007900007900000790000),
([w6,f6,c8,c7,b0,a0,c0],0x1000000007c00007c000007c0000),
([c5,w7,c8,c7,b0,a0,c0],0x10000000018d000018d0000018d0000),
([c5,y4,c8,c7,b0,a0,c0],0x10000000018b000018b0000018b0000),
([f6,c8,p5,c7,b0,a0,c0],0x100000000180000180000018019e000),
([c5,c8,d7,c9,b0,a0,c0],0x101b001b001b0001b00001b000001b0000),
([c5,c8,f2,c7,b0,a0,c0],0x10190019001900019001001900000190000),
([n8,c8,d7,c7,b0,a0,c0],0x10002900290002900002900000290000),
([c5,c8,B5,c7,b0,a0,c0],0x10000500000000000000000),
([c5,c8,n7,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,v2,c7,b0,a0,c0],0x1038000038020038000038002000380000),
([c5,c8,B2,c7,b0,a0,c0],0x100000580005800005800000580000),
([c5,c8,G6,c7,b0,a0,c0],0x100001a00000000000000000),
([c8,d7,c7,e8,b0,a0,c0],0x1000400400040000400000400019c0),
([q3,c8,c7,d8,b0,a0,c0],0x102e002e002e00000002e000002e0000),
([c5,c8,c7,d8,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,q2,b0,a0,c0],0x102d002d002d00100101002d000002d0000),
([c5,c8,c7,y3,b0,a0,c0],0x100059005900000005900000590000),
([c5,c8,c7,Y5,b0,a0,c0],0x10006e006e00000006e000000000),
([c5,c8,c7,b0,B4,a0,c0],0x100000001001000000000000),
([c5,c8,c7,b0,Z1,a0,c0],0x1000000000000000000000),
([c5,c8,c7,b0,L0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,b0,m8,a0,c0],0x1000000000000000000000),
([c8,c7,d8,b0,m9,a0,c0],0x103003003000300000000030000),
([c5,c8,c7,b0,a0,c0,Y4],0x1000000000000000000000),
([c5,c8,c7,b0,a0,c0,G4],0x1000000000000000000000),
([c5,c8,c7,b0,a0,c0,Z2],0x100000002020000000000000),
([c5,c8,c7,b0,a0,c0,Y1],0x1000000000000000000000),
([G2,c8,c7,b0,a0,c0,w5],0x1000000000000000000000),
([e3,c8,c7,b0,a0,c0,w5],0x1000000000000000000000),
([c5,c8,c7,b0,a0,c0,s0],0x1001880000001a0000018800000188000),
([c5,c8,d7,c7,a0,c0,r7],0x1000001a0000000000000000),
([c5,c8,c7,d8,a0,c0,r7],0x1000000000000000000000),
([j3,i8,c5,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([j3,r8,c5,c8,c7,b0,a0,c0],0x100005000000000000000000000000),
([f8,c5,n6,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([j3,c5,h8,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([j3,c5,f6,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([f8,c5,f6,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([s8,c5,f6,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([r9,c5,f6,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([f8,c5,w7,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([j3,c5,y4,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([c5,v1,f6,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([c5,p4,f6,c8,c7,b0,a0,c0],0x10000000000000000000000000000),
([l4,c5,c8,d7,c7,b0,a0,c0],0x10000000000000000000000000000),
([B3,c5,c8,d7,c7,b0,a0,c0],0x10000000000000000000000000000),
([f8,c5,c8,d7,c7,b0,a0,c0],0x10000000000000000000000000000),
([q0,c5,c8,d7,c7,b0,a0,c0],0x10000000000000000000000000000),
([i4,c5,c8,d7,c7,b0,a0,c0],0x10000000000000000000000000000),
([c5,u9,c8,d7,c7,b0,a0,c0],0x10000000000000000000000000000),
([c5,f6,c8,d7,c7,b0,a0,c0],0x10000000000000000000000000000),
([c5,c8,f2,d7,c7,b0,a0,c0],0x10000000000000000000000000000),
([l4,c5,c8,c9,c7,b0,a0,c0],0x10000000000000000000000000000),
([f8,c5,c8,c9,c7,b0,a0,c0],0x10000000000000000000000000000),
([i8,c5,c8,c9,c7,b0,a0,c0],0x10000000000000000000000000000),
([L3,c5,c8,c9,c7,b0,a0,c0],0x100005000000000000000000000000),
([r8,c5,c8,c9,c7,b0,a0,c0],0x100005000000000000000000000000),
([n9,c5,c8,c9,c7,b0,a0,c0],0x10000000000000000000000000000),
([p6,c5,c8,c9,c7,b0,a0,c0],0x100002000000000000000000000000),
([c5,v1,c8,c9,c7,b0,a0,c0],0x10000000000000000000000000000),
([c5,h8,c8,c9,c7,b0,a0,c0],0x10000000000000000000000000000),
([c5,f6,c8,c9,c7,b0,a0,c0],0x10000000000000000000000000000),
([f8,c5,c8,v2,c7,b0,a0,c0],0x10000000000000000000000000000),
([l4,c5,c8,B2,c7,b0,a0,c0],0x10000000000000000000000000000),
([c5,c8,f2,c9,c7,b0,a0,c0],0x1000010000000060000000000000000),
([l4,c5,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([j3,c5,c8,c7,d8,b0,a0,c0],0x100000001000000000000000000000),
([f8,c5,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([s9,c5,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([k5,c5,c8,c7,d8,b0,a0,c0],0x100000000001000000000000000000),
([K9,c5,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([G1,c5,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([Z3,c5,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([y2,c5,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([c5,n6,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([c5,p4,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([c5,f6,c8,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([c5,c8,f2,c7,d8,b0,a0,c0],0x100000000001000000000000000000),
([c5,c8,d7,c7,d8,b0,a0,c0],0x10000000000000000000000000000),
([c5,c8,c9,c7,d8,b0,a0,c0],0x100000001000000000000000000000),
([j3,c5,c8,c7,q2,b0,a0,c0],0x100000001000000000000000000000),
([l4,c5,c8,c7,y3,b0,a0,c0],0x10000000000000000000000000000),
([j3,c5,c8,c7,b0,L4,a0,c0],0x100000005000000000000000000000),
([c5,c8,c7,d8,b0,m9,a0,c0],0x10000000000000000000000000000),
([c5,c8,c9,c7,b0,l6,a0,c0],0x100000001a000000000000000000000),
([c5,c8,c7,d8,b0,a0,c0,w5],0x10000000000000000000000000000),
([c5,c8,d7,c7,b0,a0,c0,s0],0x10000000000000000000000000000),
([c5,c8,c9,c7,b0,a0,c0,r7],0x100600000000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D6 : List StD := ([
([L5,c8,c7,b0,a0],0x10000000000),
([f8,G9,c5,c8,c7,a0],0x1000000000000000),
([f8,i4,c5,c8,c7,a0],0x106a06a006a00000000000),
([j9,c5,c8,c7,b0,c0],0x1000000000000000),
([c5,c8,d7,c7,s2,c0],0x1001990000000000000),
([G9,c5,c8,c7,a0,c0],0x1000000000000000),
([c5,s1,d7,c7,a0,c0],0x1001980000000000000),
([c5,c8,c7,d8,s2,c0],0x1000000000000000),
([c5,s1,c7,d8,a0,c0],0x1000000000000000),
([l7,c5,c7,b0,a0,c0],0x10000000068000068000),
([q1,c8,c9,b0,a0,c0],0x106b00000006b00006b000),
([L5,c8,c7,b0,a0,c0],0x1000000000000000),
([c8,p9,c9,b0,a0,c0],0x105e00000005e00005e000),
([c8,c9,e8,b0,a0,c0],0x105f00005f000000480485f000),
([c8,c7,b0,Z6,a0,c0],0x1000000000000000),
([c5,c8,c9,b0,a0,s0],0x1069000000069000069000),
([f8,i4,c5,c8,d7,c7,a0],0x1000000000000000000000),
([f8,r8,c5,c8,c9,c7,a0],0x1000000000000000000000),
([f8,r8,c5,c8,v2,c7,a0],0x1000000000000000000000),
([j3,c5,f6,c8,c9,b0,a0],0x100000000000000000000048),
([s8,c5,f6,c8,c9,b0,a0],0x1000000000000000000000),
([B3,i4,c5,c8,c7,b0,a0],0x1000000000000000000000),
([f8,i4,c5,c8,c7,b0,a0],0x1000000000000000000000),
([j3,c5,h8,f6,c7,b0,a0],0x1000000000000000000000),
([j3,q1,f6,c8,c7,b0,a0],0x1000000000000000000000),
([j3,f6,c8,p5,c7,b0,a0],0x1000000000000000000000),
([l4,c5,c8,d7,c9,b0,a0],0x1000000000000000000000),
([i4,c5,c8,d7,c9,b0,a0],0x1000000000000000000000),
([c5,f6,c8,d7,c9,b0,a0],0x100000000000000000004800),
([i4,c5,c8,f2,c7,b0,a0],0x1000000000000000000000),
([l4,c5,f6,c9,c7,b0,a0],0x1000000000000000000000),
([n9,c5,f6,c9,c7,b0,a0],0x1000000000000000000000),
([i4,c5,c8,c9,c7,b0,a0],0x1000000000000000000000),
([c5,h8,f6,c9,c7,b0,a0],0x1000000000000000000000),
([f6,c8,p5,c9,c7,b0,a0],0x1000000000000000000000),
([i4,c5,c8,c7,d8,b0,a0],0x1000000000000000000000),
([c5,c8,c9,c7,b0,B4,a0],0x1000000000000000000000),
([j9,c5,c8,f2,c7,b0,c0],0x1000000000000000000000),
([j9,c5,c8,d7,c7,b0,c0],0x1000000000000000000000),
([j9,c5,c8,c9,c7,b0,c0],0x1001ac0000000000000000000),
([j9,c5,c8,c7,d8,b0,c0],0x1000000000000000000000),
([f8,k5,c5,c8,c7,a0,c0],0x1000000000000000000000),
([f8,a0r,c5,c8,c7,a0,c0],0x1000000000000000000000),
([i8,k5,c5,c8,c7,a0,c0],0x1000000000000000000000),
([L3,p6,c5,c8,c7,a0,c0],0x1001ad0000000000000000000),
([r8,p6,c5,c8,c7,a0,c0],0x1000000000000000000000),
([f8,i4,c5,c8,c7,a0,c0],0x1000000000000000000000),
([i8,i4,c5,c8,c7,a0,c0],0x1000000000000000000000),
([r9,c5,h8,f6,c7,a0,c0],0x1000000000000000000000),
([r9,c5,p4,c8,c7,a0,c0],0x1000000000000000000000),
([k5,c5,h8,c8,c7,a0,c0],0x1000000000000000000000),
([i4,c5,h8,c8,c7,a0,c0],0x1000000000000000000000),
([f8,c5,c8,d7,c9,a0,c0],0x1000000000000000000000),
([i8,c5,c8,d7,c9,a0,c0],0x1000000000000000000000),
([p6,c5,c8,d7,c9,a0,c0],0x1000000000000000000000),
([c5,h8,c8,d7,c9,a0,c0],0x1000000000000000000000),
([f8,c5,c8,d7,v2,a0,c0],0x1000000000000000000000),
([q0,c5,h8,d7,c7,a0,c0],0x1000000000000000000000),
([f8,c5,c8,f2,c7,a0,c0],0x1000000000000000000000),
([i8,c5,c8,f2,c7,a0,c0],0x1000000000000000000000),
([p6,c5,c8,f2,c7,a0,c0],0x1000000000000000000000),
([c5,h8,c8,f2,c7,a0,c0],0x1000000000000000000000),
([f8,n8,c8,d7,c7,a0,c0],0x1000000000000000000000),
([L2,c5,c8,d7,c7,a0,c0],0x1000000000000000000000),
([f8,c5,c8,d7,c7,a0,c0],0x1000000000000000000000),
([p6,c5,c8,d7,c7,a0,c0],0x1000000000000000000000),
([a0p,c5,c8,d7,c7,a0,c0],0x1000000000000000000000),
([r9,c5,c8,d7,c7,a0,c0],0x1000000000000000000000),
([c5,h8,f6,d7,c7,a0,c0],0x1000000000000000000000),
([c5,w7,c8,d7,c7,a0,c0],0x1000000000000000000000),
([f8,c5,c8,B5,c7,a0,c0],0x1006d0000000000000000000),
([f8,c8,d7,c7,e8,a0,c0],0x1000000000000000000000),
([i8,c8,d7,c7,e8,a0,c0],0x1000000000000000000000),
([h8,c8,d7,c7,e8,a0,c0],0x1000000000000000000000),
([c5,c8,c9,c7,b0,s2,c0],0x1000000000000000000000),
([s8,c5,v1,c8,b0,a0,c0],0x1000000000000000000000),
([k5,c5,c8,f2,b0,a0,c0],0x1000000000000000000000),
([k5,c5,c8,d7,b0,a0,c0],0x1000000000000000000000),
([s8,c5,c8,d7,b0,a0,c0],0x1000000000000000000000),
([L9,c5,c8,n7,b0,a0,c0],0x10000000000000000000003f),
([j3,c5,c8,n7,b0,a0,c0],0x10000000000000000000003f),
([B6,c5,c8,n7,b0,a0,c0],0x10000000000000000000003f),
([c5,c8,G7,n7,b0,a0,c0],0x1000000000000000000000),
([s9,c5,h8,c7,d8,a0,c0],0x1000000000000000000000),
([f8,q3,c8,c7,d8,a0,c0],0x1000000000000000000000),
([G9,c5,c8,c7,d8,a0,c0],0x1000000000000000000000),
([p6,c5,c8,c7,d8,a0,c0],0x1000000000000000000000),
([r9,c5,c8,c7,d8,a0,c0],0x1000000000000000000000),
([L1,c5,c8,c7,d8,a0,c0],0x1000000000000000000000),
([c5,h8,f6,c7,d8,a0,c0],0x1000000000000000000000),
([q3,h8,c8,c7,d8,a0,c0],0x1000000000000000000000),
([c5,w7,c8,c7,d8,a0,c0],0x1000000000000000000000),
([i8,c5,c8,c7,q2,a0,c0],0x1000000000000000000000),
([c5,h8,c8,c7,q2,a0,c0],0x1000000000000000000000),
([c5,c8,d7,c7,q2,a0,c0],0x1000000000000000000000),
([i8,n9,c5,c7,b0,a0,c0],0x1000000000000000000001a90),
([l4,q0,c5,c7,b0,a0,c0],0x1000000000000000000000),
([q0,c5,u9,c7,b0,a0,c0],0x1000000000000000000000),
([n9,c5,n6,c9,b0,a0,c0],0x1000000000000000000000),
([n9,c5,v1,c7,b0,a0,c0],0x1000000000000000000000),
([s9,c5,p4,c7,b0,a0,c0],0x1000000000000000000000),
([k5,c5,c8,c9,b0,a0,c0],0x1000000000000000000000),
([q0,c5,c8,c9,b0,a0,c0],0x1000000000000000000000),
([s8,c5,c8,c9,b0,a0,c0],0x1000000000000000000000),
([c5,u9,c8,c9,b0,a0,c0],0x1000000000000000000000),
([c5,y4,c8,c9,b0,a0,c0],0x1000000000000000000000),
([c5,n6,c8,v2,b0,a0,c0],0x1000000000000000000000),
([q3,s9,c8,c7,b0,a0,c0],0x1000000000000000000000),
([q3,k5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([B3,n8,c8,c7,b0,a0,c0],0x1000000000000000000000),
([n8,i4,c8,c7,b0,a0,c0],0x1000000000000000000000),
([l4,w6,f6,c7,b0,a0,c0],0x1000000000000000000000),
([w6,r9,c8,c7,b0,a0,c0],0x1000000000000000000000),
([s9,c5,f6,c7,b0,a0,c0],0x1000000000000000000000),
([n9,c5,f6,c7,b0,a0,c0],0x1000000000000000000000),
([a02,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0a,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0u,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0b,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0l,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([k5,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0w,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([r8,q1,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a07,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0C,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0g,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([l7,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0i,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([p6,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([M4,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([B6,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([i4,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0d,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0B,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a05,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0t,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a00,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([Z9,c5,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,Z8,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,a0o,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,a03,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,a0s,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,a0f,c8,c7,b0,a0,c0],0x1000000000000000000000),
([w6,h8,f6,c7,b0,a0,c0],0x1000000000000000000000),
([c5,h8,y4,c7,b0,a0,c0],0x1000000000000000000000),
([q3,p4,c8,c7,b0,a0,c0],0x1000000000000000000000),
([w6,p4,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a04,p4,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,a08,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,a0y,c8,c7,b0,a0,c0],0x1000000000000000000000),
([a0A,w7,c8,c7,b0,a0,c0],0x1000000000000000000000),
([q1,y4,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,a0n,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,M2,c8,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,a0e,c7,b0,a0,c0],0x1000000000000000000000),
([u9,c8,Z7,c7,b0,a0,c0],0x1000000000000000000000),
([v1,c8,L6,c7,b0,a0,c0],0x1000000000000000000000),
([p4,c8,L7,c7,b0,a0,c0],0x1000000000000000000000),
([s8,c8,p5,c7,b0,a0,c0],0x1000000000000000000000),
([r9,c8,p5,c7,b0,a0,c0],0x1000000000000000000000),
([v1,c8,p5,c7,b0,a0,c0],0x1000000000000000000000),
([h8,f6,p5,c7,b0,a0,c0],0x1000000000000000000000),
([p4,c8,p5,c7,b0,a0,c0],0x1000000000000000000000),
([w7,c8,a0z,c7,b0,a0,c0],0x1000000000000000000000),
([n8,c8,d7,c9,b0,a0,c0],0x1000000000000000000000),
([c5,c8,B5,c9,b0,a0,c0],0x1000000000000000000000),
([c5,c8,d7,v2,b0,a0,c0],0x1000000000000000000000),
([c5,c8,d7,B2,b0,a0,c0],0x1000000000000000000000),
([l7,c5,f2,c7,b0,a0,c0],0x100000000680000000000000),
([l7,c5,d7,c7,b0,a0,c0],0x1000000000000000000000),
([q3,c8,f2,c7,b0,a0,c0],0x1000000000000000000000),
([n8,c8,f2,c7,b0,a0,c0],0x1000000000000000000000),
([G8,c8,f2,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,f2,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,a0h,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,a0m,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,n7,c9,b0,a0,c0],0x1000000000000000000000),
([c5,c8,G7,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,a0x,c7,b0,a0,c0],0x1000000000000006c0000000),
([c5,c8,c9,G6,b0,a0,c0],0x1000000000000000000000),
([l7,c5,c9,c7,b0,a0,c0],0x100006c00000000000000000),
([c5,s1,c9,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,a09,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,v2,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,a06,c7,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,M5,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,M0,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,M3,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,M1,b0,a0,c0],0x1000000000000000000000),
([c8,f2,c7,k3,b0,a0,c0],0x10000000000001aa000000000),
([q0,c8,c7,e8,b0,a0,c0],0x10000000000000003f000000),
([i4,c8,c7,e8,b0,a0,c0],0x1000000000000000000000),
([u9,c8,c7,e8,b0,a0,c0],0x1000000000000000000000),
([c8,d7,c9,e8,b0,a0,c0],0x1000000000000000000000),
([c8,f2,c7,e8,b0,a0,c0],0x10000000000004000000000),
([c8,B5,c7,a0D,b0,a0,c0],0x1000000000000000000000),
([c5,f2,c7,t0,b0,a0,c0],0x10000000000001ab000000000),
([c5,c8,c7,B7,b0,a0,c0],0x1000000000000000000000),
([l7,c5,c7,d8,b0,a0,c0],0x1000000000000000000000),
([q1,c8,c7,d8,b0,a0,c0],0x1000000000000000000000),
([c8,p9,c7,d8,b0,a0,c0],0x1000000000000000000000),
([c8,L7,c7,d8,b0,a0,c0],0x1000000000000000000000),
([c8,p5,c7,d8,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c9,q2,b0,a0,c0],0x1000000000000000000000),
([G5,c8,c7,q2,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,q2,b0,a0,c0],0x1000000000000000000000),
([q1,c8,c7,q2,b0,a0,c0],0x1000000000000000000000),
([a0k,c8,c7,y3,b0,a0,c0],0x1000000000000000000000),
([c5,f6,c7,y3,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,a01,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,a0v,b0,a0,c0],0x1000000000000000000000),
([c8,c7,k3,d8,b0,a0,c0],0x1000000000000000000000),
([c8,c7,e8,d8,b0,a0,c0],0x1000000000000000000000),
([q1,c8,c7,b0,L4,a0,c0],0x1000000000000000000000),
([f8,c5,c8,c7,B4,a0,c0],0x1000000000000000000000),
([i8,c8,c7,d8,m9,a0,c0],0x1000000000000000000000),
([h8,c8,c7,d8,m9,a0,c0],0x1000000000000000000000),
([s9,c8,c7,b0,m9,a0,c0],0x1000000000000000000000),
([k5,c8,c7,b0,m9,a0,c0],0x1000000000000000000000),
([p4,c8,c7,b0,m9,a0,c0],0x1000000000000000000000),
([c8,f2,c7,b0,m9,a0,c0],0x10000000000003000000000),
([c8,c7,d8,b0,m9,a0,c0],0x1000000000000000000000),
([c8,c7,y3,b0,a0j,a0,c0],0x1000000000000000000000),
([c8,c7,b0,B4,a0q,a0,c0],0x1000000000000000000000),
([c5,c8,c7,d8,a0c,a0,c0],0x1000000000000000000000),
([c5,c8,d7,c9,l6,a0,c0],0x1000000000000000000000),
([c5,c8,f2,c7,l6,a0,c0],0x1000000000000000000000),
([c5,c8,d7,c7,a0,c0,G4],0x1000000000000000000000),
([c8,c7,b0,L0,a0,c0,w5],0x1000000000000000000000),
([f8,c5,c8,d7,c7,a0,s0],0x1000000000000000000000),
([c5,c8,d7,c9,b0,a0,s0],0x1000000000000000000000),
([c5,c8,f2,c7,b0,a0,s0],0x1000000000000000000000),
([c5,c8,c7,d8,b0,a0,s0],0x1000000000000000000000),
([n8,c8,c7,b0,a0,c0,s0],0x1000000000000000000000),
([c5,c8,n7,b0,a0,c0,L8],0x1000000000000000000000),
([k5,c5,c8,c7,a0,c0,r7],0x1000000000000000000000),
([i4,c5,c8,c7,a0,c0,r7],0x1000000000000000000000),
([c5,c8,d7,c9,a0,c0,r7],0x1000000000000000000000),
([c5,c8,f2,c7,a0,c0,r7],0x1000000000000000000000),
([c8,d7,c7,e8,a0,c0,r7],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D5 : List StD := ([
([f8,n8,i4,c8,c7,a0],0x1000000000000000),
([f8,i4,c5,c8,c7,a0],0x1000000000000000),
([f8,H0,c5,c8,c7,a0],0x1000000000000000),
([p6,i4,c5,c8,c7,a0],0x1000000000000000),
([i4,H0,c5,c8,c7,a0],0x1000000000000000),
([c5,h8,f6,d7,c9,a0],0x1000000000000000),
([f8,i4,c8,c7,e8,a0],0x1000000000000000),
([L9,B6,c5,c8,b0,a0],0x1000000000000000),
([j3,B6,c5,c8,b0,a0],0x1000000000000000),
([k5,i4,c5,c8,b0,a0],0x1000000000000000),
([l4,q0,c5,c9,b0,a0],0x1000000000000000),
([a0N,c5,c8,c9,b0,a0],0x1000000000000000),
([q1,f6,c8,c9,b0,a0],0x1000000000000000),
([c5,M2,c8,c9,b0,a0],0x1000000000000000),
([a0K,c5,c8,c7,b0,a0],0x1000000000000000),
([l4,c5,c7,M1,b0,a0],0x1000000000000000),
([i4,c8,c9,e8,b0,a0],0x1000000000000000),
([c5,c8,c9,B7,b0,a0],0x1000000000000000),
([a0M,j9,c5,c7,b0,c0],0x1000000000000000),
([M7,j9,c5,c7,b0,c0],0x1000000000000000),
([l7,j9,c5,c7,b0,c0],0x1000000000000000),
([q3,j9,c8,c7,b0,c0],0x1000000000000000),
([a0L,j9,c8,c7,b0,c0],0x1000000000000000),
([M6,j9,c8,c7,b0,c0],0x1000000000000000),
([n8,j9,c8,c7,b0,c0],0x1000000000000000),
([G8,j9,c8,c7,b0,c0],0x1000000000000000),
([a0O,c5,c8,c7,b0,c0],0x1000000000000000),
([a0H,c5,c8,c7,b0,c0],0x1000000000000000),
([j9,c5,c8,c7,b0,c0],0x1000000000000000),
([a0F,c5,c8,c7,b0,c0],0x1000000000000000),
([j9,c8,c7,k3,b0,c0],0x1000000000000000),
([j9,c8,c7,e8,b0,c0],0x1000000000000000),
([j9,c5,c7,t0,b0,c0],0x1000000000000000),
([j9,c8,c7,b0,m9,c0],0x1000000000000000),
([k5,p6,c5,c8,a0,c0],0x1000000000000000),
([M4,c5,c8,d7,a0,c0],0x1000000000000000),
([k5,c5,c8,c7,s2,c0],0x1000000000000000),
([i4,c5,c8,c7,s2,c0],0x1000000000000000),
([c5,c8,d7,c9,s2,c0],0x1000000000000000),
([c5,c8,f2,c7,s2,c0],0x1000000000000000),
([s9,r9,c5,c7,a0,c0],0x1000000000000000),
([k5,c5,s1,c7,a0,c0],0x1000000000000000),
([i4,c5,s1,c7,a0,c0],0x1000000000000000),
([a0P,c5,c8,c7,a0,c0],0x1000000000000000),
([H0,c5,c8,c7,a0,c0],0x1000000000000000),
([c5,s1,d7,c9,a0,c0],0x1000000000000000),
([c5,s1,f2,c7,a0,c0],0x1000000000000000),
([c5,c8,d7,M5,a0,c0],0x1000000000000000),
([c5,c8,d7,M0,a0,c0],0x1000000000000000),
([i8,c5,c7,M3,a0,c0],0x1000000000000000),
([c8,d7,c7,e8,s2,c0],0x1000000000000000),
([s1,d7,c7,e8,a0,c0],0x1000000000000000),
([c5,h8,c7,B7,a0,c0],0x1000000000000000),
([n9,s8,c5,b0,a0,c0],0x1000000000000000),
([c5,c8,n7,q2,a0,c0],0x1000000000000000),
([n9,c5,n7,b0,a0,c0],0x1000000000000000),
([l7,c5,n7,b0,a0,c0],0x1000000000000000),
([q3,l7,c7,b0,a0,c0],0x1000000000000000),
([n8,l7,c7,b0,a0,c0],0x1000000000000000),
([G8,l7,c7,b0,a0,c0],0x1000000000000000),
([q0,c5,B2,b0,a0,c0],0x1000000000000000),
([l7,c5,c7,b0,a0,c0],0x1000000000000000),
([a0J,c8,c7,b0,a0,c0],0x1000000000000000),
([a0E,c8,c7,b0,a0,c0],0x1000000000000000),
([a0I,c8,c7,b0,a0,c0],0x1000000000000000),
([n9,p9,c9,b0,a0,c0],0x1000000000000000),
([n9,L6,c7,b0,a0,c0],0x1000000000000000),
([c8,a0G,c7,b0,a0,c0],0x1000000000000000),
([n9,p5,c7,b0,a0,c0],0x1000000000000000),
([l7,c7,k3,b0,a0,c0],0x1000000000000000),
([l7,c7,e8,b0,a0,c0],0x1000000000000000),
([l7,c7,b0,m9,a0,c0],0x1000000000000000),
([i4,c5,c8,c7,a0,G4],0x1000000000000000),
([n8,c8,c9,b0,a0,s0],0x1000000000000000),
([c5,c8,G7,b0,a0,L8],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D4 : List StD := ([
([c5,h8,c9,B7,a0],0x10000000000),
([a0Q,c5,c8,b0,a0],0x10000000000),
([M6,M7,c7,b0,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D3 : List StD := []
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := by intro s h; cases h
theorem b7_C4x0:lv true b7_T b7_t 3 b7_D3 b7_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 24 b7_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  ))
theorem b7_C5x0:lv true b7_T b7_t 4 b7_D4 b7_D5 0:=lF (by decide +kernel)
theorem b7_C5x1:lv true b7_T b7_t 4 b7_D4 b7_D5 1:=lF (by decide +kernel)
theorem b7_C5x2:lv true b7_T b7_t 4 b7_D4 b7_D5 2:=lF (by decide +kernel)
theorem b7_C5x3:lv true b7_T b7_t 4 b7_D4 b7_D5 3:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 24 b7_D5 4 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  · exact b7_C5x1
  · exact b7_C5x2
  · exact b7_C5x3
  ))
theorem b7_C6x0:lv true b7_T b7_t 5 b7_D5 b7_D6 0:=lF (by decide +kernel)
theorem b7_C6x1:lv true b7_T b7_t 5 b7_D5 b7_D6 1:=lF (by decide +kernel)
theorem b7_C6x2:lv true b7_T b7_t 5 b7_D5 b7_D6 2:=lF (by decide +kernel)
theorem b7_C6x3:lv true b7_T b7_t 5 b7_D5 b7_D6 3:=lF (by decide +kernel)
theorem b7_C6x4:lv true b7_T b7_t 5 b7_D5 b7_D6 4:=lF (by decide +kernel)
theorem b7_C6x5:lv true b7_T b7_t 5 b7_D5 b7_D6 5:=lF (by decide +kernel)
theorem b7_C6x6:lv true b7_T b7_t 5 b7_D5 b7_D6 6:=lF (by decide +kernel)
theorem b7_C6x7:lv true b7_T b7_t 5 b7_D5 b7_D6 7:=lF (by decide +kernel)
theorem b7_C6x8:lv true b7_T b7_t 5 b7_D5 b7_D6 8:=lF (by decide +kernel)
theorem b7_C6x9:lv true b7_T b7_t 5 b7_D5 b7_D6 9:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 24 b7_D6 10 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  · exact b7_C6x1
  · exact b7_C6x2
  · exact b7_C6x3
  · exact b7_C6x4
  · exact b7_C6x5
  · exact b7_C6x6
  · exact b7_C6x7
  · exact b7_C6x8
  · exact b7_C6x9
  ))
theorem b7_C7x0:lv true b7_T b7_t 6 b7_D6 b7_D7 0:=lF (by decide +kernel)
theorem b7_C7x1:lv true b7_T b7_t 6 b7_D6 b7_D7 1:=lF (by decide +kernel)
theorem b7_C7x2:lv true b7_T b7_t 6 b7_D6 b7_D7 2:=lF (by decide +kernel)
theorem b7_C7x3:lv true b7_T b7_t 6 b7_D6 b7_D7 3:=lF (by decide +kernel)
theorem b7_C7x4:lv true b7_T b7_t 6 b7_D6 b7_D7 4:=lF (by decide +kernel)
theorem b7_C7x5:lv true b7_T b7_t 6 b7_D6 b7_D7 5:=lF (by decide +kernel)
theorem b7_C7x6:lv true b7_T b7_t 6 b7_D6 b7_D7 6:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I7 : LevelN true b7_T 7 b7_D7 := levelStep b7_B b7_W b7_I6 (chunks 24 b7_D7 7 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C7x0
  · exact b7_C7x1
  · exact b7_C7x2
  · exact b7_C7x3
  · exact b7_C7x4
  · exact b7_C7x5
  · exact b7_C7x6
  ))
theorem b7_C8x0:lv true b7_T b7_t 7 b7_D7 b7_D8 0:=lF (by decide +kernel)
theorem b7_C8x1:lv true b7_T b7_t 7 b7_D7 b7_D8 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I8 : LevelN true b7_T 8 b7_D8 := levelStep b7_B b7_W b7_I7 (chunks 24 b7_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C8x0
  · exact b7_C8x1
  ))
theorem b7_C9x0:lv true b7_T b7_t 8 b7_D8 b7_D9 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I9 : LevelN true b7_T 9 b7_D9 := levelStep b7_B b7_W b7_I8 (chunks 24 b7_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C9x0
  ))
theorem b7_L : LowN true b7_R b7_T 10 := lowSearch b7_B b7_I9 (by decide +kernel)
def b8_T : Nat := 0xfffcfefcff000000f0a0000000000000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b8_E : List (Nat × Nat × Nat) := [(0,52,53),(1,96,98),(2,49,53),(3,52,60),(4,37,53),(5,21,53),(6,24,88)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0x33333333333333333333333333333333,10,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b8_B b7_B b7_L (by decide +kernel)
def b8_Z : List SliceD := [(0x33333333333333333333333333333333,10,[0, 2, 3, 4, 5, 6])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64)],0xf5cfefcff00000000000000000000000000000000000000000000000000000000fcfefc0f000000f0a000000000000000000000000000000000000000000000010000fcff000000f0a00000000000000000000000000000000000000000000003000200ff00000050a000000000000000000000000000000000000000000000003010300f000000f0a000000000000000000000000000000000000000000000000c040c03000000302000000000000000000000000000000000000000000000000402040100000010a0000000000000))
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D10 : List StD := ([
([c5,c8,c7,b0,a0,c0,c6],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D9 : List StD := []
theorem b8_I9 : LevelN true b8_T 9 b8_D9 := by intro s h; cases h
theorem b8_C10x0:lv true b8_T b8_t 9 b8_D9 b8_D10 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I10 : LevelN true b8_T 10 b8_D10 := levelStep b8_B b8_W b8_I9 (chunks 24 b8_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C10x0
  ))
theorem b8_L : LowN true b8_R b8_T 11 := lowSearch b8_B b8_I10 (by decide +kernel)
def b9_T : Nat := 0xfefecc00f0000000fefecc00f0000000
def b9_R : List Nat := [0, 1, 2, 3, 4, 5]
def b9_E : List (Nat × Nat × Nat) := [(0,48,49),(1,40,42),(2,24,28),(3,20,28),(4,12,28),(5,10,42)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0x4444444444444444,5,[2, 3, 4, 5]) := mkSlice (w:=2) b9_B b5_B b5_L (by decide +kernel)
theorem b9_S1 : SliceN true b9_R b9_T (0x5050505050505050,5,[1, 3, 5, 4]) := mkSlice (w:=4) b9_B b5_B b5_L (by decide +kernel)
theorem b9_S2 : SliceN true b9_R b9_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b9_B b5_B b5_L (by decide +kernel)
theorem b9_S3 : SliceN true b9_R b9_T (0xa0a0a0a0a0a0a0a0,5,[1, 3, 5, 4]) := mkSlice (w:=5) b9_B b5_B b5_L (by decide +kernel)
theorem b9_S4 : SliceN true b9_R b9_T (0xaa00aa00aa00aa00,4,[1, 2, 4, 5]) := mkSlice (w:=9) b9_B b2_B b2_L (by decide +kernel)
theorem b9_S5 : SliceN true b9_R b9_T (0x5555000055550000,4,[1, 3, 2, 5]) := mkSlice (w:=16) b9_B b2_B b2_L (by decide +kernel)
theorem b9_S6 : SliceN true b9_R b9_T (0x5555555500000000,4,[2, 3, 1, 4]) := mkSlice (w:=32) b9_B b2_B b2_L (by decide +kernel)
theorem b9_S7 : SliceN true b9_R b9_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b9_B b0_B b0_L (by decide +kernel)
theorem b9_S8 : SliceN true b9_R b9_T (0x3333000033330000,4,[0, 3, 2, 5]) := mkSlice (w:=16) b9_B b2_B b2_L (by decide +kernel)
theorem b9_S9 : SliceN true b9_R b9_T (0xf0f0f0f00000000,4,[0, 3, 1, 4]) := mkSlice (w:=32) b9_B b2_B b2_L (by decide +kernel)
def b9_Z : List SliceD := [(0x4444444444444444,5,[2, 3, 4, 5]),(0x5050505050505050,5,[1, 3, 5, 4]),(0x8888888888888888,5,[2, 3, 4, 5]),(0xa0a0a0a0a0a0a0a0,5,[1, 3, 5, 4]),(0xaa00aa00aa00aa00,4,[1, 2, 4, 5]),(0x5555000055550000,4,[1, 3, 2, 5]),(0x5555555500000000,4,[2, 3, 1, 4]),(0x4040404040404040,4,[3, 4, 5]),(0x3333000033330000,4,[0, 3, 2, 5]),(0xf0f0f0f00000000,4,[0, 3, 1, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,b9_S1,b9_S2,b9_S3,b9_S4,b9_S5,b9_S6,b9_S7,b9_S8,b9_S9,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(8,[]),(2,[]),(4,[]),(5,[]),(6,[]),(3,[]),(7,[]),(9,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32)],0xefecc00000000000efecc00000000000000000000000000000000000000000032fe0c00f000000032fe0c00f0000000000000000000000000000000000000000032cc00f00000000032cc00f00000000000000000000000000000000000000010120c00f000000010120c00f0000000000000000000000000000000000000000404cc00300000000404cc00300000000000000000000000000000000000000002024400100000000202440010000000))
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := [0,1,2,3,4,5,6,7,8,9,300]
def b9_P : List Nat := []
noncomputable def b9_D7 : List StD := ([
([c5,c8,c7,b0,a0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D6 : List StD := ([
([c5,c8,d4,b0,a0,c0],0x1000000000000000),
([c5,f6,c7,b0,a0,c0],0x1000000000000000),
([c5,c8,c7,d3,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,d8,b0,a0,c0],0x1000000000000000000000),
([c5,c8,c7,b0,e5,a0,c0],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D5 : List StD := ([
([a0R,c5,c8,c7,a0,c0],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D4 : List StD := []
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := by intro s h; cases h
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
theorem b9_C7x0:lv true b9_T b9_t 6 b9_D6 b9_D7 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I7 : LevelN true b9_T 7 b9_D7 := levelStep b9_B b9_W b9_I6 (chunks 24 b9_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C7x0
  ))
theorem b9_L : LowN true b9_R b9_T 8 := lowSearch b9_B b9_I7 (by decide +kernel)
def b10_T : Nat := 0xffa0c000ffa0c000ffa0c000ffa0c000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN true b10_R b10_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b10_B b5_B b5_L (by decide +kernel)
def b10_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN true b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b10_t : Tabs := (b10_C.map (mkCut true b10_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa00000000000000000000000000000000000005f20c0005f20c0005f20c0005f20c0000000000000000000000000000000000005a0c00005a0c00005a0c00005a0c000000000000000000000000000000000000120c0000120c0000120c0000120c0000000000000000000000000000000000000a0400000a0400000a0400000a04000))
theorem b10_W : TabsP true b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := []
def b10_P : List Nat := [0]
noncomputable def b10_D5 : List StD := ([
([c5,c8,c7,b0,a0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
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
def b11_T : Nat := 0xfac00000fac00000fac00000fac00000
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,24,25),(1,20,22),(2,18,22),(3,17,25),(4,6,22)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
def b11_Z : List SliceD := []
theorem b11_Y : ∀ s ∈ b11_Z, SliceN true b11_R b11_T s := by
  intro s h; cases h
def b11_C : List (Nat × List (Nat × Nat × Nat)) := []
def b11_t : Tabs := (b11_C.map (mkCut true b11_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xfac00000fac00000fac00000fac00000000000000000000000000000000000003ac000003ac000003ac000003ac000000000000000000000000000000000000052c0000052c0000052c0000052c000000000000000000000000000000000000010c0000010c0000010c0000010c00000000000000000000000000000000000000a4000000a4000000a4000000a400000))
theorem b11_W : TabsP true b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := []
noncomputable def b11_D4 : List StD := ([
([c5,c8,c7,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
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
def b12_T : Nat := 0xfeccf000feccf000feccf000feccf000
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
def b12_Z : List SliceD := []
theorem b12_Y : ∀ s ∈ b12_Z, SliceN true b12_R b12_T s := by
  intro s h; cases h
def b12_C : List (Nat × List (Nat × Nat × Nat)) := []
def b12_t : Tabs := (b12_C.map (mkCut true b12_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0xecc00000ecc00000ecc00000ecc000000000000000000000000000000000000320cf000320cf000320cf000320cf000000000000000000000000000000000001200f0001200f0001200f0001200f0000000000000000000000000000000000004cc300004cc300004cc300004cc30000000000000000000000000000000000002441000024410000244100002441000))
theorem b12_W : TabsP true b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := []
noncomputable def b12_D4 : List StD := ([
([c5,c8,c7,b0,a0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D3 : List StD := []
theorem b12_I3 : LevelN true b12_T 3 b12_D3 := by intro s h; cases h
theorem b12_C4x0:lv true b12_T b12_t 3 b12_D3 b12_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I4 : LevelN true b12_T 4 b12_D4 := levelStep b12_B b12_W b12_I3 (chunks 24 b12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C4x0
  ))
theorem b12_L : LowN true b12_R b12_T 5 := lowSearch b12_B b12_I4 (by decide +kernel)
def b13_T : Nat := 0xfff0c800fff0c800fff0c800fff0c800
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,4,20)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0x55555555,5,[1, 2, 3, 4]) := mkSlice (w:=0) b13_B b5_B b5_L (by decide +kernel)
def b13_Z : List SliceD := [(0x55555555,5,[1, 2, 3, 4])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x37f0000037f0000037f0000037f00000000000000000000000000000000000000f30c8000f30c8000f30c8000f30c8000000000000000000000000000000000000f0480000f0480000f0480000f04800000000000000000000000000000000000030c8000030c8000030c8000030c8000000000000000000000000000000000000104800001048000010480000104800))
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [0]
noncomputable def b13_D5 : List StD := ([
([c5,c8,c7,b0,a0],0x10000101001010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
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
def b14_T : Nat := 0xfffafc00fffafc00fffafc00fffafc00
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0x55555555,5,[1, 2, 4, 3]) := mkSlice (w:=0) b14_B b6_B b6_L (by decide +kernel)
def b14_Z : List SliceD := [(0x55555555,5,[1, 2, 4, 3])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],([(0,1),(0,2),(0,4),(0,8),(0,16)],0x3fa000003fa000003fa000003fa0000000000000000000000000000000000000502fc000502fc000502fc000502fc000000000000000000000000000000000000503c0000503c0000503c0000503c000000000000000000000000000000000000100c0000100c0000100c0000100c0000000000000000000000000000000000000a0400000a0400000a0400000a0400))
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D5 : List StD := ([
([c5,c8,c7,b0,a0],0x10000101010101010)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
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
def b15_T : Nat := 0xfffcfefcff000000f0a0000000000000
def b15_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b15_E : List (Nat × Nat × Nat) := [(0,52,53),(1,96,98),(2,49,53),(3,52,60),(4,37,53),(5,21,53),(6,24,88)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN false b15_R b15_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 6, 5]) := mkSlice (w:=1) b15_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b15_S1 : SliceN false b15_R b15_T (0x33333333333333333333333333333333,10,[0, 2, 3, 4, 5, 6]) := mkSlice (w:=0) b15_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b15_S2 : SliceN false b15_R b15_T (0x30303030303030303030303030303030,7,[0, 3, 4, 6, 5]) := mkSlice (w:=4) b15_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b15_S3 : SliceN false b15_R b15_T (0x88888888888888888888888888888888,6,[2, 3, 4, 6, 5]) := mkSlice (w:=3) b15_B b10_B (lower_down b10_L) (by decide +kernel)
theorem b15_S4 : SliceN false b15_R b15_T (0x10101010101010101010101010101010,5,[3, 4, 5, 6]) := mkSlice (w:=4) b15_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b15_S5 : SliceN false b15_R b15_T (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1, 4, 3, 5, 6]) := mkSlice (w:=1) b15_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b15_S6 : SliceN false b15_R b15_T (0x20202020202020202020202020202020,5,[3, 4, 6, 5]) := mkSlice (w:=5) b15_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b15_S7 : SliceN false b15_R b15_T (0x55005500550055005500550055005500,7,[1, 2, 5, 4, 6]) := mkSlice (w:=8) b15_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b15_S8 : SliceN false b15_R b15_T (0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1, 4, 2, 6, 5]) := mkSlice (w:=1) b15_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b15_S9 : SliceN false b15_R b15_T (0x22002200220022002200220022002200,5,[2, 4, 5, 6]) := mkSlice (w:=9) b15_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b15_S10 : SliceN false b15_R b15_T (0x55550000555500005555000055550000,7,[1, 2, 5, 3, 6]) := mkSlice (w:=16) b15_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b15_S11 : SliceN false b15_R b15_T (0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[1, 2, 3, 6, 5]) := mkSlice (w:=17) b15_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b15_S12 : SliceN false b15_R b15_T (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,7,[0, 3, 4, 6, 5]) := mkSlice (w:=6) b15_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b15_S13 : SliceN false b15_R b15_T (0x33003300330033003300330033003300,7,[0, 2, 5, 4, 6]) := mkSlice (w:=8) b15_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b15_S14 : SliceN false b15_R b15_T (0x44004400440044004400440044004400,5,[2, 4, 5, 6]) := mkSlice (w:=10) b15_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b15_S15 : SliceN false b15_R b15_T (0xcccc0000cccc0000cccc0000cccc0000,6,[0, 2, 3, 5, 6]) := mkSlice (w:=18) b15_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b15_S16 : SliceN false b15_R b15_T (0x33333333000000003333333300000000,8,[0, 3, 4, 2, 6]) := mkSlice (w:=32) b15_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b15_S17 : SliceN false b15_R b15_T (0x33333333333333330000000000000000,5,[0, 2, 4, 3, 5]) := mkSlice (w:=64) b15_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b15_S18 : SliceN false b15_R b15_T (0x10001000100010001000100010001000,4,[4, 5, 6]) := mkSlice (w:=12) b15_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b15_S19 : SliceN false b15_R b15_T (0x30300000303000003030000030300000,5,[0, 3, 6, 5]) := mkSlice (w:=20) b15_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b15_S20 : SliceN false b15_R b15_T (0xf0f0f0f0f0f0f0f0000000000000000,5,[0, 1, 4, 3, 5]) := mkSlice (w:=64) b15_B b12_B (lower_down b12_L) (by decide +kernel)
theorem b15_S21 : SliceN false b15_R b15_T (0xff000000ff000000ff000000ff0000,5,[0, 1, 6, 2, 5]) := mkSlice (w:=16) b15_B b11_B (lower_down b11_L) (by decide +kernel)
theorem b15_S22 : SliceN false b15_R b15_T (0xffff000000000000ffff000000000000,6,[0, 1, 3, 6, 2]) := mkSlice (w:=48) b15_B b14_B (lower_down b14_L) (by decide +kernel)
def b15_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1, 2, 3, 4, 6, 5]),(0x33333333333333333333333333333333,10,[0, 2, 3, 4, 5, 6]),(0x30303030303030303030303030303030,7,[0, 3, 4, 6, 5]),(0x88888888888888888888888888888888,6,[2, 3, 4, 6, 5]),(0x10101010101010101010101010101010,5,[3, 4, 5, 6]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1, 4, 3, 5, 6]),(0x20202020202020202020202020202020,5,[3, 4, 6, 5]),(0x55005500550055005500550055005500,7,[1, 2, 5, 4, 6]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1, 4, 2, 6, 5]),(0x22002200220022002200220022002200,5,[2, 4, 5, 6]),(0x55550000555500005555000055550000,7,[1, 2, 5, 3, 6]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[1, 2, 3, 6, 5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,7,[0, 3, 4, 6, 5]),(0x33003300330033003300330033003300,7,[0, 2, 5, 4, 6]),(0x44004400440044004400440044004400,5,[2, 4, 5, 6]),(0xcccc0000cccc0000cccc0000cccc0000,6,[0, 2, 3, 5, 6]),(0x33333333000000003333333300000000,8,[0, 3, 4, 2, 6]),(0x33333333333333330000000000000000,5,[0, 2, 4, 3, 5]),(0x10001000100010001000100010001000,4,[4, 5, 6]),(0x30300000303000003030000030300000,5,[0, 3, 6, 5]),(0xf0f0f0f0f0f0f0f0000000000000000,5,[0, 1, 4, 3, 5]),(0xff000000ff000000ff000000ff0000,5,[0, 1, 6, 2, 5]),(0xffff000000000000ffff000000000000,6,[0, 1, 3, 6, 2])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN false b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,b15_S1,b15_S2,b15_S3,b15_S4,b15_S5,b15_S6,b15_S7,b15_S8,b15_S9,b15_S10,b15_S11,b15_S12,b15_S13,b15_S14,b15_S15,b15_S16,b15_S17,b15_S18,b15_S19,b15_S20,b15_S21,b15_S22,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(20,[]),(5,[]),(4,[]),(18,[]),(8,[]),(7,[]),(2,[]),(6,[]),(1,[]),(16,[]),(12,[]),(10,[]),(1,[(0,0,1)]),(16,[(0,0,3)]),(0,[]),(16,[(1,0,3)]),(1,[(0,0,2)]),(16,[(0,0,1)]),(13,[]),(16,[(1,0,1)]),(1,[(0,0,3)]),(16,[(0,0,2)]),(1,[(1,0,3)]),(22,[]),(1,[(0,0,5)]),(16,[(0,0,4)]),(1,[(1,0,5)]),(16,[(1,0,4)]),(16,[(0,1,3)]),(1,[(0,1,2)]),(19,[]),(16,[(1,1,3)]),(16,[(0,2,3)]),(1,[(0,1,3)]),(16,[(0,3,4)]),(1,[(0,1,5)]),(16,[(1,3,4)]),(1,[(0,2,3)]),(16,[(0,1,2)]),(1,[(0,2,5)]),(16,[(0,1,4)]),(16,[(1,1,4)]),(1,[(0,3,5)]),(16,[(0,2,4)]),(15,[]),(1,[(1,3,5)]),(10,[(1,0,1)]),(7,[(0,1,2)]),(10,[(0,1,2)]),(7,[(0,2,4)]),(0,[(0,1,5)]),(0,[(0,2,4)]),(0,[(0,4,5)]),(9,[]),(14,[]),(10,[(0,1,3)]),(16,[(1,0,1),(0,1,4)]),(11,[]),(16,[(1,0,1),(0,2,5)]),(10,[(0,2,3)]),(7,[(0,2,3)]),(13,[(0,3,4)]),(1,[(0,0,3),(1,5,6)]),(16,[(1,0,2)]),(1,[(1,0,3),(0,2,6)]),(1,[(1,0,3),(0,5,6)]),(19,[(0,0,3)]),(10,[(0,3,4)]),(3,[]),(1,[(0,0,5),(1,0,5)]),(1,[(1,0,5),(0,3,6)]),(1,[(0,1,2),(1,0,6)]),(16,[(0,1,3),(1,0,5)]),(1,[(0,1,2),(0,3,6)]),(1,[(0,1,2),(0,5,6)]),(16,[(0,1,3),(1,4,5)]),(21,[]),(12,[(0,1,3)]),(1,[(0,1,2),(0,2,5)]),(16,[(0,1,3),(0,1,4)]),(16,[(1,1,3),(0,0,5)]),(12,[(0,1,2)]),(16,[(1,1,3),(0,2,5)]),(16,[(1,1,3),(0,4,5)]),(1,[(0,1,3),(0,5,6)]),(10,[(1,1,4)]),(1,[(0,1,3),(0,1,5)]),(1,[(0,1,3),(0,2,3)]),(1,[(0,1,3),(0,2,5)]),(1,[(0,1,3),(0,3,5)]),(7,[(1,3,4)]),(16,[(1,2,3)]),(13,[(0,1,2)]),(15,[(0,1,3)]),(16,[(1,2,4)]),(1,[(0,1,5),(1,0,6)]),(16,[(0,3,4),(1,0,5)]),(1,[(0,1,5),(0,2,3)]),(1,[(0,1,5),(0,2,5)]),(16,[(1,3,4),(0,0,5)]),(16,[(1,3,4),(0,1,5)]),(16,[(1,3,4),(0,2,5)]),(16,[(0,1,2),(1,0,5)]),(1,[(0,2,3),(1,0,6)]),(10,[(1,0,3)]),(1,[(0,2,3),(0,1,6)]),(1,[(0,2,3),(0,5,6)]),(10,[(1,3,4)]),(1,[(0,2,3),(1,5,6)]),(16,[(0,1,2),(1,4,5)]),(1,[(0,2,3),(0,2,5)]),(16,[(0,1,2),(0,1,4)]),(1,[(0,2,3),(0,3,5)]),(1,[(0,2,3),(1,3,5)]),(16,[(1,1,2)]),(7,[(1,2,4)]),(1,[(0,2,5),(0,1,6)]),(1,[(0,2,5),(0,3,6)]),(1,[(0,2,5),(1,3,6)]),(16,[(0,1,4),(1,1,4)]),(1,[(0,2,5),(0,3,5)]),(1,[(0,2,5),(1,3,5)]),(7,[(0,3,4)]),(17,[]),(1,[(0,3,5),(1,0,6)]),(16,[(0,2,4),(1,0,5)]),(1,[(0,3,5),(0,2,6)]),(1,[(0,3,5),(1,3,5)]),(1,[(1,3,5),(0,0,6)]),(1,[(1,3,5),(0,1,6)]),(1,[(1,3,5),(0,2,6)]),(1,[(1,3,5),(0,4,6)]),(10,[(1,0,1),(0,2,5)]),(14,[(0,0,2)]),(7,[(0,1,2),(0,2,4)]),(12,[(1,0,3)]),(10,[(0,0,2)]),(10,[(0,0,4)]),(9,[(0,0,2)]),(10,[(1,0,1),(0,1,2)]),(10,[(0,1,2),(1,0,5)]),(10,[(1,0,1),(0,1,3)]),(16,[(1,0,1),(0,1,4),(0,2,5)]),(0,[(0,2,4),(0,4,5)]),(13,[(1,3,4)]),(22,[(1,1,4)]),(16,[(1,0,2),(0,1,5)]),(10,[(0,1,4)]),(16,[(1,0,4),(0,3,5)]),(16,[(0,2,3),(1,4,5)]),(16,[(0,2,3),(0,2,4)]),(16,[(0,1,2),(0,4,5)]),(16,[(0,0,4),(1,3,5)]),(10,[(1,0,1),(1,1,4)]),(1,[(0,1,5),(0,2,6)]),(1,[(0,1,5),(0,3,6)]),(16,[(0,3,4),(0,1,4)]),(16,[(1,1,4),(0,3,5)]),(3,[(0,1,3)]),(1,[(0,1,2),(1,0,6),(0,2,5)]),(16,[(0,1,3),(1,0,5),(0,1,4)]),(19,[(1,0,1)]),(1,[(0,1,2),(0,3,6),(0,2,5)]),(16,[(0,2,3),(0,1,2)]),(16,[(0,2,3),(1,4,5),(0,1,6)]),(10,[(1,1,4),(0,3,5)]),(10,[(1,1,4),(0,2,5)]),(1,[(0,1,3),(0,1,5),(0,2,3)]),(1,[(0,1,3),(0,1,5),(0,2,5)]),(1,[(0,1,3),(0,2,3),(1,0,7)]),(1,[(0,1,3),(0,2,3),(0,5,7)]),(1,[(0,1,3),(0,2,3),(0,2,5)]),(16,[(0,1,2),(1,3,5)]),(16,[(0,1,4),(1,3,5)]),(7,[(1,3,4),(0,2,5)]),(16,[(0,0,3),(1,1,5)]),(16,[(0,0,3),(1,0,3)]),(16,[(1,2,3),(0,1,5)]),(16,[(0,3,4),(1,2,5)]),(10,[(0,1,2),(1,0,3)]),(16,[(0,1,2),(1,2,4)]),(16,[(1,2,4),(0,0,5)]),(16,[(1,2,4),(0,3,5)]),(16,[(1,2,4),(0,1,5)]),(1,[(0,1,5),(0,2,3),(0,2,5)]),(16,[(0,3,4),(1,1,5)]),(1,[(0,2,3),(1,0,6),(0,5,6)]),(1,[(0,2,3),(1,0,6),(1,5,6)]),(22,[(1,0,2)]),(1,[(0,2,3),(1,0,6),(0,2,5)]),(16,[(0,1,2),(1,0,5),(0,1,4)]),(16,[(0,1,2),(1,0,5),(0,2,6)]),(15,[(1,0,2)]),(1,[(0,2,3),(1,0,6),(1,3,5)]),(6,[(0,0,2)]),(1,[(0,2,3),(0,5,6),(1,0,7)]),(1,[(0,2,3),(0,5,6),(1,1,7)]),(1,[(0,2,3),(0,5,6),(1,3,5)]),(1,[(0,2,3),(1,5,6),(0,2,5)]),(1,[(0,2,3),(0,2,5),(1,6,7)]),(1,[(0,2,3),(0,2,5),(1,3,7)]),(1,[(0,2,3),(0,2,5),(1,3,5)]),(1,[(0,2,3),(1,3,5),(0,1,7)]),(7,[(1,3,4),(0,1,5)]),(1,[(0,2,3),(1,3,5),(0,4,7)]),(16,[(1,1,4),(0,1,4)]),(16,[(0,2,4),(1,1,5)]),(1,[(0,2,5),(0,3,6),(1,3,6)]),(1,[(0,2,5),(1,3,5),(0,1,7)]),(1,[(0,2,5),(1,3,5),(0,4,7)]),(1,[(0,3,5),(1,0,6),(0,2,6)]),(1,[(0,3,5),(1,3,5),(0,1,7)]),(1,[(0,3,5),(1,3,5),(0,4,7)]),(1,[(1,3,5),(0,4,6),(0,1,7)]),(1,[(1,3,5),(0,4,6),(0,2,7)]),(12,[(1,0,3),(0,4,5)]),(10,[(0,0,2),(0,1,2)]),(16,[(1,0,1),(0,3,5)]),(13,[(1,3,4),(0,1,5)]),(13,[(1,3,4),(0,2,5)]),(7,[(1,2,4),(0,1,5)]),(7,[(1,2,4),(0,3,5)]),(10,[(1,0,3),(0,2,5)]),(10,[(1,0,3),(0,4,5)]),(10,[(1,0,1),(0,4,5)]),(12,[(0,0,4)]),(10,[(1,0,1),(1,1,4),(0,2,5)]),(10,[(1,0,1),(1,1,4),(0,2,6)]),(9,[(0,0,1)]),(1,[(0,1,5),(1,0,6),(0,2,5)]),(16,[(0,2,3),(0,1,2),(1,3,6)]),(16,[(0,1,4),(1,3,5),(0,2,6)]),(10,[(0,1,2),(0,2,4)]),(16,[(0,1,2),(0,4,5),(1,3,6)]),(16,[(0,1,2),(1,2,4),(0,3,6)]),(16,[(0,2,4),(1,3,5)]),(12,[(0,1,2),(1,0,5)]),(22,[(1,0,2),(1,1,2)]),(1,[(0,2,3),(1,0,6),(1,3,5),(0,1,8)]),(1,[(0,2,3),(1,0,6),(1,3,5),(0,4,8)]),(22,[(1,1,2)]),(1,[(0,2,3),(0,5,6),(1,3,5),(0,1,8)]),(1,[(0,2,3),(0,5,6),(1,3,5),(0,4,8)]),(1,[(0,2,3),(0,2,5),(1,3,5),(0,1,8)]),(1,[(0,2,3),(0,2,5),(1,3,5),(0,4,8)]),(1,[(0,2,3),(1,3,5),(0,4,7),(0,1,8)]),(1,[(0,2,3),(1,3,5),(0,4,7),(0,2,8)]),(10,[(0,1,2),(1,0,3),(0,2,6)]),(16,[(0,1,3),(1,4,5),(0,1,6)]),(16,[(0,2,3),(1,4,5),(0,2,6)]),(16,[(1,3,4),(0,0,5),(0,1,5)]),(16,[(1,3,4),(0,0,5),(0,2,5)]),(16,[(1,3,4),(0,1,5),(0,2,5)]),(12,[(0,1,2),(1,0,5),(0,2,6)])]
def b15_t : Tabs := (b15_C.map (mkCut false b15_Z),[(88,113),(98,113),(105,59),(98,79),(53,31),(53,79),(60,104)],[(105,87,113,88,79,98),(60,113,59,53,54,88),(105,54,104,53,47,98),(60,87,54,88,31,53),(100,59,113,53,47,88),(100,59,113,53,47,98),(53,104,59,100,47,88),(98,31,79,53,47,88),(53,79,47,88,31,98),(88,47,79,53,31,98),(53,104,113,100,47,88),(60,87,54,88,31,98),(53,104,54,105,47,88),(53,104,54,105,59,100),(105,31,79,53,47,88),(98,31,79,53,59,88),(53,104,54,105,113,100),(105,54,104,53,59,98),(53,104,31,98,47,88),(88,47,79,53,31,105),(88,54,87,60,31,98),(88,54,87,60,59,98),(60,79,54,88,31,98),(105,54,104,53,113,60),(88,47,79,53,59,98),(60,113,31,98,54,88),(53,104,54,105,31,98),(105,31,79,53,59,88),(105,54,104,53,79,98),(53,104,54,105,31,100),(105,54,104,53,47,100),(60,79,54,105,47,88),(60,79,47,88,31,105),(105,31,79,60,47,88),(105,54,104,53,47,88),(53,104,54,105,47,60),(60,79,104,88,31,98),(53,79,47,88,87,98),(53,79,54,88,31,98)],([(0,1),(0,2),(0,4),(0,8),(0,16),(0,32),(0,64),(60,0),(0,51),(0,44),(34,0),(0,39),(8,0),(0,57),(13,0),(0,6),(0,29),(6,0),(0,9),(0,58),(4,0),(0,13),(16,0)],0x1000000f0a00000000000000000000000000000000000000000000000006020601cff000000f0a000000000000000000000000000000000000000000000000301030000000f0a0000000000000000000000000000000000000000000000fc3c7efcff000000f0000000000000000000000000000000000000000000000006000600ff000000b0a000000000000000000000000000000000000000000000000301030000003c080000000000000000000000000000000000000000000000601cfefce1000000f0a00000000000000000000000000000000000000000000000c040c03f000000d0a0000000000000000000000000000000000000000000000003010000001e14000000000000000000000000000000000000000000000000fe1cbefcff000000f0000000000000000000000000000000000000000000000000020003000000f00000000000000000000000000000000000000000000000007ffcfe84af000000f0a0000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000fffcf0f4ff000000f0a000000000000000000000000000000000000000000000fff87afcff000000f0a00000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000f5cfefcff00000000000000000000000000000000000000000000000000000000fcfefc0f000000f0a000000000000000000000000000000000000000000000010000fcff000000f0a00000000000000000000000000000000000000000000003000200ff00000050a000000000000000000000000000000000000000000000003010300f000000f0a000000000000000000000000000000000000000000000000c040c03000000302000000000000000000000000000000000000000000000000402040100000010a0000000000000))
theorem b15_W : TabsP false b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := [0,1,261,2,262,263,3,4,264,5,6,7,300]
def b15_P : List Nat := [273,11,266,274,9,30,47,10,68,269,46,277,275,40,53,267,270,132,265,76,48,34,14,268,54,271,49,32,283,23,36,50,134,38,44,92,27,67,18,278,41,289,101,43,28,66,94,276,52,96,284,149,104,102,138,272,51,183,13,15,100,111,287,59,140,109,180,90,156,19,72,254,79,160,190,256,77,119,174,63,60,58,143,148,37,133,31,56,151,279,164,123,125,17,122,42,139,288,106,33,257,130,75,81,95,161,280,203,146,99,131,55,39,145,82,21,35,8,108,142,258,286,281,93,25,204,226,227,166,296,110,85,182,189,103,124,179,153,80,83,61,115,147,87,98,45,194,181,213,107,88,89,129,259,231,294,295,178,282,173,188,144,86,163,290,113,205,62,20,299,233,236,292,219,293,224,285,152,184,234,135,57,97,74,84,193,197,201,116,117,212,91,121,127,26,237,215,216,220,221,225,297,157,230,167,168,175,150,192,239,242,243,244,255,159,291,171,172,105,199,200,202,207,208,209,211,64,65,69,70,71,73,78,114,118,120,128,12,16,22,24,29,247,298,260,248,249,250,251,252,253,217,218,222,223,228,229,232,235,238,240,241,245,246,136,137,141,154,155,158,162,165,169,170,176,177,185,186,187,191,195,196,198,206,210,214,112,126]
noncomputable def b15_D11 : List StD := ([
([c5,c8,c7,b0,a0,c0,c6],0x10500500500050001ee01ee01ee01ee01ee00500001ee)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D10 : List StD := ([
([c5,c8,c9,b0,a0,c0,c6],0x10500500500000050505050500500005),
([e3,c8,c7,b0,a0,c0,c6],0x10502050050005020050505050500020005),
([c5,c7,d0,b0,a0,c0,c6],0x10500500500000000000050000),
([m7,c5,c8,c7,b0,a0,c0,c6],0x107b02020000002003de0183de020000020001800502000180),
([j2,c5,c8,c7,b0,a0,c0,c6],0x101be020200020002003df03df020000000000502000180),
([k7,c5,c8,c7,b0,a0,c0,c6],0x101ec02020000002002d902d902d90000020002d90050000180),
([e3,c5,c8,c7,b0,a0,c0,c6],0x1050202000005020050502000050200050002000180),
([k0,c5,c8,c7,b0,a0,c0,c6],0x101fd02020000002003e903e9020000000000502000180),
([c5,c8,d7,c7,b0,a0,c0,c6],0x105d005d0000000005020003ea0183ea01800018005d00002f0),
([c5,c8,d4,c7,b0,a0,c0,c6],0x103c0202003c0200000603c006001cc01cc01cc01cc01cc01802023c02020202f26018),
([c5,c8,c9,c7,b0,a0,c0,c6],0x10500500500050000020005050180180501800500002f018),
([c5,c8,e4,c7,b0,a0,c0,c6],0x102e002e002e00000002e020001ed0181ed0180180018002e00002f018),
([c5,c8,c7,k6,b0,a0,c0,c6],0x107c020200000000000000000002f0002f000),
([c5,c8,c7,d3,b0,a0,c0,c6],0x104a0202000004a00004a020001ad01ad01ad01ad01ad01ad004a020202f001ad),
([c5,c8,c7,d8,b0,a0,c0,c6],0x10500500500002000500005050504f05050050002f005),
([c5,c8,c7,d2,b0,a0,c0,c6],0x101e001e000001e020001e00001e901e901e901e901e901e9001e0002f001e9),
([c5,c8,c7,b0,i3,a0,c0,c6],0x1018e020200000000000004f04f020000002f0002f02f),
([c5,c8,c7,b0,q4,a0,c0,c6],0x101af06060000000000000000000000000),
([c5,c8,c7,b0,e5,a0,c0,c6],0x105020203e000050203e0050203e005050505050502050202f23e020205),
([c5,c8,c7,b0,d6,a0,c0,c6],0x105c0202005c0005c020005c020001c801c801c801c801c801c802025c0202f20202021c8),
([c5,c8,c7,b0,a0,l0,c0,c6],0x103e02f02f020200002f0200002003e803e802f020002f0200202f020),
([c5,c8,c7,b0,a0,w8,c0,c6],0x103e0002020000020000000000000200000),
([c5,c8,c7,b0,a0,i6,c0,c6],0x103e0002020000000002004f04f002000000000),
([c5,c8,c7,b0,a0,d1,c0,c6],0x10500005020050000500005050505050500502f00005),
([c5,c8,c7,b0,a0,c0,c6,g4],0x1002f04d02f020202f00000000038b038b038b020000002f002f02f),
([c5,c8,c7,b0,a0,c0,c6,i9],0x10003f0060600000000001ee000000000000),
([c5,c8,c7,b0,a0,c0,c6,i5],0x1000590005900000000001ee04f04f04f000000000),
([c5,c8,c7,b0,a0,c0,c6,g7],0x100203e0020202003e02020606020602aa02aa02aa02064b0602020202020202)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D9 : List StD := ([
([c5,c8,c7,b0,f3,c0,c6],0x101aa001aa000000004f04f04f000002f002f02f),
([c5,c8,c7,b0,q5,c0,c6],0x101eb060600000000001800000000),
([c5,c8,c7,h9,a0,c0,c6],0x103e020201f01f020002003cb04b3cb0201f002f020202f020),
([c5,c8,c9,b0,a0,d1,c6],0x1000000000005050505050000005),
([c5,c8,c7,b0,a0,e9,c6],0x100606000000000000000000),
([c5,c8,c7,b0,a0,f4,c6],0x103e0202003e020606020601df01df01df01df01df020202020201df),
([c5,c8,c7,b0,g9,c0,c6],0x105b0606000000000000000000),
([c5,c8,c7,m6,a0,c0,c6],0x107d0606000000000000000000),
([C4,c8,c7,b0,a0,c0,c6],0x1029b02020002000000000000000),
([c5,c8,c7,i7,a0,c0,c6],0x103e0202003e020606020601ce01ce01ce01ce01ce020202020201ce),
([m0,c8,c7,b0,a0,c0,c6],0x103e02020000002004f04f0200000000),
([c5,c8,f7,b0,a0,c0,c6],0x103e0202003e020606020602b904b62b90204b606020202020202),
([C6,c8,c7,b0,a0,c0,c6],0x101de0202000000000000000000),
([p8,c8,c7,b0,a0,c0,c6],0x103e02020000002003dd0393dd0200000000),
([c5,B8,c7,b0,a0,c0,c6],0x107b020200001801802000000000000),
([c5,t7,c7,b0,a0,c0,c6],0x101be020200020180180200180180200000000),
([c8,c7,e8,b0,a0,c0,c6],0x1018f0018f00002f02f02f00000003cf0193cf019000),
([c8,c7,f9,b0,a0,c0,c6],0x106a006a01f01f01f02f02f02f02f01d9000001d901d901d901d900),
([c5,c7,j4,b0,a0,c0,c6],0x105d04b04b000018018018001801801800019019019000),
([c5,c7,j5,b0,a0,c0,c6],0x103c01b01b03903901b01801801cc01801801801cc01801cc0191b0191b01b03901901b),
([c5,c7,d5,b0,a0,c0,c6],0x1050050050000000500050050000),
([c5,c9,e0,b0,a0,c0,c6],0x10500500500180501801800000005000180),
([c5,c7,e0,b0,a0,c0,c6],0x10504b05039050390180501801801805018018018019390501939039019018),
([c5,d4,d0,b0,a0,c0,c6],0x103c01b01b003c01b0001cc00603c006001b01b3c01b01b01b01b6),
([c5,c9,d0,b0,a0,c0,c6],0x105005005000500000000050000),
([c5,c7,d9,b0,a0,c0,c6],0x102e002e002e0002e0001ed00001ed002e0000),
([c5,c7,i0,b0,a0,c0,c6],0x102e04b04b03903903901ed01801801801ed01801801801ed019390193901939039019018),
([e3,c7,d0,b0,a0,c0,c6],0x10501b050050005000050000001b000),
([c8,c7,b0,e6,a0,c0,c6],0x106e020202f02f02f00028f02f00000028f028f028f000),
([c5,c7,b0,g6,a0,c0,c6],0x104a06d06d01801801ad04f04f01ad6d01ad0180180180180180196d0196d06d019039018),
([c8,c7,b0,a0,g5,c0,c6],0x101bd02f02f029820202f01f01f02f01f00000029802980029802980),
([c5,d0,b0,a0,c0,c6,i9],0x10003f00603f000001ee0000000000),
([c5,c8,c7,d2,b0,a0,d1,c0],0x1001e0401e03b1e0301e01e03001e010303b30101e01e01e01e01e01e01e030303b0303b301e),
([c5,c8,c7,b0,d6,a0,d1,c0],0x1005c0005c00030005c000005c05c000005c0000300),
([c5,c8,d4,c7,d3,b0,c0,c6],0x1000068000001d80060060002a802a802a8002a800380020380060),
([c5,c8,c7,d3,b0,e5,c0,c6],0x104a03e00304a00404a050004a00004a04a004a0002b04a01a93e01a9202b01a92b04a),
([c5,c8,c9,c7,b0,a0,d1,c6],0x100001010000000100100505000500000000),
([t8,c5,c8,c9,b0,a0,c0,c6],0x107b002d070707000007b07b000070702d07007b07002d07007180),
([m7,c5,c8,c9,b0,a0,c0,c6],0x107b002d070707000007b07b000070702d0700180707b073e0707b01870),
([j2,c5,c8,c9,b0,a0,c0,c6],0x1000070702d03a002d0701be01be0001be00707070700701be02d00707180),
([k7,c5,c8,c9,b0,a0,c0,c6],0x1000070707000001ec01ec000070702d07001ec0701ec007070180),
([k0,c5,c8,c9,b0,a0,c0,c6],0x1000070707000001fd01fd0000070707070001fd02d07070180),
([c5,c8,d4,c7,b0,d6,c0,c6],0x100000000000000002b802b80002b8000200000),
([c5,c8,f2,c9,b0,a0,c0,c6],0x105d00030000000002d0005d05d000018005d007004870),
([c5,c8,d7,c9,b0,a0,c0,c6],0x105d0003000000005d02d005d05d05d000018005d00004870),
([c5,c8,j8,c7,b0,a0,c0,c6],0x102800000000000500003d803d80000180000002f0),
([c5,c8,d7,c7,d2,a0,c0,c6],0x10280019900199000000000003d903d90019d00000000790),
([c5,c8,f2,c7,b0,a0,c0,c6],0x105d00000005d0000020005d05d000018005d00002f0),
([c5,c8,m5,c7,b0,a0,c0,c6],0x10000000000005020002f802f80000180000002f0),
([e3,c8,d7,c7,b0,a0,c0,c6],0x105d01e80000005d00005d0000000000000000),
([c5,c8,l5,c7,b0,a0,c0,c6],0x10001e8000000000000000000180000002f0),
([c5,c8,e7,c9,b0,a0,c0,c6],0x103c00000000000007003c03c0003c018003c002d004870),
([c5,c8,d4,c9,b0,a0,c0,c6],0x103c000000000003c00703c03c03c00018018003c002d004870),
([c5,c8,j0,c9,b0,a0,c0,c6],0x1000010000000002d07002e02e000018002e00004870),
([c5,c8,e7,c7,b0,a0,c0,c6],0x103c00000003c000000003c03c0003c018003c002d000),
([c5,c8,d4,e4,b0,a0,c0,c6],0x1000000000000000202cb02cb0001800000000),
([c5,c8,l8,c7,b0,a0,c0,c6],0x10000300000000500002f902f90000180000002f0),
([e3,c8,d4,c7,b0,a0,c0,c6],0x103c020000003c0005e03c00003c03c0003c0390200200020),
([c5,c8,x2,c7,b0,a0,c0,c6],0x100001a000000000000000001800200000),
([c5,c8,k2,c7,b0,a0,c0,c6],0x1000000000000000000000180000000),
([c5,c8,c9,e4,b0,a0,c0,c6],0x10000100002e02d07000002e02e02e000180002e00048700),
([c5,c8,j0,c7,b0,a0,c0,c6],0x100001a00002e0000020002e02e000018002e00002f0),
([e3,c8,e4,c7,b0,a0,c0,c6],0x10000100002e00002e020002e02e0000390000000),
([c5,c8,v5,c7,b0,a0,c0,c6],0x100001a038038000000000000000180000002f0),
([c5,c8,D0,c7,b0,a0,c0,c6],0x10100000000000000000000180000002f0),
([c5,c8,f7,c7,b0,a0,c0,c6],0x10000000606020606050200060600060186002000200),
([c5,c8,c7,B9,b0,a0,c0,c6],0x102806302b0000000000000000018002f00002f00),
([c8,d7,c7,e8,b0,a0,c0,c6],0x1028000000000000000000000000000),
([c5,c8,c7,C0,b0,a0,c0,c6],0x100003000605000000000000000200000),
([c5,c8,c7,H1,b0,a0,c0,c6],0x10000307c02b000202b007c0007c00000002f07c002f07c00),
([c5,c8,c9,q6,b0,a0,c0,c6],0x10000307c02b04807c04804800007007c07c007048004807c0048000),
([e3,c8,c7,M9,b0,a0,c0,c6],0x1000000007c020007c0000000000000000),
([c5,c8,c9,k6,b0,a0,c0,c6],0x10000307c02b007c00000000000001804807c0048000),
([c5,c8,c7,C1,b0,a0,c0,c6],0x100001a0380380050200000000000002f0002f02f00),
([k7,c8,c7,k6,b0,a0,c0,c6],0x10000000000000000000000000000),
([e3,c8,c7,k6,b0,a0,c0,c6],0x1000000007c020007c0000000000000000),
([c8,e4,c7,f9,b0,a0,c0,c6],0x100001a00000000000006a001f0001d901d90000019),
([c5,d7,c7,j4,b0,a0,c0,c6],0x1028000000000000000000000000000),
([c5,d4,c7,j5,b0,a0,c0,c6],0x10000000000000001cc0603c003900001b00000191b),
([c5,c9,c7,e0,b0,a0,c0,c6],0x10500010000500018018018018050004b039000050029001801939),
([m7,c5,c7,d0,b0,a0,c0,c6],0x100000000000001b000000000000000),
([C3,c5,c7,d0,b0,a0,c0,c6],0x100000000000001b000000000000000),
([j2,c5,c7,d0,b0,a0,c0,c6],0x101be001b0001b00000001b0000000000501b0000),
([k7,c5,c7,d0,b0,a0,c0,c6],0x100000000000001b000001b00000500000),
([e3,c5,c7,d0,b0,a0,c0,c6],0x10501b01b0000050000501b0000501b0000001b0000),
([k0,c5,c7,d0,b0,a0,c0,c6],0x100000000000001b0000000000501b0000),
([c5,d7,c7,d0,b0,a0,c0,c6],0x101000000000000000000000000000),
([c5,d4,c7,d0,b0,a0,c0,c6],0x1000000000000000060500000000001b0),
([c5,e4,c7,i0,b0,a0,c0,c6],0x100001a0001ed00000000002e04b0390000000001939),
([c5,c9,c7,d0,b0,a0,c0,c6],0x10500010000500000000001b00000500000),
([c5,e4,c7,d0,b0,a0,c0,c6],0x100001a0001ed0000000000501b0000000000),
([c5,c7,v7,d0,b0,a0,c0,c6],0x101000000000000000000000000000),
([c5,c7,s3,d0,b0,a0,c0,c6],0x1000000000004b04b0000001cc0001cc0000000),
([c5,c7,d5,d0,b0,a0,c0,c6],0x10504b04b0100000001001b000050000500500000),
([c5,c7,d9,d0,b0,a0,c0,c6],0x100001a01a01d000000501b000000000000000),
([c5,c8,c7,d3,d8,a0,c0,c6],0x104a018804a02b000404a004a004a001d8004a04a001d800004a00000),
([c5,c8,c7,q8,b0,a0,c0,c6],0x104a000000000004a00004a04a000180004a0002f00),
([c5,c8,c7,d3,d2,a0,c0,c6],0x10404e303007e04e0407e00201c07e04e01d80028b028b028b028b028b04f28b000007900),
([c5,c8,c9,d3,b0,a0,c0,c6],0x104a02d04a0304a00404a000000004a04a004a018002b04a072d072d04872b072b04a),
([c5,c8,c7,h7,b0,a0,c0,c6],0x10404e0029d00005000000001cb01cb00018004e04e04e002f04e0),
([e3,c8,c7,d3,b0,a0,c0,c6],0x104a0204a004a00404a00004a00004a04a0003900000000),
([c5,c7,d0,d3,b0,a0,c0,c6],0x1001b0000068050001d0004b00000600038001b01b03800),
([c5,c8,c7,h9,b0,a0,c0,c6],0x103e0202000201f01f00038029020001f01f01f001f18002f0002f02f00),
([c5,c8,c7,C5,b0,a0,c0,c6],0x10402000000000000000000180000002f00),
([c5,c8,c7,d8,d2,a0,c0,c6],0x101e02c301e001e02c03002c01e01a01e02c01a02801e01e01e01e01e01e001e0007900),
([c5,c8,c7,t9,b0,a0,c0,c6],0x100003b0000020001e00001e01e000190001e00000),
([c5,c8,c9,d2,b0,a0,c0,c6],0x101e0401e0701e03001e032d0010030730101e01e01e04c01e01e0301e03070748307301e),
([e3,c8,c7,d2,b0,a0,c0,c6],0x101e034e01e001e0001e03200101e000301e01e039003900000000),
([c5,c8,c7,x3,b0,a0,c0,c6],0x102804e0000001f01f00000001f01f0001900000000),
([c5,c8,c7,m6,b0,a0,c0,c6],0x10280600000000000000000000000000),
([c5,c8,c7,i7,b0,a0,c0,c6],0x10280202018c03e0202803e02003802902060601ce04b61ce0204b604b06018c02018c020018c018c),
([c5,c7,d0,d8,b0,a0,c0,c6],0x105068001a05001a001b001a05000005000003805038003800),
([c5,c7,d0,d2,b0,a0,c0,c6],0x101001e001a0001e1a01b001a010001a01a010001a001a01e01a001a00),
([c5,c8,c7,b0,f3,a0,c0,c6],0x1002020052ee000000000004f04f02018000002f02f002f02f),
([c8,c7,d3,b0,e6,a0,c0,c6],0x1040200302b02b00000406e00000003800028f028f00028f0190),
([c5,c8,c7,b0,m8,a0,c0,c6],0x1018e03188018e02b002b20000029018e0029004f04f04f04f000002f0002f02f),
([c5,c8,c7,b0,w9,a0,c0,c6],0x10000050200000000004f04f0018000000000),
([c5,c8,c9,b0,i3,a0,c0,c6],0x1018e002d048018e048070707000004807018e018e0048000707048007048048),
([c5,c8,c7,d2,i3,a0,c0,c6],0x1028001b8000001b8000000004f04f0004f00007900079079),
([c5,c7,d0,b0,i3,a0,c0,c6],0x10001b0000000000000000000000000),
([c5,c7,d3,b0,g6,a0,c0,c6],0x10406d0040004f0001ad0404a000000001d801806d06d039006d01939039),
([c5,c8,c7,b0,q5,a0,c0,c6],0x10060606050000000000000018000000000),
([c5,c8,c7,b0,H4,a0,c0,c6],0x101af0600280020000001af001af00000000000000),
([c5,c8,c7,d3,q4,a0,c0,c6],0x10060000040000001d80004f04f0001d80600002000),
([c5,c8,c9,b0,l6,a0,c0,c6],0x101af0400701af070701af000000001af01af007000707070707070),
([c5,c8,c7,b0,y6,a0,c0,c6],0x1029c00400529c020000000000000000000000),
([c5,c8,c9,b0,q4,a0,c0,c6],0x101af060001af0070000000000000018007007000),
([c5,c8,c7,b0,e5,a0,d1,c6],0x10000020040404000000050500000000000),
([c5,c8,c7,b0,e5,d6,c0,c6],0x105c000005c03000005c00005c05c0000005c00000),
([c5,c8,c7,b0,u2,a0,c0,c6],0x100000003000005c00005c05c001900005c002f000),
([c5,c7,d0,b0,e5,a0,c0,c6],0x10500000000000500000500000050001b00),
([c5,c8,c9,b0,d6,a0,c0,c6],0x105c005c005c00300070000005c05c001800005c00487000),
([e3,c8,c7,b0,d6,a0,c0,c6],0x105c0205c005c003000005c00005c05c0039000000202020),
([c5,c8,c7,b0,v6,a0,c0,c6],0x10020020500302b0202b0000003ce03ce001900020202f02f0202f02f),
([c5,c8,c7,b0,g9,a0,c0,c6],0x10060602605001c000000000000000000000),
([c5,c8,c7,b0,p7,a0,c0,c6],0x104000205000000000004f04f00190000002f000),
([c5,c7,d0,b0,d6,a0,c0,c6],0x10000050000000000000000001b00000),
([c5,c8,c7,b0,a0,C2,c0,c6],0x1003e000020301a803e02001a803e0202b01a801a8018001a9002f02020202f020),
([c5,c8,c7,b0,a0,v3,c0,c6],0x100050002030303020000003cc03cc01800002f0202f0202f020),
([c5,c8,c9,b0,a0,l0,c0,c6],0x1004801a80000301a804802d0004800701a803e048007004802d002d04802d0),
([c5,c7,d0,b0,a0,l0,c0,c6],0x100000001a038001b0000000001b00001b001b000),
([c8,c7,b0,d6,a0,g5,c0,c6],0x1000000001bd0003003001f000000029802980001900),
([c5,c8,c7,b0,a0,N0,c0,c6],0x1003e00020203000003e053e0000000000200000),
([c5,c8,c9,b0,a0,q7,c0,c6],0x1002d038802d0388003007000000038803e02d000002d02d0000),
([c5,c8,c7,b0,a0,y7,c0,c6],0x10005000201a0000000000000000202f0000),
([c5,c8,c9,b0,a0,w8,c0,c6],0x10003e000030000000000000018002d070000),
([c5,c8,c7,b0,a0,C7,c0,c6],0x1003e000020000003e00004f04f0190000000000),
([c5,c8,c7,b0,a0,x4,c0,c6],0x10005000200000000004f04f0190000000000),
([c5,c8,c9,b0,a0,i6,c0,c6],0x100703e0000700000070004c03e07000007070000),
([c5,c7,d0,b0,a0,i6,c0,c6],0x100000000000000000001b000000000),
([c5,c8,c7,b0,a0,k4,c0,c6],0x104d05000020304d03b02b004d029002b04d04d04d00190004d04d02f002f02f),
([c5,c7,d0,b0,a0,d1,c0,c6],0x1050000501b010501000500010050001000500000),
([c5,c8,c7,b0,a0,e9,c0,c6],0x103f03f00603f0203a000003f03f00000000003f00000),
([c5,c8,c7,b0,a0,o5,c0,c6],0x105905900405902b200000290590290004f04f04f04f000000000),
([c5,c8,c7,b0,a0,f4,c0,c6],0x105f05f0002020405f03e020605f03e020401df05f1df05f004b04b00202002020),
([c5,c8,c7,b0,a0,c0,c6,M8],0x100002000000000000000000000000),
([c5,c8,c7,b0,a0,c0,c6,H2],0x1001f0020000000000001f01f01f0000000000),
([c5,c8,c7,b0,a0,c0,c6,y5],0x10050020000000000002d802d802d8000000020002d8),
([e3,c8,c7,b0,a0,c0,c6,v4],0x1004d002000000078004d02004d04d04d000000020004d),
([c5,c8,c7,b0,a0,c0,c6,v4],0x1004d0020000000004d0004d04d04d000000020004d),
([c5,c8,c9,b0,a0,c0,c6,g4],0x100484d0048000480304d02b0480000704d04d04d00700004d0480048048),
([j2,c8,c7,b0,a0,c0,c6,g4],0x1000020000002000290002f01f01f00000001f0001f),
([e3,c8,c7,b0,a0,c0,c6,g4],0x1004d0020000000004d02004d04d04d000000020004d),
([k0,c8,c7,b0,a0,c0,c6,g4],0x1000020000000000002f03cd03cd0000000200019),
([c5,c7,d0,b0,a0,c0,c6,g4],0x1000000001a038038000000000000000000),
([c5,c8,c7,d3,b0,c0,c6,g7],0x10020402018c2c018c2c00402c3e0020668058062c062c02ce02ce04b62ce04b604b60602020202020202),
([c5,c8,c7,b0,a0,c0,c6,H3],0x1000280001cf0000000000000000000000),
([c5,c8,c7,b0,a0,c0,c6,o0],0x1006006000601c01c0602600000606060006060028c0000),
([c5,c8,c9,b0,a0,c0,c6,g8],0x1003f03f02d000703a000000003f03f03f0003f0487003f003a00),
([c5,c8,c7,b0,a0,c0,c6,g8],0x100503f0200003a0003f003f0003f03f03f0003f0003f003a00),
([c5,c8,c9,b0,a0,c0,c6,i9],0x1003f03f000003a000000005000001807003f0000),
([e3,c8,c7,b0,a0,c0,c6,i9],0x1003f03f005e000000003f0005000000000000),
([c5,c8,c7,b0,a0,c0,c6,q9],0x10052802802002ae022802802801ef0000018c01ef01ef01ef001ef000018c0018c00),
([c5,c8,c7,b0,a0,c0,c6,C8],0x100590590200590590305902b000590029e0590590590029e0000590029e00),
([c5,c8,c9,b0,a0,c0,c6,i5],0x1007590590700590070707070000705904c04c000070070000),
([c5,c8,c7,d2,a0,c0,c6,i5],0x10002800019e00030300000004f04f004f00000000),
([c5,c7,d0,b0,a0,c0,c6,i5],0x10001000590000000000000000000000),
([c5,c8,c7,b0,a0,c0,c6,D1],0x1003e2005f0003e0405f03e03e005f00405f05f05f005f003e005f0000),
([c5,c8,c7,b0,d6,c0,c6,g7],0x1002000002040404020000038a038a038a000020020000),
([c5,c8,c9,b0,a0,c0,c6,g7],0x1003e000002d0405f02d02d0002d0405f05f03e001fc002d002d0000),
([c5,c7,d0,b0,a0,c0,c6,g7],0x1001b000001b006801b04b004b000606001b0001b001b0000),
([c5,c8,j8,d7,c7,b0,a0,c0,c6],0x100000000000000000000000000001800000000),
([c5,c8,f2,d7,c7,b0,a0,c0,c6],0x100000000000000000000000000001800000000),
([c5,c8,m5,d7,c7,b0,a0,c0,c6],0x100000000000000000000000000001800000000),
([c5,c8,j8,d4,c7,b0,a0,c0,c6],0x100000000000000000000000000001800000000),
([c5,c8,d7,d4,c7,b0,a0,c0,c6],0x10000000000000000000000000001801800000000),
([c5,c8,e7,d4,c7,b0,a0,c0,c6],0x100000000000000000000000000001800000000),
([c5,c8,l8,d4,c7,b0,a0,c0,c6],0x100000000000000000000000000001800000000),
([t8,c5,c8,c9,c7,b0,a0,c0,c6],0x10000000000000000000003900000000000000180),
([m7,c5,c8,c9,c7,b0,a0,c0,c6],0x10000000000000000000001800000000000000180),
([j2,c5,c8,c9,c7,b0,a0,c0,c6],0x10000002d0002d003a002d000000002939029000070000000701f290180),
([k7,c5,c8,c9,c7,b0,a0,c0,c6],0x1000000000000000000000390000002f0000007000),
([k0,c5,c8,c9,c7,b0,a0,c0,c6],0x10000000000000000000003900000700000007000),
([N1,c5,c8,e4,c7,b0,a0,c0,c6],0x10000000000000000000003900000000000000180),
([m7,c5,c8,e4,c7,b0,a0,c0,c6],0x10000000000000000000001800000000000000180),
([j2,c5,c8,e4,c7,b0,a0,c0,c6],0x1000000000000000000000390000002f00000001f0180),
([k7,c5,c8,e4,c7,b0,a0,c0,c6],0x1000000000000000000000390000002f000000000),
([e3,c5,c8,e4,c7,b0,a0,c0,c6],0x1000000000000000000000390000002f000000000),
([k0,c5,c8,e4,c7,b0,a0,c0,c6],0x1000000000000000000000390000002f000000000),
([c5,c8,f2,c9,c7,b0,a0,c0,c6],0x1000000005d000000000000000000001800000000),
([c5,c8,d7,c9,c7,b0,a0,c0,c6],0x10000000000000000000005d0000001801800000000),
([c5,c8,m5,e4,c7,b0,a0,c0,c6],0x100000000000000000000000000001800000000),
([c5,c8,d7,e4,c7,b0,a0,c0,c6],0x10000000000000000000000000001801800000000),
([c5,c8,e7,c9,c7,b0,a0,c0,c6],0x1000000003c000000000000000000001800000000),
([c5,c8,d4,c9,c7,b0,a0,c0,c6],0x1000000000000020000500003c0000001801800000000),
([c5,c8,j0,c9,c7,b0,a0,c0,c6],0x1000000002e000000000000000000001800000000),
([c5,c8,l8,e4,c7,b0,a0,c0,c6],0x100000000000000000000000000001800000000),
([c5,c8,d4,e4,c7,b0,a0,c0,c6],0x100000000000000000000020000001801800000000),
([c5,c8,j0,e4,c7,b0,a0,c0,c6],0x100000000000000000000000000001800000000),
([c5,c8,c9,e4,c7,b0,a0,c0,c6],0x100000000000050000000002e0000001801800000000),
([c5,c8,c9,c7,q6,b0,a0,c0,c6],0x1000000000029000005000000000000019007c000000),
([c5,c8,e4,c7,f9,b0,a0,c0,c6],0x100000000000000000000000000001900000000),
([c5,c8,j8,c7,d3,b0,a0,c0,c6],0x1002c0000000000000040000003bb00000000000000),
([c5,c8,d7,c7,d3,b0,a0,c0,c6],0x1002c000000000000000000000000180000000000),
([c5,c8,d4,c7,d3,b0,a0,c0,c6],0x1002000000000000006000000600001800000200000),
([c5,c8,c9,c7,d3,b0,a0,c0,c6],0x10058000000500004a00000000004a0000180000002d0072b00),
([c5,c8,e4,c7,d3,b0,a0,c0,c6],0x100680000000000000000200002ef0000180000000000),
([c5,c8,c7,k6,d3,b0,a0,c0,c6],0x100202b000000003802b000002b000000000180000000000),
([c5,c8,c7,q8,d3,b0,a0,c0,c6],0x1002c0000004a0004000000000004a00000000000000),
([c5,c8,c7,h7,d3,b0,a0,c0,c6],0x1002c000004000004a00000000001cb00000000000000),
([c5,c8,f2,c7,d8,b0,a0,c0,c6],0x1000005d00000000000280000005d00000000000000),
([c5,c8,d7,c7,d8,b0,a0,c0,c6],0x1000000000000000000005d0000000000000000),
([c5,c8,d4,c7,d8,b0,a0,c0,c6],0x1000003c000000000001c00006003c00000000000000),
([c5,c8,e4,c7,d8,b0,a0,c0,c6],0x100001a02e000000000000000002e00000000000000),
([c5,c8,m5,c7,d2,b0,a0,c0,c6],0x103000000000003000001e04e00002fd02fd00001a019d003000000),
([c5,c8,d7,c7,d2,b0,a0,c0,c6],0x103000000000003000000000000000000000000),
([c5,c8,d4,c7,d2,b0,a0,c0,c6],0x100000000000000001c01e0006002af02af00002af019d00000000),
([c5,c8,c9,c7,d2,b0,a0,c0,c6],0x10100001e0001e000101e030730101a3a004e001001e01e0000101001e00007300),
([c5,c8,e4,c7,d2,b0,a0,c0,c6],0x10100001a000000010001a001e1a04e301a0002a902a900001a01a001000001a0),
([c5,c8,c7,k6,d8,b0,a0,c0,c6],0x1000000000003807c000007c0000000000000000000),
([c5,c8,c7,k6,d2,b0,a0,c0,c6],0x10300000000001a030300003000000000000000790000),
([c5,c8,c7,q8,d8,b0,a0,c0,c6],0x1000004a00000028000000000004a00000000000000),
([c5,c8,c7,d3,d8,b0,a0,c0,c6],0x1002c000002b000028050004a00000004f00000000000000),
([c5,c8,c7,t9,d8,b0,a0,c0,c6],0x1000001e002b00000018800001e000001e01e0000038001e000000),
([c5,c8,c7,h7,d2,b0,a0,c0,c6],0x10302c0303000004e0001e000003000002fe02fe000019d0003000000),
([c5,c8,c7,d3,d2,b0,a0,c0,c6],0x10302c030000002002801e0002003000004f04f000019d000000000),
([c5,c8,c7,t9,d2,b0,a0,c0,c6],0x101e000300001e000004e00001e000001e01e000019d01a001e000000),
([c5,c8,c7,d8,d2,b0,a0,c0,c6],0x101e000000050188003004e001e001e000004f04f000019d01a00000000),
([c5,c8,c7,d3,b0,e6,a0,c0,c6],0x100202b0302b000002006e000002b0380380001f01f000019038000002000),
([c5,c8,c7,d8,b0,m9,a0,c0,c6],0x100002b002b0000000188000018e00380001f01f00001903800000000),
([c5,c8,d4,c7,b0,i3,a0,c0,c6],0x10000000000000000018e000000000003900000000),
([c5,c8,c9,c7,b0,i3,a0,c0,c6],0x10000018e00000000000000000000000390000004800),
([c5,c8,e4,c7,b0,i3,a0,c0,c6],0x10000029000000000000000000000003900000000),
([c5,c8,c7,d2,b0,a0V,a0,c0,c6],0x1030000303000000000003001a0001f01f000001a00000000),
([c5,c8,c7,d3,b0,v0,a0,c0,c6],0x1006000000000000000000000000018000000000),
([c5,c8,c7,d8,b0,a0T,a0,c0,c6],0x1000028000280000280000000000000000000000000),
([c5,c8,c9,c7,b0,l6,a0,c0,c6],0x101000100000000005000000000000003900000000),
([c5,c8,e4,c7,b0,a0S,a0,c0,c6],0x100000001a0000000000000000000003900000001f0),
([c5,c8,c7,d2,b0,y8,a0,c0,c6],0x101000010001a000000001a010000000000000000000),
([c5,c8,d7,c7,b0,e5,a0,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,e7,c7,b0,e5,a0,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,d4,c7,b0,e5,a0,c0,c6],0x100000000000000000003c00000000000000000),
([c5,c8,e4,c7,b0,e5,a0,c0,c6],0x100000000000000000003e00000000000000000),
([c5,c8,c7,k6,b0,e5,a0,c0,c6],0x10000000002b0000002b000000000000000000000),
([c5,c8,c7,q8,b0,e5,a0,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,c7,d3,b0,e5,a0,c0,c6],0x10402003e0003000005004a000000004a000000000200000),
([c5,c8,c7,d2,b0,e5,a0,c0,c6],0x1040300400001e030000303e30001e000001e01e0019d000001e000000),
([c5,c8,d7,c7,b0,d6,a0,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,l8,c7,b0,d6,a0,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,d4,c7,b0,d6,a0,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,c9,c7,b0,d6,a0,c0,c6],0x10000000000005c000000000000000000000000),
([c5,c8,e4,c7,b0,d6,a0,c0,c6],0x10000000000000000002000000000000000000),
([c5,c8,c7,k6,b0,d6,a0,c0,c6],0x10000000000000003000000000000000000000),
([c5,c8,c7,h7,b0,d6,a0,c0,c6],0x100400000000005c00000000004c800000000000000),
([c5,c8,c7,d3,b0,d6,a0,c0,c6],0x10020000030000000000000004bf000000000200000),
([c5,c8,c7,d8,b0,d6,a0,c0,c6],0x100400000305c000000000000005c00000000000000),
([c5,c8,c7,d2,b0,d6,a0,c0,c6],0x1030403003000303000023000030030003dc03dc0019d0000030030000),
([c5,c8,c7,b0,i3,e5,a0,c0,c6],0x10000000018e000001a9000000000018e000000020000200),
([c5,c8,c7,b0,i3,d6,a0,c0,c6],0x103000018e000300000000000000029d000000020000200),
([c5,c8,c7,b0,q4,e5,a0,c0,c6],0x10000400040000000000000001af000000000002000),
([c5,c8,c7,b0,u2,e5,a0,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,c7,b0,q4,d6,a0,c0,c6],0x10000000000000000000000000000000002000),
([c5,c8,c7,b0,u2,d6,a0,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,c7,b0,e5,d6,a0,c0,c6],0x100000000005c00000000000000000000000000),
([c5,c8,d7,c7,b0,a0,l0,c0,c6],0x10002b00000000000000000000000004b00000000),
([c5,c8,c9,c7,b0,a0,l0,c0,c6],0x10003e0000002900000000000000000004b002d00002d00),
([c5,c8,e4,c7,b0,a0,l0,c0,c6],0x10000000003800000000000000000004b00000000),
([c5,c8,c7,d8,b0,a0,l0,c0,c6],0x100301a8000000000000001a8000001f01f000003800000000),
([c5,c8,c7,d2,b0,a0,l0,c0,c6],0x103030300000000000000301a00001f01f000001a0000079000),
([c5,c8,c7,b0,d6,a0,g5,c0,c6],0x100000000000003000000000000000000002000),
([c5,c8,c9,c7,b0,a0,q7,c0,c6],0x10000000000006050000000000000004b00000000),
([c5,c8,e4,c7,b0,a0,N2,c0,c6],0x100000000000000000000000000004b00000000),
([c5,c8,c7,d8,b0,a0,w8,c0,c6],0x100000002c00000000000000000000000000000),
([c5,c8,c7,d2,b0,a0,w8,c0,c6],0x10301a03000002c004e000000030000000000000000000),
([c5,c8,c7,b0,d6,a0,N3,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,c7,d8,b0,a0,a0U,c0,c6],0x1003000002c03da05002b000000000003da00000000000018800),
([c5,c8,c9,c7,b0,a0,i6,c0,c6],0x100000000000000000000000000003900000000),
([c5,c8,e4,c7,b0,a0,i6,c0,c6],0x100000000000000000000000000003900000001f0),
([c5,c8,c7,d2,b0,a0,C9,c0,c6],0x10304e030300002c04e04e00004e0003000003db03db04e0000004e04e00000),
([c5,c8,c7,b0,d6,a0,a0W,c0,c6],0x10000000000000000000000000000000001f000),
([m7,c5,c8,c7,b0,a0,d1,c0,c6],0x100000003b000007b000000000003b00000003b0003b000),
([j2,c5,c8,c7,b0,a0,d1,c0,c6],0x100000003b000000000000000002f003b000001f00000),
([k7,c5,c8,c7,b0,a0,d1,c0,c6],0x100000003b0003b000000000000000000000003b000),
([H5,c5,c8,c7,b0,a0,d1,c0,c6],0x100000003b00000000000000000003b00000003b000),
([k0,c5,c8,c7,b0,a0,d1,c0,c6],0x100000003b000000000000000002f003b000002f003b000),
([c5,c8,d7,c7,b0,a0,d1,c0,c6],0x10000001e8028000005d00002805d0280280005d05d05d0001028005d00000280),
([c5,c8,d4,c7,b0,a0,d1,c0,c6],0x10000000000003c000003c06002800000000003c000000),
([c5,c8,j0,c7,b0,a0,d1,c0,c6],0x1000000010038000000000003b00002e000000000000),
([c5,c8,e4,c7,b0,a0,d1,c0,c6],0x100000001000000000002e003b0000000000000000),
([c5,c8,c7,k6,b0,a0,d1,c0,c6],0x100000003000000002800000000000000000069000),
([c5,c8,c7,d3,b0,a0,d1,c0,c6],0x100004040240404a000404a0400004a00002804a04a04a00040004a003b0069400),
([c5,c8,c7,t9,b0,a0,d1,c0,c6],0x100000001e003b1980000000000000001e000000000000),
([c5,c8,c7,d2,b0,a0,d1,c0,c6],0x101e00040404e302801e02804001e01e040010101a0028001e01e01e000010301e00028000),
([c5,c8,c7,b0,i3,a0,d1,c0,c6],0x10000300206906918e06906902800000018e0000018e018e018e000003b03b03b069003b069069),
([c5,c8,c7,b0,q4,a0,d1,c0,c6],0x1000000001af0003b0000001af00000000000003b000000),
([c5,c8,c7,b0,u2,a0,d1,c0,c6],0x1000000000003002b003b0000000005c000000000000),
([c5,c8,c7,b0,d6,a0,d1,c0,c6],0x100000020005c003001bf00400000005c001c8000000000000),
([c5,c8,c7,b0,a0,l0,d1,c0,c6],0x10000000002003000000000000000000000006900),
([c5,c8,c7,b0,a0,w8,d1,c0,c6],0x1000000000200300040000000000000000000000),
([c5,c8,c7,b0,a0,i6,d1,c0,c6],0x1000000000003b0000000000000000000000000),
([c5,c8,c7,b0,a0,d1,c0,D2,c6],0x1000000000003069003b00000000050000000000000),
([c5,c8,c7,b0,a0,d1,c0,D3,c6],0x10003f000000003a0280000003f000005000000003f00000),
([c5,c8,c7,b0,a0,d1,c0,D4,c6],0x10590059000030404040280019801983b000101038000590590590590001006903b03b0000),
([c5,c8,c7,b0,a0,d1,c0,D5,c6],0x1050000000000402800404000000005005f00000000000),
([c5,c8,d7,c7,b0,a0,c0,c6,g4],0x1002b000000000000000000000000001900000000),
([c5,c8,d4,c7,b0,a0,c0,c6,g4],0x100000000003800000000000000000019000200000),
([c5,c8,c9,c7,b0,a0,c0,c6,g4],0x1004d00000000000000000000000000190004d002904800),
([c5,c8,e4,c7,b0,a0,c0,c6,g4],0x100000000000000000000000000001900000000),
([c5,c8,c7,d3,b0,a0,c0,c6,g4],0x1002b0020202b000000000038002b0380001ad01f01f00019038000002000),
([c5,c8,c7,d8,b0,a0,c0,c6,g4],0x1004d002b00000000000038004d00004f01f01f00003800000000),
([c5,c8,c7,d2,b0,a0,c0,c6,g4],0x100303030000000000001a00300001e901f01f00001a00000000),
([c5,c8,c7,b0,e5,a0,c0,c6,g4],0x1000000000000002b00000000500000000000000),
([c5,c8,c7,b0,d6,a0,c0,c6,g4],0x100000000000000000000001c800000000000000),
([c5,c8,c7,b0,a0,d1,c0,c6,g4],0x10000000000028030000000000500000000000000),
([c5,c8,c9,c7,b0,a0,c0,c6,g8],0x1000000000005003f00000000000000000000000),
([c5,c8,c7,d3,b0,a0,c0,c6,i9],0x10000060001c000000000000001ad0000018000000000),
([c5,c8,c7,d8,b0,a0,c0,c6,i9],0x1000000001a000000000000004f00000000000000),
([c5,c8,c7,d2,b0,a0,c0,c6,i9],0x1003a03a01c000001a01c000000003a00001e900000000000000),
([c5,c8,c7,b0,e5,a0,c0,c6,i9],0x100000000000000000000005000000020000000),
([c5,c8,c7,b0,d6,a0,c0,c6,i9],0x100000000000000000000001c8000000020000000),
([c5,c8,c7,b0,a0,d1,c0,c6,i9],0x1003f0000000002803a0000003f000050000000003f00000),
([c5,c8,c7,d3,b0,a0,c0,c6,q9],0x10040024040402404040004018a00000406804001ef01ef01ef001ef040680004018c02ae0400),
([c5,c8,c7,d8,b0,a0,c0,c6,C8],0x10000000590305902b002b002b000059000280590590590005901a0005900029e00),
([c5,c8,d4,c7,b0,a0,c0,c6,i5],0x10000000000000000005900000000003900000000),
([c5,c8,c9,c7,b0,a0,c0,c6,i5],0x10059000000000000000000000000003900000000),
([c5,c8,e4,c7,b0,a0,c0,c6,i5],0x10029000000000000000000000000003900000001f0),
([c5,c8,c7,b0,e5,a0,c0,c6,i5],0x100590000000000001a9000000005005900000001a900000),
([c5,c8,c7,b0,d6,a0,c0,c6,i5],0x100303000000590000001bf00000001c80029d00000001bf001f000),
([c5,c8,c7,b0,a0,d1,c0,c6,i5],0x1005900000403002ae0028003b00100590000590590590590001069003b00000),
([c5,c8,d7,c7,b0,a0,c0,c6,g7],0x1004000000002c00000000000000600004b0001e800000),
([c5,c8,c9,c7,b0,a0,c0,c6,g7],0x1003e0000029000580006006020002018c0000600004b0002d00000),
([c5,c8,e4,c7,b0,a0,c0,c6,g7],0x100000003800068000000000018c000000004b00000000),
([c5,c8,c7,d8,b0,a0,c0,c6,g7],0x1003e00040018802c05f02c018800000188005f00005f05f05f00006801880018800000),
([c5,c8,c7,d2,b0,a0,c0,c6,g7],0x100404004004e002c02c00002c004e004000038903890389000004e004e00000),
([c5,c8,c7,b0,a0,d1,c0,c6,g7],0x10000000000028040018c04000000050002aa00000000000),
([c5,c8,c7,b0,a0,c0,c6,i5,g7],0x1000040400000018c000018c000000002aa001bc000000018c0000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D8 : List StD := ([
([e3,c7,d5,b0,a0,c6],0x102a00002a000005002a000),
([c5,d0,b0,a0,e9,c6],0x100606000000000000),
([c5,d0,b0,g9,c0,c6],0x105b0605b000000000000),
([c5,c8,c9,d2,b0,a0,d1],0x1040491e0301e0300105a04930101e01e01e01e01e030304903049301e),
([c5,c7,d9,d2,b0,a0,c0],0x1018d01a01d018d1a01ca00101d01a01a0101d001a02a9018d01a001a01a0),
([c5,c8,c7,b0,e5,d6,d1],0x10000300000005c0000000000),
([c5,c8,c9,b0,d6,a0,d1],0x100500300000005c0000000000),
([e3,c5,c7,d5,b0,a0,c6],0x102a0001db2bf02a0002a005002a000002a0000),
([e3,c7,d5,d0,b0,a0,c6],0x102a0000001000000005000000),
([c5,c7,d5,d8,b0,a0,c6],0x106801a001a02a00100000000503803800380380),
([c5,c8,c7,d3,b0,f4,c6],0x104019f2c019f2c0402c3e00668058062c062c01fe01fe01fe01fe01fe020202020201fe),
([c5,c8,f7,d3,b0,c0,c6],0x10402c1dc0040006006003be03be04b00020202020202),
([c5,d4,d0,d3,b0,c0,c6],0x10000680001d001d800600600038001b038006),
([c5,c8,c9,b0,f3,c0,c6],0x101aa001aa0707070000704c04c000070704807048048),
([c5,c8,c7,d2,f3,c0,c6],0x1028001f8001f80000004f04f004f0000790079079),
([c5,c7,d0,b0,f3,c0,c6],0x10001aa000000000000000000),
([c5,c8,c9,b0,w2,c0,c6],0x101eb0401eb0701eb0000004c04c0000707070070),
([c5,c8,c9,b0,q5,c0,c6],0x101eb001eb070000000001800180070000),
([c5,c8,c9,h9,a0,c0,c6],0x10000301dd02d00006f01dd03e006f004802d02d04802d0),
([c5,c7,d0,h9,a0,c0,c6],0x100001a03801b00000001b00001b01b000),
([c5,c8,c9,b0,a0,k4,c6],0x105000304902b00004904d04d00490004d0480048048),
([c5,c7,d5,b0,a0,d1,c6],0x10002a010107f010106b01000010500001ba01fa0),
([c5,c9,e0,b0,a0,d1,c6],0x1000010100000001810010000000),
([c5,c9,d0,b0,a0,d1,c6],0x10000101000000010010000000),
([c5,c8,c7,b0,a0,k1,c6],0x100001c01c06000006060006002890000),
([c5,c8,c9,b0,a0,e9,c6],0x103f0003a0000000000018000000),
([s5,c8,c7,b0,a0,e9,c6],0x103a02890000000000000000000),
([e3,c8,c7,b0,a0,e9,c6],0x103f05e0000003f0000000000000),
([c5,c8,c9,b0,a0,o5,c6],0x1059002b07070700700704c04c000000000),
([c5,c8,c7,b0,d6,f4,c6],0x1000040404000002ff02ff0000020000),
([c5,c8,j7,b0,a0,f4,c6],0x10000403e02d0002d0402ad03e001fc0002d0000),
([c5,c8,c9,b0,a0,f4,c6],0x105000403e02d002d02d0405f05f001fc0002d0000),
([c5,c8,f7,b0,d6,c0,c6],0x10000400000003ca03ca0000020000),
([c5,c8,c9,b0,f5,c0,c6],0x105b0003a00000005b05b0005b005b003a00),
([c5,c8,c9,b0,g9,c0,c6],0x105b0003a0000000000018005b0000),
([c5,c8,c7,b0,f5,c0,c6],0x105b0003a00005b0005b05b0005b005b003a00),
([e3,c8,c7,b0,g9,c0,c6],0x105b05e0000005b0000000000000),
([c5,c8,c9,g0,a0,c0,c6],0x107d000300000007d07d000007d00300),
([c5,c8,c9,m6,a0,c0,c6],0x107d00030000000000018007d0000),
([z5,c8,c9,b0,a0,c0,c6],0x1029b02d007002d000004c04c000070707070707),
([C4,c8,c9,b0,a0,c0,c6],0x1029b02d007002d0000000001800700007),
([c5,c8,c9,i7,a0,c0,c6],0x10000307a02d00002807a07a001fc0002d0000),
([m0,c8,c9,b0,a0,c0,c6],0x10000700000004c04c0000070000),
([c5,c8,j7,b0,a0,c0,c6],0x100004000002d0028d03e000002d0000),
([j1,c8,c9,b0,a0,c0,c6],0x10000700000001de01de0000070000),
([C6,c8,c9,b0,a0,c0,c6],0x10000700000000000180070000),
([p8,c8,c9,b0,a0,c0,c6],0x1000070707000002ac03e0000070000),
([c5,c8,c7,E3,a0,c0,c6],0x1000001bb0000006060006004a80000),
([e3,c8,c7,m6,a0,c0,c6],0x107d05e0000007d0000000000000),
([c5,c8,c7,g0,a0,c0,c6],0x107d00000007d0007d07d000007d0000),
([c5,c8,c7,I8,a0,c0,c6],0x1000000007a002807a07a007a0007a0000),
([c5,c8,y0,b0,a0,c0,c6],0x100004000028d00028d028d0000028d0000),
([c5,Q5,c9,b0,a0,c0,c6],0x107b0007000000007b000180070000),
([c5,B8,c9,b0,a0,c0,c6],0x107b0007000000007b000180070000),
([c5,a0X,c7,b0,a0,c0,c6],0x107b04b0000007b0000000000000),
([c5,N4,c7,b0,a0,c0,c6],0x1000000000000000000000),
([c5,t7,c9,b0,a0,c0,c6],0x1000070702d03a002d07001be000180070707070),
([c5,D6,c7,b0,a0,c0,c6],0x1000000499001be0000000000000),
([c5,H6,c7,b0,a0,c0,c6],0x100000049a000000000000000),
([c8,c7,u3,b0,a0,c0,c6],0x1018f040030002b002b02b0018f00029018f018f000190),
([c8,c9,k3,b0,a0,c0,c6],0x1018f0003000018f004800000018f018f0000),
([c8,c7,O6,b0,a0,c0,c6],0x1018f00000002f000018f000000000),
([c8,c7,e8,d2,a0,c0,c6],0x10280019a0019a00079000000003af03af0049e00),
([c8,c9,e8,b0,a0,c0,c6],0x1018f0003000018f0000000018f018f0000),
([c8,c7,z8,b0,a0,c0,c6],0x1000030000001f006a0002906a06a0000),
([c8,c9,n4,b0,a0,c0,c6],0x10000300006a000000006a06a0000),
([c8,c7,v8,b0,a0,c0,c6],0x10000300002f00006a00006a06a0000),
([c8,c9,f9,b0,a0,c0,c6],0x10000300006a000000006a06a0000),
([c5,c7,I2,b0,a0,c0,c6],0x100003000000005d000005d0000),
([c5,c9,t0,b0,a0,c0,c6],0x10000300005d000000018005d0000),
([c5,c9,j4,b0,a0,c0,c6],0x10000300005d000000018005d0000),
([c5,c7,x7,b0,a0,c0,c6],0x100002802b02b0000000002f8000000),
([e3,c7,j4,b0,a0,c0,c6],0x1000000005d00005d000000000),
([c7,e8,j4,b0,a0,c0,c6],0x102800000000000000000000),
([c5,c7,I5,b0,a0,c0,c6],0x103c02a0030002b000003c0000192a03c02a0390192a018),
([c5,c9,z2,b0,a0,c0,c6],0x103c000300003c000000018003c0018900),
([c5,c9,j5,b0,a0,c0,c6],0x103c000300003c000000018003c001c900),
([c5,c7,z1,b0,a0,c0,c6],0x100002802b02b000039000002f9000000),
([e3,c7,j5,b0,a0,c0,c6],0x103c01b00390003903c00003c00001b001b00190),
([c5,c7,d0,b0,a0,f4,c6],0x1000006801b004b0006001b00001b0000),
([c5,d4,d0,b0,d6,c0,c6],0x1000000000000000001b0000),
([c5,l5,d0,b0,a0,c0,c6],0x100049b000000000000000000),
([c5,d4,d5,b0,a0,c0,c6],0x103c02a02a00006b0000603c0003c02a02a3c02a02a01fb02a6),
([c5,c7,n0,b0,a0,c0,c6],0x10000102e01d00001002e00102e002e001d00),
([c5,c7,E7,b0,a0,c0,c6],0x1000010002e000002e000002e001900),
([c5,e7,e0,b0,a0,c0,c6],0x103c00000003c0000000003c0018900),
([c5,d4,e0,b0,a0,c0,c6],0x1000000003c00003c00018003c0000),
([c5,c9,j6,b0,a0,c0,c6],0x10000102e0002e0010000102e002e0000),
([c5,c9,s4,b0,a0,c0,c6],0x1000010002e02e000000018002e0000),
([c5,c7,j6,b0,a0,c0,c6],0x100001a02e01d002e0039002e00018002e0000),
([c5,e7,d0,b0,a0,c0,c6],0x103c00000003c0000000003c001c900),
([c5,d4,d9,b0,a0,c0,c6],0x10000001d00001d000006000000),
([c5,d4,i0,b0,a0,c0,c6],0x100000002cb0000000018000000),
([e3,d4,d0,b0,a0,c0,c6],0x103c01b000007803c0005e03c00001b001b0001b),
([c5,x2,d0,b0,a0,c0,c6],0x100001a00000000000001b0000),
([c5,k2,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c9,d9,b0,a0,c0,c6],0x10000102e0002e0010000102e002e0000),
([c5,c9,i0,b0,a0,c0,c6],0x1000010002e02e000000018002e0000),
([c5,c7,d0,i7,a0,c0,c6],0x100001a03801b004b0006001b00001b0000),
([e3,c7,d9,b0,a0,c0,c6],0x10000102e0002e00002e078002e000000),
([m0,c7,d0,b0,a0,c0,c6],0x100000000000001b00000000),
([c5,c7,x6,b0,a0,c0,c6],0x100001a038038000000000000000),
([e3,c7,i0,b0,a0,c0,c6],0x10000390002e02e00002e000000000),
([c5,c7,E1,b0,a0,c0,c6],0x1010039b000000000000000000),
([c5,c7,y9,b0,a0,c0,c6],0x1000000000006001b002b9001b0000),
([c5,f7,A4,b0,a0,c0,c6],0x1000000000006001b00001b0000),
([c5,f7,d0,b0,a0,c0,c6],0x10000000000060000001b0000),
([p8,c7,d0,b0,a0,c0,c6],0x100000000000001b00000000),
([c7,e8,d0,b0,a0,c0,c6],0x10100000000000000000000),
([c7,f9,i0,b0,a0,c0,c6],0x100001a0001d900000000000000),
([c7,f9,d0,b0,a0,c0,c6],0x100001a0001d900000000000000),
([c7,d0,w0,b0,a0,c0,c6],0x10100000000000000000000),
([c7,d9,o8,b0,a0,c0,c6],0x100001a01a01d000000001f1a00000001d9),
([c7,d0,o8,b0,a0,c0,c6],0x100001a038038000001d90000000000),
([c5,c8,c9,w1,a0,c0,c6],0x1039f002d070707000004c04c000070702d07004c),
([c8,c7,b0,u5,a0,c0,c6],0x106e0188002b002b030002b006e0029006e06e001900),
([c8,c7,b0,o6,a0,c0,c6],0x106e0206e0306e000198002006e0038006e06e003900),
([c8,c9,b0,e6,a0,c0,c6],0x106e00006e04803000480000006e06e0000),
([c8,c7,d2,e6,a0,c0,c6],0x104004e00790790019b0079000002ab028e028e00028e0),
([c7,d0,b0,e6,a0,c0,c6],0x100000001a00000000000000),
([c5,c7,b0,I6,a0,c0,c6],0x100000003000004a000004a00019018),
([c5,c7,b0,u6,a0,c0,c6],0x100000001a01a01cb01cb000018000390000),
([c5,c9,b0,g6,a0,c0,c6],0x104a00004a0030000000180004a0002990),
([e3,c7,b0,g6,a0,c0,c6],0x104a06d003904a0039000004a00006d006d01900),
([c7,b0,e6,g6,a0,c0,c6],0x10400000001901900000019000000),
([c5,c7,h9,D9,a0,c0,c6],0x101dd006d0019001f01f06d0002900001906d06d001906d),
([c5,c8,c9,n5,a0,c0,c6],0x10000700000004c04c0000070000),
([c5,d0,b0,g9,a0,c0,c6],0x100605b060001c00000000000000),
([c5,c8,c9,b0,a0,d1,g8],0x10001c003a0000003f03f000003a003a00),
([c8,c7,b0,a0,F2,c0,c6],0x100000003001f0001bd0290001bd01bd0000),
([c8,c7,b0,a0,v9,c0,c6],0x10002f0201bd003002b0001bd00001bd01bd0000),
([c8,c9,b0,a0,g5,c0,c6],0x10001bd00003004800000001bd01bd0000),
([c7,d0,b0,a0,g5,c0,c6],0x100000001a00000000000000),
([c5,c8,c9,b0,l9,c0,c6],0x100001000002d002be03e000002d0000),
([c5,d0,b0,a0,e9,c0,c6],0x103f03f00603f003a000003f03f00003f0000),
([t7,c7,b0,a0,c0,c6,g4],0x100002000000202ed002ed0001900000),
([c5,d0,b0,a0,c0,c6,o0],0x1006006000601c01c060600600060029a000),
([c5,e0,b0,a0,c0,c6,g8],0x1001803f000003a0003f003f000003f003a0),
([c5,d0,b0,a0,c0,c6,g8],0x10003f000003a0003f003f000003f003a0),
([c5,d5,b0,a0,c0,c6,i9],0x1003f03f00603f003a0005010000003f000),
([e3,d0,b0,a0,c0,c6,i9],0x1003f03f005e0000005003f00000000),
([c5,c8,c9,c7,d2,b0,a0,d1],0x100105a05000105a04930103a05a001001e00001010000049300),
([c5,c7,d9,d0,d2,b0,a0,c0],0x1001a01d0000101d001a0100000101d00000000001a0),
([c5,c8,c7,d2,b0,e5,a0,d1],0x10040030300030300005a0001e000005a0000000),
([c5,c8,c9,c7,b0,d6,a0,d1],0x10000000000000000000000000000),
([c5,c8,c7,b0,e5,d6,a0,d1],0x10000000000000000000000000000),
([c5,c8,d4,c7,b0,d6,d1,c0],0x10000000000000000000000000000),
([c5,c8,d7,c7,d2,a0,d1,c0],0x100001990001990000199028030300199019900010301990000030),
([c5,c8,c7,d3,d2,a0,d1,c0],0x10030407e00307e02800307e5a0000307e07e0003007e003b00300),
([c5,c8,c7,h7,b0,a0,d1,c0],0x100040000050000000001b900000000000),
([c5,c7,d0,d2,b0,a0,d1,c0],0x1005a001e01001e0500010100100103a00101001e000000),
([c5,c8,c7,b0,w9,a0,d1,c0],0x100000000003b000000000000000000),
([c5,c8,c7,d2,i3,a0,d1,c0],0x100001ab1b801ab0301b800001b8000001b801b8000003b03b01ab003b01ab01b8),
([c5,c8,c7,b0,y6,a0,d1,c0],0x100000000003b029c000000000003b000000),
([c5,c7,d0,b0,d6,a0,d1,c0],0x1000001b00000000000000000000000),
([c5,c8,c7,b0,a0,v3,d1,c0],0x10000000003000000000000000006900),
([c8,c7,b0,d6,a0,g5,d1,c0],0x100000000200000000000000000000),
([c5,c8,c7,b0,a0,y7,d1,c0],0x10000000000000000000000000000),
([c5,c8,c7,b0,a0,x4,d1,c0],0x10000000003b0000000000000000000),
([c5,c7,d5,d0,d8,b0,a0,c6],0x1001a000001a000000000000000000000),
([c5,c8,c7,d2,a0,d1,c0,D4],0x1019e00030300019e00010100003b019e019e000101ab03b00000),
([c5,c8,d4,c7,d3,d8,c0,c6],0x1000000000001c000002cc000000000000),
([c5,c8,d4,c7,d3,d2,c0,c6],0x1000000203d0003d01c0063d0003b903b9003d03d03d003d00000),
([c5,c8,e7,c9,d3,b0,c0,c6],0x1000000000001c0007002cc000000002d0000),
([c5,c8,d4,c9,d3,b0,c0,c6],0x102cd00000000001c000002cc000000002d0000),
([c5,c8,d4,c7,h7,b0,c0,c6],0x1000000000001c000004aa000000000000),
([c5,c8,e7,c7,d3,b0,c0,c6],0x1000000000001c000002cc000000002d0000),
([c5,c8,d4,e4,d3,b0,c0,c6],0x1003d00000000000002039d000000000000),
([e3,c8,d4,c7,d3,b0,c0,c6],0x1003d0000000001c00000000000000000),
([c5,c8,f7,c7,d3,b0,c0,c6],0x1003d000000060060000060000000000200),
([c5,c8,c7,C0,d3,b0,c0,c6],0x100000006000000000000000000000),
([c5,d4,c7,j5,d3,b0,c0,c6],0x1003d000001d000000002a806000000000000),
([c5,d4,c7,d0,d3,b0,c0,c6],0x1003d000001d0000001d80006000000000000),
([c5,c7,s3,d0,d3,b0,c0,c6],0x1003d000001d00004b00000000002a80000000),
([c5,c8,c7,b0,d6,d1,c0,D5],0x1000000000040000000019c0000000000),
([c5,c8,x5,c7,b0,f3,c0,c6],0x10000000000001aa000000000190000000),
([c5,c8,d4,c7,b0,f3,c0,c6],0x10000000000001aa000000000190000000),
([c5,c8,c9,c7,b0,f3,c0,c6],0x100000000000000000000019000004800),
([c5,c8,e4,c7,b0,f3,c0,c6],0x1000000000000000000000190000000),
([c5,c8,c7,b0,N8,f3,c0,c6],0x10000000001a9000000001aa0000001a90001a900),
([c5,c8,c7,b0,N9,f3,c0,c6],0x10300001aa00000000000029d0000001bf0001bf00),
([c8,d4,c7,d3,b0,e6,c0,c6],0x10000003800000000001c003800004a9000000),
([c8,c7,d3,b0,f3,e6,c0,c6],0x100302b06802b00000004b8000002b00380001f01f000019038),
([c5,d4,c7,d3,b0,g6,c0,c6],0x1003b8003d0000000000001c00001800000000),
([c5,c8,c9,c7,b0,w2,c0,c6],0x10100000000000000000000390000000),
([c5,c8,c7,d2,b0,s6,c0,c6],0x10100001a0000001a0100000019d0000000000),
([c5,c8,c7,b0,Q0,q5,c0,c6],0x1000000000000000000018000000000),
([c5,c8,c7,b0,Q1,q5,c0,c6],0x1000000000000000000018000000000),
([c5,c8,d4,d3,b0,v0,c0,c6],0x100003d0000000600000000000000000),
([c5,c8,c7,d3,b0,e5,d1,c6],0x10002404000404000000004a04a0004000000400),
([c5,c8,c7,d3,d2,e5,c0,c6],0x1040400003007e002007e00007e07e00030007e000300),
([c5,c8,c7,h7,b0,e5,c0,c6],0x104040000000500000001b9000000000000),
([c5,c7,d0,d3,b0,e5,c0,c6],0x10058000000000000000000000001b000),
([c5,c8,c7,B9,d3,a0,c0,c6],0x1001e802b0000000002b000000001d800000000),
([c5,c8,O2,c7,h9,a0,c0,c6],0x100000000000000000000019001e800000),
([c5,c8,d7,c7,h9,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,c9,c7,h9,a0,c0,c6],0x1000000000000001f00000290019002d0002d00),
([c5,c8,e4,c7,h9,a0,c0,c6],0x1000000000000001f0000000190000000),
([c5,c8,c7,O3,h9,a0,c0,c6],0x10000000000001dd00001f01f000190380018801880001880),
([c5,c8,c7,O4,h9,a0,c0,c6],0x10300000000000300001f01f0001901a004e04e079004e0),
([t8,c5,c8,c9,b0,a0,d1,c6],0x1000049000000007b0000049004900000049000),
([m7,c5,c8,c9,b0,a0,d1,c6],0x100004900000000000000000000049000),
([j2,c5,c8,c9,b0,a0,d1,c6],0x10000490003a0000000000004904900000000),
([k7,c5,c8,c9,b0,a0,d1,c6],0x100004900490000000000000000000000),
([H5,c5,c8,c9,b0,a0,d1,c6],0x10000490003a00000000001cd00490490000049000),
([k0,c5,c8,c9,b0,a0,d1,c6],0x1000049000000000000000000000000),
([c5,c8,f2,c9,b0,a0,d1,c6],0x1000030000000028000005d00000000000),
([c5,c8,d7,c9,b0,a0,d1,c6],0x1000030000000028000005d00000000000),
([c5,c8,e7,c9,b0,a0,d1,c6],0x100005a000000001c00490003c00000000000),
([c5,c8,d4,c9,b0,a0,d1,c6],0x100005a002cd00000060000000000000000),
([c5,c8,j0,c9,b0,a0,d1,c6],0x10000100000000004900000000000000),
([c5,c8,e7,c7,b0,a0,d1,c6],0x100005a0000000060000000000000000),
([c5,c8,c9,e4,b0,a0,d1,c6],0x10000100000049000000000000000000),
([c5,c8,c9,c7,b0,a0,k4,c6],0x1000000000000000000000004d002904800),
([c5,c8,c7,H1,b0,a0,d1,c6],0x100003000000000005000000000069000),
([c5,c8,c9,q6,b0,a0,d1,c6],0x10000300000028000000000000000000),
([c5,c8,c9,k6,b0,a0,d1,c6],0x10000300000028000000000000000000),
([c5,c9,c7,e0,b0,a0,d1,c6],0x1000010000000000050000000000000),
([c5,c9,c7,d0,b0,a0,d1,c6],0x100001000000000000000000000000),
([c5,c7,d5,d0,b0,a0,d1,c6],0x10000100000010000000000050000000),
([c5,c8,c9,c7,b0,a0,o5,c6],0x10000000000000000000000000000),
([c5,c8,d7,c7,b0,a0,f4,c6],0x10000002c00000000000600004b001e800000),
([c5,c8,j7,c7,b0,a0,f4,c6],0x100000058001cd0060002019f000600004b002d00000),
([c5,c8,c9,c7,b0,a0,f4,c6],0x100000058000060002019f0005f00004b002d00000),
([c5,c8,e4,c7,b0,a0,f4,c6],0x1000000680000000019f00000004b0000000),
([c5,c8,e7,c9,b0,d6,c0,c6],0x10000000000000000000000000000),
([c5,c8,d4,c9,b0,d6,c0,c6],0x10000000000000000000000000000),
([c5,c8,e7,c7,b0,d6,c0,c6],0x10000000000000000000000000000),
([c5,c8,d4,e4,b0,d6,c0,c6],0x100000000000000020000000000000),
([e3,c8,d4,c7,b0,d6,c0,c6],0x10000000000078000003a80000000020000),
([c5,c8,f7,c7,b0,d6,c0,c6],0x10000000000000000000000000000),
([c5,c8,d4,c7,b0,v6,c0,c6],0x100000000000000000000000200000),
([c5,c8,P5,c9,b0,a0,c0,c6],0x100000000000000000000018000000480),
([c5,c8,j8,c9,b0,a0,c0,c6],0x10000000000005000500000018000000480),
([c5,c8,f2,c9,d2,a0,c0,c6],0x101990000000000000300019900000019900000),
([c5,c8,d7,c9,d2,a0,c0,c6],0x101990000000000000300019900000019900000),
([c5,c8,P7,c9,b0,a0,c0,c6],0x100000000000002d0000000018000000480),
([c5,c8,m5,c9,b0,a0,c0,c6],0x10000000000005000500000018000000480),
([c5,c8,j8,c7,d2,a0,c0,c6],0x1030000000000000600049f00000030000790),
([c5,c8,P5,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,a1v,c7,b0,a0,c0,c6],0x10000000000005000000000190000000),
([e3,c8,j8,c7,b0,a0,c0,c6],0x1000030000000280000000000390000000),
([c5,c8,j8,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,O2,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,f2,c7,d2,a0,c0,c6],0x1019900000000000000001990000001990000790),
([e3,c8,d7,c7,d2,a0,c0,c6],0x101990000000199000019903000000000000000),
([c5,c8,d7,c7,x3,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,P7,c7,b0,a0,c0,c6],0x10000000000000200000000190000000),
([c5,c8,I4,c7,i7,a0,c0,c6],0x100000000000000000600004b001e800000),
([c5,c8,d7,c7,i7,a0,c0,c6],0x100000000000000000600004b001e800000),
([c5,c8,d7,v5,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,I4,f7,b0,a0,c0,c6],0x10000000000000000000004b0000000),
([c5,c8,d7,f7,b0,a0,c0,c6],0x10000000000000000000004b0000000),
([e3,c8,m5,c7,b0,a0,c0,c6],0x1000000000000000000000390000000),
([c5,c8,m5,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,a1m,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,I4,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,c9,c7,b0,f5,c0,c6],0x1000000005b00000000000000000000),
([c5,c8,D7,c9,b0,a0,c0,c6],0x10000000000000070004c00001800700700480),
([c5,c8,l5,c9,b0,a0,c0,c6],0x10000000000000000000019018000000480),
([c5,c8,x5,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,l5,c7,d2,a0,c0,c6],0x1000000000000000000000000000790),
([c5,c8,D7,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,l5,e4,b0,a0,c0,c6],0x1000000000000000000001900000000),
([c5,c8,a1d,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,e7,j0,b0,a0,c0,c6],0x10000000000000002d0000000000000),
([c5,c8,Q2,c9,b0,a0,c0,c6],0x1000000000000007000000018000000480),
([c5,c8,d4,j0,b0,a0,c0,c6],0x10000000000000002000001800000000),
([c5,c8,l8,c9,b0,a0,c0,c6],0x10000000000005000500000018000000480),
([c5,c8,d4,c7,b0,p7,c0,c6],0x10000000000000000000000000000),
([c5,c8,D8,c9,b0,a0,c0,c6],0x1000000000000000000000180000000),
([c5,c8,x2,c9,b0,a0,c0,c6],0x100000000000000000000190180000000),
([c5,c8,E6,c9,b0,a0,c0,c6],0x1000000000000000000000180000000),
([c5,c8,k2,c9,b0,a0,c0,c6],0x100000000000000000000390180000000),
([c5,c8,O7,c9,b0,a0,c0,c6],0x10000000000000070001ac000018001ac002900480),
([c5,c8,Q4,c9,b0,a0,c0,c6],0x1000000000000007000000018000000480),
([c5,c8,j7,c9,b0,a0,c0,c6],0x10000000002d00002d00000000180000000),
([c5,c8,e7,e4,b0,a0,c0,c6],0x10000000000000003e0000000000000),
([c5,c8,Q2,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([e3,c8,d4,e4,b0,a0,c0,c6],0x100000000000000020000000000000),
([c5,c8,d4,v5,b0,a0,c0,c6],0x100000038000000000000001800029f00000),
([c5,c8,d4,D0,b0,a0,c0,c6],0x1000000000000000000001800000000),
([e3,c8,l8,c7,b0,a0,c0,c6],0x1000000000000000000000390000000),
([c5,c8,l8,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,a1n,c7,b0,a0,c0,c6],0x100000038000000000000000190029f00000),
([c5,c8,a1z,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,D8,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,x2,e4,b0,a0,c0,c6],0x1000000000000000000001900000000),
([c5,c8,a1j,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,E6,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,k2,e4,b0,a0,c0,c6],0x1000000000000000000003900000000),
([c5,c8,a1M,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,D0,c7,d2,a0,c0,c6],0x10100000000000000000000000000790),
([c5,c8,c9,c7,g0,a0,c0,c6],0x1000000007d00000000000000000000),
([c5,c8,c9,c7,i7,a0,c0,c6],0x1000000006006000028000600004b002d00000),
([c5,c8,c9,v5,b0,a0,c0,c6],0x100000000000000000000180001ac002904800),
([c5,c8,c9,D0,b0,a0,c0,c6],0x100000000000000000000180000004800),
([z5,c8,c9,c7,b0,a0,c0,c6],0x10100000000000000000000390000000),
([c5,c8,j7,f7,b0,a0,c0,c6],0x1000000001cd000002000000004b0000000),
([c5,c8,c9,f7,b0,a0,c0,c6],0x1000000005000002002d000001804b0000000),
([m0,c8,c9,c7,b0,a0,c0,c6],0x1000000000000000000000390000000),
([c5,c8,O7,c7,b0,a0,c0,c6],0x100000000000000000000019001ac0029000),
([c5,c8,Q4,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,j7,c7,b0,a0,c0,c6],0x100000000600000200000000190000000),
([j1,c8,c9,c7,b0,a0,c0,c6],0x1000000000000000000000390000000),
([p8,c8,c9,c7,b0,a0,c0,c6],0x1000000000000000000000390000000),
([c5,c8,e4,c7,i7,a0,c0,c6],0x1000000000000002800000004b0000000),
([j2,c8,v5,c7,b0,a0,c0,c6],0x1000000002900002900000000000000002ed),
([c5,c8,e4,f7,b0,a0,c0,c6],0x10000000000000000000004b0000000),
([m0,c8,e4,c7,b0,a0,c0,c6],0x1000000000000000000000390000001f0),
([p8,c8,e4,c7,b0,a0,c0,c6],0x1000000000000000000000390000000),
([e3,c8,O5,c7,b0,a0,c0,c6],0x1000000001ac029f0001ac029f0000000039290000000),
([e3,c8,v5,c7,b0,a0,c0,c6],0x1000000001ac029f0001ac029f00000000390000000),
([c5,c8,a1c,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,a1g,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,O5,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([k0,c8,v5,c7,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,a1Q,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,a1S,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,y0,c7,b0,a0,c0,c6],0x1000000000000000000000190000000),
([c5,c8,c9,d3,b0,a0,d1,c6],0x10040404000404000000406b04a04a000400004900400),
([c5,c8,c9,t9,b0,a0,d1,c6],0x100001e01cd0000003a0290001001e00000000000),
([c5,c8,c9,d2,b0,a0,d1,c6],0x1004004902804000400103a000101e01e0000103000000),
([c5,c8,c7,a0Y,b0,a0,c0,c6],0x1000000000000000000001900000000),
([c5,c8,c7,a0Z,b0,a0,c0,c6],0x10000000000007000000001900000000),
([c5,c8,c9,a1E,b0,a0,c0,c6],0x10280003002b00700000070706f06f0006f180290480707048048070),
([c5,c8,c7,B9,d2,a0,c0,c6],0x103000000000003000000000000007900),
([c5,c8,c9,B9,b0,a0,c0,c6],0x10280003002b0070000000000001801804800004800),
([c5,c8,c7,a17,b0,a0,c0,c6],0x1000000000000000000001900000000),
([c5,c8,c7,d8,b0,a0,k4,c6],0x100000198000000000001f01f00003803b03b00000),
([c8,j8,c7,z0,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d7,c7,z0,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d4,c7,z0,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d7,c7,u3,b0,a0,c0,c6],0x10280003000000000000000000000000),
([c8,f2,c9,k3,b0,a0,c0,c6],0x10000000000000000000000000000),
([c8,f2,c7,k3,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d7,c7,k3,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,c9,c7,k3,b0,a0,c0,c6],0x100000000000000000001f00000000019),
([c8,d7,c7,e8,d2,a0,c0,c6],0x1030000000300000000000000000000),
([c8,d7,c9,e8,b0,a0,c0,c6],0x10000000000000000000000000000),
([c8,j8,c7,e8,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,m5,c7,E2,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d7,c7,E2,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,f2,c7,e8,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,m5,c7,e8,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d4,c7,e8,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,e4,c7,E2,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,c9,c7,e8,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,e4,c7,e8,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,c8,c9,N7,b0,a0,c0,c6],0x10000002d00004803a002d0006f06f0006f1802906f07070707070),
([c5,c8,c7,C0,b0,d6,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,a18,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,a1F,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,C0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,a19,b0,a0,c0,c6],0x10000000000000000000000000000),
([c8,l8,c7,z4,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d4,c7,z4,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,e4,c7,z4,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,c8,c9,O1,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,O1,b0,a0,c0,c6],0x100000000000000070000000000000),
([c5,c8,c7,a1h,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,a1a,b0,a0,c0,c6],0x10000000002000000000000000069000),
([k7,c8,c7,H1,b0,a0,c0,c6],0x10000000000000000000000000000),
([c8,e4,c7,z8,b0,a0,c0,c6],0x1000000000000000001cd00000000000),
([c5,c8,c9,a1G,b0,a0,c0,c6],0x1000000000000000000000000004800),
([t8,c8,c9,q6,b0,a0,c0,c6],0x100000000700700000004ab000000007000),
([m7,c8,c9,q6,b0,a0,c0,c6],0x100000000007000000000000000000),
([c5,c8,c9,E0,b0,a0,c0,c6],0x10000000000700000002ea0000007000700),
([k7,c8,c9,q6,b0,a0,c0,c6],0x1000000700007000000000000000000),
([t8,c8,c7,q6,b0,a0,c0,c6],0x100000000000000000000000001f000),
([c5,c8,c7,E0,b0,a0,c0,c6],0x100000000000000070000000000000),
([c8,j0,c9,n4,b0,a0,c0,c6],0x10000000000000000000000000000),
([c8,j0,c7,n4,b0,a0,c0,c6],0x100000000000000000001f00000000019),
([c8,c9,c7,n4,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,e4,c7,n4,b0,a0,c0,c6],0x1000000000000000000000000000019),
([e3,c8,c7,a1l,b0,a0,c0,c6],0x10000000000000000000000000000),
([e3,c8,c7,v8,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,v8,b0,a0,c0,c6],0x10000000000000000000000000000),
([c8,e4,c7,v8,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,C1,b0,a0,c0,c6],0x1000000000000000000000000004800),
([t8,c8,c9,k6,b0,a0,c0,c6],0x100000000700000000000000000000),
([k7,c8,c9,k6,b0,a0,c0,c6],0x10000000000000000000000000000),
([N1,c8,c7,f9,b0,a0,c0,c6],0x1000000000000000000000000000019),
([k7,c8,c7,C1,b0,a0,c0,c6],0x10000000000000000000000000000),
([e3,c8,c7,C1,b0,a0,c0,c6],0x10000000000000000000000000000),
([c8,m5,c7,f9,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d7,c7,f9,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d4,e4,f9,b0,a0,c0,c6],0x10000000000000000000000000000),
([c8,l8,c7,f9,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d4,c7,f9,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c8,c9,e4,f9,b0,a0,c0,c6],0x10000000000000000000006a0000000),
([c8,j0,c7,f9,b0,a0,c0,c6],0x100000000000000000001f00000000019),
([c8,c9,c7,f9,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,j8,c7,P4,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,d7,c7,I2,b0,a0,c0,c6],0x1000030002b000000000000000000000),
([c5,f2,c9,t0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,f2,c7,t0,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,d7,c7,j4,d2,a0,c0,c6],0x1030000000300000000000000000000),
([c5,d7,c9,j4,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,j8,c7,j4,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,d7,c7,x7,b0,a0,c0,c6],0x1000000002b00000000000000000000),
([c5,m5,c7,P8,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,f2,c7,j4,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,m5,c7,j4,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,d4,c7,j5,b0,d6,c0,c6],0x10000000000000002b80000000000000),
([c5,d4,c7,I5,b0,a0,c0,c6],0x100000000000000006000000000000192a),
([c5,e7,c9,z2,b0,a0,c0,c6],0x10000000000000003c0000000000000),
([c5,e7,c7,z2,b0,a0,c0,c6],0x10000000000000003c0000000000000),
([c5,j8,c7,j5,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,d4,c9,j5,b0,a0,c0,c6],0x10000000000000001b0000001b0000000),
([c5,d4,c7,z1,b0,a0,c0,c6],0x10000001d000000000000000007800000),
([c5,l8,c7,Q3,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,e7,c7,j5,b0,a0,c0,c6],0x10000000000000003c0000000000000),
([c5,d4,e4,j5,b0,a0,c0,c6],0x10000000000000001b0000001b0000000),
([e3,d4,c7,j5,b0,a0,c0,c6],0x1000000078000000001b05e000000001b00001b),
([c5,l8,c7,j5,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,d4,c7,d0,b0,d6,c0,c6],0x10000000000000000000000000000),
([c5,c7,s3,d0,b0,d6,c0,c6],0x10000000000000000000002b80000000),
([m7,c5,c7,d5,b0,a0,c0,c6],0x10000000000007b02a007b0000000000000),
([a1s,c5,c7,d5,b0,a0,c0,c6],0x101fa002a00001db000007b02a007b0002a0029002e9000000),
([C3,c5,c7,d5,b0,a0,c0,c6],0x10000000000007b02a007b0000000000000),
([j2,c5,c7,d5,b0,a0,c0,c6],0x10000002a0000001be02a001be02900000029002a001f2900),
([k7,c5,c7,d5,b0,a0,c0,c6],0x10000000000001ec02a001ec0002a001fb000500000),
([k0,c5,c7,d5,b0,a0,c0,c6],0x10000000000001fd02a001fd029000000002a002900),
([c5,d7,c7,d5,b0,a0,c0,c6],0x10100010001000000000000000000000),
([c5,d4,c7,d5,b0,a0,c0,c6],0x10000000000000000605000500000002a0),
([c5,e4,c7,E7,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,e4,c7,d5,b0,a0,c0,c6],0x1000000000000000005000500000000),
([t8,c5,c9,e0,b0,a0,c0,c6],0x1000000007b000000000189001890000004c000),
([m7,c5,c9,e0,b0,a0,c0,c6],0x1000000007b0000000001ae001ae00005004c0180190),
([a1H,c5,c9,e0,b0,a0,c0,c6],0x1000000007b000000000189001890000004c000),
([j2,c5,c9,e0,b0,a0,c0,c6],0x1000000189001be0003a001890002901ae01ae04c01ae01ae01ae01ae000186f0290),
([k7,c5,c9,e0,b0,a0,c0,c6],0x10000001ae001ec00000000018900189000000000),
([k0,c5,c9,e0,b0,a0,c0,c6],0x1000000001fd00000000018900000018900189000),
([c5,f2,c9,e0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d7,c9,e0,b0,a0,c0,c6],0x1000000000000000005000180390000000),
([c5,f2,c7,e0,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,e7,c9,e0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d4,c9,e0,b0,a0,c0,c6],0x100000000000004b000050001803c0000000),
([c5,j0,c9,s4,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,j0,c9,e0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,e7,c7,e0,b0,a0,c0,c6],0x10000000000000003c0000000000000),
([c5,c9,c7,j6,b0,a0,c0,c6],0x10000100002e0000180018000003900002e00000),
([c5,j0,c7,s4,b0,a0,c0,c6],0x10000000000000000004b03900000000019),
([c5,c9,e4,e0,b0,a0,c0,c6],0x100000000000050001800000050000000),
([c5,j0,c7,e0,b0,a0,c0,c6],0x10000000000000000004b03900000000019),
([c5,j8,d4,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d7,d4,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,e7,d4,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,l8,d4,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([t8,c5,c9,d0,b0,a0,c0,c6],0x1000000007b00000000000000000000),
([m7,c5,c9,d0,b0,a0,c0,c6],0x1000000007b00000000000000000000),
([C3,c5,c9,d0,b0,a0,c0,c6],0x1000000007b00000000000000000000),
([j2,c5,c9,d0,b0,a0,c0,c6],0x10000001c9001be0003a001c90002900000000000290),
([k7,c5,c9,d0,b0,a0,c0,c6],0x1000000001ec00000000000000000000),
([k0,c5,c9,d0,b0,a0,c0,c6],0x1000000001fd00000000000000000000),
([m7,c5,c7,d9,b0,a0,c0,c6],0x10000000000000000000000000000),
([a1t,c5,c7,d9,b0,a0,c0,c6],0x10000000000000000000000000000),
([C3,c5,c7,d9,b0,a0,c0,c6],0x10000000000000000000000000000),
([j2,c5,c7,d9,b0,a0,c0,c6],0x1000000000000000000000000001f00),
([k7,c5,c7,d9,b0,a0,c0,c6],0x10000000000000000000000000000),
([e3,c5,c7,d9,b0,a0,c0,c6],0x10000000000000000000000000000),
([k0,c5,c7,d9,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d7,c7,d0,d2,a0,c0,c6],0x1010000000100000000000000000000),
([c5,f2,c9,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d7,c9,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,j8,c7,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d7,c7,d9,b0,a0,c0,c6],0x100000000100000000000000000000),
([c5,m5,c7,i0,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,f2,c7,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,m5,c7,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,e7,c9,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d4,c9,d0,b0,a0,c0,c6],0x100000000000001b000000003c0000000),
([c5,j0,c9,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d4,c7,d9,b0,a0,c0,c6],0x100001d001d0000000000000060007800000),
([c5,d4,e4,i0,b0,a0,c0,c6],0x10000000000000000000004b0000000),
([c5,l8,c7,i0,b0,a0,c0,c6],0x1000000000000000000000000000019),
([c5,e7,c7,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d4,e4,d0,b0,a0,c0,c6],0x10000000000000000000001b0000000),
([e3,d4,c7,d0,b0,a0,c0,c6],0x10000000780000000005e000000000000),
([c5,l8,c7,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c9,c7,d9,b0,a0,c0,c6],0x10000100002e00000000000050002e00000),
([c5,c9,e4,i0,b0,a0,c0,c6],0x10000000000000000000002e0000000),
([c5,j0,c7,i0,b0,a0,c0,c6],0x10000000000000000004b03900000000019),
([e3,e4,c7,i0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c9,e4,d0,b0,a0,c0,c6],0x100000000000000000000050000000),
([c5,j0,c7,d0,b0,a0,c0,c6],0x10000000000000000001b0000000000),
([e3,e4,c7,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c9,q6,e0,b0,a0,c0,c6],0x1000000007c00001800290000000007c00000),
([c5,c9,q6,d0,b0,a0,c0,c6],0x1000000007c000000290000000007c00000),
([e4,c7,f9,i0,b0,a0,c0,c6],0x10000000000000000000000000000),
([e4,c7,f9,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,H8,d5,b0,a0,c0,c6],0x101000100010000100000000000000000),
([c5,c7,v7,d5,b0,a0,c0,c6],0x10100010001000000000000000000000),
([c5,c9,a1I,e0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,a1r,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,v7,d0,d2,a0,c0,c6],0x1010000000100000000000000000000),
([c5,c7,H8,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,d4,v7,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,O8,d9,b0,a0,c0,c6],0x100001a000000000000000049c00000000),
([c5,c7,v7,d9,b0,a0,c0,c6],0x100000000100000000000000000000),
([c5,c9,v7,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,O8,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,H9,d5,b0,a0,c0,c6],0x106b0000006b003ae005800000000003c002a00000),
([c5,c7,s3,d5,b0,a0,c0,c6],0x10000000001b004b04b0001b0000003c0000000),
([c5,c7,n0,d5,b0,a0,c0,c6],0x1000010100006b0100010100102e06b002e02e001db0001db010),
([c5,c9,a1J,e0,b0,a0,c0,c6],0x10000000000000000000003c0000000),
([c5,c9,j6,e0,b0,a0,c0,c6],0x10000100002e0018002e004c00000005002e00000),
([c5,c7,H9,d0,b0,a0,c0,c6],0x10000000000000000000003c0000000),
([c5,c7,O9,d9,b0,a0,c0,c6],0x100001a000000000000000049d00000000),
([c5,c7,s3,d9,b0,a0,c0,c6],0x100001d001d0000000001b0000002cb007800000),
([c5,c9,s3,d0,b0,a0,c0,c6],0x10000000000000000000003c0000000),
([c5,c7,O9,d0,b0,a0,c0,c6],0x10000000000000000000000000000),
([e3,c7,s3,d0,b0,a0,c0,c6],0x100000007800005e00000000001b0000000),
([c5,d4,d5,d0,b0,a0,c0,c6],0x100000006b0000001b0006000003c000002a00),
([c5,c7,n0,d9,b0,a0,c0,c6],0x100001000000100000000002e00000000),
([c5,c7,d5,d9,b0,a0,c0,c6],0x10000101a0002e00000002e002e06b0002e002e000100),
([c5,c7,n0,d0,b0,a0,c0,c6],0x10000100002e0010001b00002e0000002e00000),
([c5,d4,d9,d0,b0,a0,c0,c6],0x100001d001d006b00000000000006007800000),
([c5,c9,d9,d0,b0,a0,c0,c6],0x10000100002e00002e0000000005002e00000),
([e3,c7,d9,d0,b0,a0,c0,c6],0x1000000002e0780002e000002e0780000000000),
([c5,c8,c7,d3,b0,a0,e9,c6],0x1006001c00000000000000001800000000),
([c5,c8,c7,z9,b0,a0,e9,c6],0x100001a000000000000000000000000),
([c5,c8,c7,d8,b0,a0,e9,c6],0x100001a000000000000000000000000),
([c5,c8,c7,d2,b0,a0,e9,c6],0x103a00001a01c0000003a0000000000000000),
([c5,c8,c7,d3,t9,a0,c0,c6],0x100000000002000000000000000000),
([c5,c8,c7,h7,d8,a0,c0,c6],0x1002c0000001980050000001b9000000000000),
([c5,c7,d0,d3,d8,a0,c0,c6],0x10068000000198001b000000000000000000),
([c5,c8,c7,h9,d8,a0,c0,c6],0x10000000019800001dd00001f01f0000380000000),
([c5,c8,c7,C5,d8,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,d5,P0,b0,a0,c0,c6],0x10000038000002900000007c01fb00507c007c01fb000290),
([c5,c7,d9,o8,b0,a0,c0,c6],0x100001a000000000000000000000000),
([c7,d9,d0,o8,b0,a0,c0,c6],0x100001a00001000010000000000000000),
([c5,c8,c7,d3,b0,v6,c0,c6],0x10002b0000000002b0380001f01f00003801bf01bf002000),
([c5,c8,c7,x8,b0,g9,c0,c6],0x1006001c00000000000000001800000000),
([c5,c8,c7,d3,b0,g9,c0,c6],0x1006001c00000000000000001800000000),
([c5,c8,c7,q8,d2,a0,c0,c6],0x107e0000000003e00000007e0000007e0007900),
([c5,c8,c7,a1O,b0,a0,c0,c6],0x1000000000000000000001900000000),
([c5,c8,c9,d3,d2,a0,c0,c6],0x1040407e0003007e002d30000007e07e00030007e0700300),
([e3,c8,c7,d3,d2,a0,c0,c6],0x107e04e07e0004e02807e004e007e03d00307e07e0003000000300),
([c5,c8,c7,d3,x3,a0,c0,c6],0x1004e000000000000001f000000000000),
([c5,c8,c7,x8,m6,a0,c0,c6],0x10060000000000000000001800000000),
([c5,c8,c7,d3,m6,a0,c0,c6],0x10060000000000000000001800000000),
([c5,c8,c9,h7,b0,a0,c0,c6],0x104040000005000000001b90000180000004800),
([e3,c8,c7,h7,b0,a0,c0,c6],0x1004e0000005000000001b900003900000000),
([c5,c8,c7,h7,b0,a0,c0,c6],0x1004e00000050000000029d00001900000000),
([c5,c8,c7,a1o,b0,a0,c0,c6],0x1004e000000000000001f00001900000000),
([c5,c8,c7,x8,b0,a0,c0,c6],0x10060000000000000000001900000000),
([c8,c7,z0,d3,b0,a0,c0,c6],0x1002c000000000000000000001f00001900),
([c8,c7,e8,d3,b0,a0,c0,c6],0x1002c0000000000000000000000001900),
([c8,c7,f9,d3,b0,a0,c0,c6],0x10068000000000000000000001f00001900),
([c5,c7,P4,d3,b0,a0,c0,c6],0x1004b0000000002b00003bb000000000001900),
([c5,c7,j4,d3,b0,a0,c0,c6],0x1004b0000000002b0000000000000001900),
([c5,c7,d0,q8,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,j5,d3,b0,a0,c0,c6],0x1001b00300000002b0000000000000001900),
([c5,c7,d0,d3,d2,a0,c0,c6],0x1003d00003d00001b1a01d003d0001c003d01d8000000000),
([c5,c7,d5,d3,b0,a0,c0,c6],0x107f058000001050001d000000000000002a000),
([c5,c9,e0,d3,b0,a0,c0,c6],0x1005800000050000000180000000001ae0189000),
([c5,c7,e0,d3,b0,a0,c0,c6],0x1004b0000000001d000019000000000001900),
([c5,d4,d0,d3,b0,a0,c0,c6],0x1001b0000000001d000006000000001b0000),
([c5,c7,d0,h7,b0,a0,c0,c6],0x1005800000050006b00000000000000000),
([c5,c9,d0,d3,b0,a0,c0,c6],0x100580000005000000000000000001c9000),
([c5,c7,d9,d3,b0,a0,c0,c6],0x1001ca001d0006b000001d01d01d01d0001d0002ef000001d01d0),
([c5,c7,i0,d3,b0,a0,c0,c6],0x1004b0000000002ef000019000000000001900),
([e3,c7,d0,d3,b0,a0,c0,c6],0x1001b000001000000000000000000000),
([c5,c8,c7,O3,b0,a0,c0,c6],0x10000000000001dd00001f01f00019038001a901a90001a90),
([c5,c8,c7,h9,d2,a0,c0,c6],0x10300000000000300001f01f00001a000007900),
([c5,c8,c9,h9,b0,a0,c0,c6],0x10000303e02d0303e000000706f06f06f00706f180290480707048048070),
([c5,c8,c7,O4,b0,a0,c0,c6],0x10300000000000300001f01f0001901a001bf01bf079001bf0),
([c5,c7,d0,h9,b0,a0,c0,c6],0x100001a03801b01a0380001a029000002901b0000000000),
([c5,c8,c7,a1A,b0,a0,c0,c6],0x1000000000000000000001900000000),
([c5,c8,c7,C5,d2,a0,c0,c6],0x103000000000003000000000000007900),
([c5,c8,c9,a1K,b0,a0,c0,c6],0x10402d00300005000000004ac0000180000004800),
([c5,c8,c9,C5,b0,a0,c0,c6],0x10400030000000000000000180000004800),
([c5,c8,c7,a1B,b0,a0,c0,c6],0x1000000000000000000001900000000),
([c5,c8,c7,F1,b0,a0,f4,c6],0x1004002c01cd02c0000003e00004be03e0000680018800000),
([c5,c8,c7,d8,b0,a0,f4,c6],0x1004002c002c0018800003e00005f05f0000680018800000),
([c5,c8,c7,d2,b0,a0,f4,c6],0x104040002c02c0002c000400003c903c90000004e00000),
([c5,c8,c7,d8,b0,g9,c0,c6],0x100001a000000000000000000000000),
([c5,c8,c7,d2,b0,g9,c0,c6],0x103a00001a01c0000003a0000000000000000),
([c5,c8,c7,d8,x3,a0,c0,c6],0x100000198000000000001f000000000000),
([c5,c8,c7,z9,m6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,d8,m6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,F1,i7,a0,c0,c6],0x10000019800000007a00007a07a0000380018800000),
([c5,c8,c7,d8,i7,a0,c0,c6],0x100000198000002007a00007a07a0000380018800000),
([c5,c8,c7,a1p,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,z9,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,F1,b0,a0,c0,c6],0x10000019800000007a00007a07a0000380018800000),
([c5,c8,f7,d8,b0,a0,c0,c6],0x100002c01980000000000028d000000000000),
([c5,c8,c7,d2,m6,a0,c0,c6],0x1030000000000030000000000000000),
([c5,c8,c9,x3,b0,a0,c0,c6],0x102800000070000000006f000000000000),
([c5,c8,c9,g0,b0,a0,c0,c6],0x1028000300070000000007d0000000003000),
([c5,c8,c9,m6,b0,a0,c0,c6],0x102800030007000000000000000000000),
([c5,c8,c9,i7,b0,a0,c0,c6],0x1028000307a02d0707a00000028007a03e001fc0029002d00000),
([c5,c8,c7,d2,i7,a0,c0,c6],0x10300000000000300003bc03bc00001a004e00000),
([c5,c8,f7,d2,b0,a0,c0,c6],0x104040002c02c0002c000400003c803c80000004e00000),
([c5,c8,c7,E3,b0,a0,c0,c6],0x1000001bb0000000300006060000600300000),
([c5,c8,c7,g0,b0,a0,c0,c6],0x100000000000000007d000000000000),
([c5,c8,c7,I8,b0,a0,c0,c6],0x10000000000007a0028007a07a007a001a007a00000),
([c8,c7,k3,d8,b0,a0,c0,c6],0x100000198000000000000000001f000000),
([c8,c7,e8,d8,b0,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,E2,d2,b0,a0,c0,c6],0x103000000000003000003000001f01f000001a),
([c8,c7,e8,d2,b0,a0,c0,c6],0x10300000000000300000300000000000),
([c8,c7,f9,d8,b0,a0,c0,c6],0x100000198000000000000000001f000000),
([c8,c7,f9,d2,b0,a0,c0,c6],0x103000000000003000003000001f01f000001a),
([c5,c7,t0,d8,b0,a0,c0,c6],0x1000001980000002b00000000000000000),
([c5,c7,j4,d8,b0,a0,c0,c6],0x1000000000002b00000000000000000),
([c5,c7,P8,d2,b0,a0,c0,c6],0x10300000000002fd030000030000003900000),
([c5,c7,j4,d2,b0,a0,c0,c6],0x1030000000000280300000300000000000),
([c5,c7,j5,d8,b0,a0,c0,c6],0x10000301980000002b00000000000000000),
([c5,c7,d0,d8,d2,a0,c0,c6],0x101e00001e000001e01a01e1a00001a01e001a00001e00000),
([c5,d4,d0,d8,b0,a0,c0,c6],0x100000198000000000001c000000000000),
([c5,c7,d0,t9,b0,a0,c0,c6],0x10000000000001e000001e0000001e00000),
([c5,c7,d9,d8,b0,a0,c0,c6],0x100001a019800000002e0001a002e00002e002e00001a0),
([c5,c7,i0,d8,b0,a0,c0,c6],0x100001a01980000002e00000000000000000),
([c5,c7,j5,d2,b0,a0,c0,c6],0x10300003030000028030000030000003900000),
([c5,c7,d5,d2,b0,a0,c0,c6],0x101001e0101e1a0001e1a02a0010001003a01e0010101e001e00000),
([c5,c9,e0,d2,b0,a0,c0,c6],0x10100001e0001e000101e00003a000010001e00018900),
([c5,c7,e0,d2,b0,a0,c0,c6],0x101e00001e0000001a01e000019d01e00019d019d003900000),
([c5,d4,d0,d2,b0,a0,c0,c6],0x1000000000001d000001c0000600000000),
([c5,c9,d0,d2,b0,a0,c0,c6],0x10100001e0001e000101e00003a000010001e00000),
([c5,c7,d9,d2,b0,a0,c0,c6],0x10101ca0001a00006b0001001a002a9010001a02a901a0100001a0),
([c5,c7,i0,d2,b0,a0,c0,c6],0x10100001a0000002a90100000100019d0003900000),
([e3,c7,d0,d2,b0,a0,c0,c6],0x101e00001e0001e01b00101e000001e00000000000),
([c5,c7,d0,x3,b0,a0,c0,c6],0x1000000000001a00000000000000000),
([c5,c7,d0,i7,b0,a0,c0,c6],0x100001a03801b00380001a0290000602901b000001b00000),
([c5,c8,c7,b0,f3,e5,c0,c6],0x1000000000000000001aa0000001a90001a900),
([c8,c7,d3,b0,e6,e5,c0,c6],0x1040400002b030002b006e00000000006e000000),
([c5,c8,c9,c7,w1,a0,c0,c6],0x1000000000000000000000390000001f0),
([c5,c8,c7,b0,N8,a0,c0,c6],0x10000000001a9000000001aa0000001a90001a900),
([c5,c8,c7,b0,f3,d6,c0,c6],0x103001aa0000000000000029d0000001bf0001bf00),
([c5,c8,c7,b0,N9,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,b0,f3,a0,c0,c6],0x10002d0000007000000004c00000070480480700),
([c5,c8,c7,d2,f3,a0,c0,c6],0x103004e000000000000004f000000079079000),
([c5,c7,d0,b0,f3,a0,c0,c6],0x10001b0000000000000000000000000),
([c8,c7,d3,b0,u5,a0,c0,c6],0x1040400002b030002b02806e006e000000006e000000),
([c8,c7,q8,b0,E8,a0,c0,c6],0x1000000000000000000000000000190),
([c8,c7,d3,b0,E8,a0,c0,c6],0x1002c000000000000000000001f00000190),
([c8,c7,d8,b0,E8,a0,c0,c6],0x100000000198000000000000001f000000),
([c8,c7,d3,h9,e6,a0,c0,c6],0x100202b002b020000002c9000002b03803801f001f01f0001f019038),
([c8,c7,d3,b0,o6,a0,c0,c6],0x1002000003000204000000000006e000000),
([c8,j8,c7,b0,e6,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d7,c7,b0,e6,a0,c0,c6],0x1000000000000000000000000000019),
([c8,d4,c7,b0,e6,a0,c0,c6],0x1000000000000000000000000000019),
([c8,c9,c7,b0,e6,a0,c0,c6],0x1000000000000000000000000000019),
([c8,e4,c7,b0,e6,a0,c0,c6],0x1000000000000000000000000000019),
([c8,c7,d3,d8,e6,a0,c0,c6],0x1002c0000000000198000200000006e000000),
([c8,c7,h7,b0,A0,a0,c0,c6],0x1002c000000000000000000004b900000190),
([c8,c7,d3,b0,A0,a0,c0,c6],0x1002c000000000000000000001f00000190),
([c8,c7,q8,b0,e6,a0,c0,c6],0x1000000000000000000000000000190),
([c8,c7,d3,d2,e6,a0,c0,c6],0x10302c03003000000019b00020030000028e028e00000),
([c8,c9,d3,b0,e6,a0,c0,c6],0x1040400002b030002b006e00000000006e000000),
([c8,c7,h7,b0,e6,a0,c0,c6],0x1002c00000000006e00000000004ae00000190),
([c7,d0,d3,b0,e6,a0,c0,c6],0x100680000380000380000001d00000000038000),
([c8,c7,d2,b0,A0,a0,c0,c6],0x103000030000000000003000001f01f000001a),
([c8,c7,d8,b0,e6,a0,c0,c6],0x100000000000000000000001f000000),
([c8,c7,d2,b0,e6,a0,c0,c6],0x1030000300000000000030000028e028e000001a),
([c5,c8,c7,b0,m8,a0,d1,c6],0x100300069002800000000018e018e000003b03b06903b03b069069),
([c5,c8,c9,b0,i3,a0,d1,c6],0x1000000049000000000018e000000490004900),
([c5,c8,c7,b0,a1e,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,d2,m8,a0,c0,c6],0x102800000001b8001b8001b800004f04f00000007900079079),
([c5,c7,d0,b0,m8,a0,c0,c6],0x1000000000001db018e0000018e0029000000000),
([c5,c8,c9,b0,w9,a0,c0,c6],0x100000000007000000000000000000),
([c5,c8,c9,d2,i3,a0,c0,c6],0x101b800001b80000000000004c0000007000700),
([c5,c7,d0,b0,w9,a0,c0,c6],0x100000000000010000000000000000),
([c5,c7,d5,b0,i3,a0,c0,c6],0x101ba002a01018e0000001d000290004c00004c0000000),
([c5,c9,e0,b0,i3,a0,c0,c6],0x10000018e00000004c000000000001ae0004c00),
([c5,d4,d0,b0,i3,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,d0,d2,i3,a0,c0,c6],0x10000000000000000000000000000),
([c5,c9,d0,b0,i3,a0,c0,c6],0x10000018e00000004c0000000000000000),
([c5,c7,d9,b0,i3,a0,c0,c6],0x1000001db00000001d0000000000000000),
([c5,c7,d3,b0,g6,e5,c0,c6],0x104040040003000004a04f00000000000006d00),
([c5,c7,d3,b0,I6,a0,c0,c6],0x1004002b000300002804a001ad000000000039000190),
([c5,c7,q8,b0,E9,a0,c0,c6],0x1000000000000000000000000000190),
([c5,c7,d3,b0,E9,a0,c0,c6],0x1004b002b00000000001ad0000000000000190),
([c5,c7,d8,b0,E9,a0,c0,c6],0x100002b000019800000000000000000000),
([c5,j8,c7,b0,g6,a0,c0,c6],0x1000000000000000000000000000019),
([c5,c7,d3,d8,g6,a0,c0,c6],0x1002c004000000004a0006d0000000000000),
([c5,c7,d3,b0,u6,a0,c0,c6],0x1040404002b01cb0404001cb019c1cb01b9001cb000403b80400004039040040),
([c5,c7,h7,b0,A1,a0,c0,c6],0x1002c001cb0000000000000000018000000190),
([c5,c7,d3,b0,A1,a0,c0,c6],0x1004b001cb00000000001ad0000000000000190),
([c5,c7,q8,b0,g6,a0,c0,c6],0x1000000000000000000000000000190),
([c5,c7,d3,d2,g6,a0,c0,c6],0x10302c03040300000000006d00303d00000300000),
([c5,c9,d3,b0,g6,a0,c0,c6],0x104040040003000004a0000000000001ae0029900),
([c5,c7,h7,b0,g6,a0,c0,c6],0x1002c001cb000000004a00000000018000000190),
([e3,c7,d3,b0,g6,a0,c0,c6],0x1006d0040003000040000000000000006d06d0),
([c5,c7,d2,b0,A1,a0,c0,c6],0x1030002fe0300000000000030000003900000),
([c5,c7,d8,b0,g6,a0,c0,c6],0x100001a00001cd00000000000000000000),
([c5,c7,d2,b0,g6,a0,c0,c6],0x1030001a0300000000000030000003900000),
([c7,d3,b0,e6,g6,a0,c0,c6],0x1002c004000000000000000000000000),
([c5,c8,c7,b0,q5,e5,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,d3,q4,e5,c0,c6],0x100400400000000000060000000002000),
([c5,c8,c7,b0,Q0,a0,c0,c6],0x1000000000000000000019000000000),
([c5,c8,c9,b0,w2,a0,c0,c6],0x104040005000000000004c000180000070000),
([c5,c8,c7,b0,q5,d6,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,Q1,a0,c0,c6],0x1000000000000000000019000000000),
([c5,c8,c9,b0,q5,a0,c0,c6],0x10000050000000000000018000000000),
([c5,c8,c9,b0,E5,a0,c0,c6],0x106b05800050700000000003ba00018000000000),
([c5,c8,c7,b0,E5,a0,c0,c6],0x100680000000000005003ba00019000000000),
([c5,c8,c7,b0,a1L,a0,c0,c6],0x1000000000000000000019000000000),
([c5,c8,h7,b0,A2,a0,c0,c6],0x1002c000000000000004ba00000180000000),
([c5,c8,d3,b0,A2,a0,c0,c6],0x10060000000000000000000180000000),
([c5,c8,d2,b0,A2,a0,c0,c6],0x1030000300000000000000000000000),
([c5,c8,f2,c9,l6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,d7,c9,l6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,f2,c7,l6,a0,c0,c6],0x10000000000000000000000000001f0),
([c5,c8,j0,c9,n5,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,j0,c7,n5,a0,c0,c6],0x1000000000000000000000390000001f0),
([c5,c8,c9,c7,n5,a0,c0,c6],0x1000000000000000000000390000000),
([c5,c8,e4,c7,n5,a0,c0,c6],0x1000000000000000000000390000001f0),
([c5,c8,c7,b0,H4,a0,d1,c6],0x100000003b00000001af000000000003b000),
([c5,c8,c9,b0,l6,a0,d1,c6],0x10000280040490490400000001af01af00001000049000),
([c5,c8,c9,b0,q4,a0,d1,c6],0x1000000049000000000000000000000),
([c5,c8,c7,d3,H4,a0,c0,c6],0x1006000000000000004f04f00000000000),
([c5,c8,c7,b0,a1x,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,d3,l6,a0,c0,c6],0x104040040000000000004c0000000002d000),
([c5,c8,c7,d3,y6,a0,c0,c6],0x1000400000003800400004f0000000000400),
([c5,c8,c9,d3,q4,a0,c0,c6],0x10060040000000000004c0000000002d000),
([c5,c8,c7,b0,a1N,a0,c0,c6],0x10000000280000000004ad000000000000),
([c5,c8,c9,b0,Q7,a0,c0,c6],0x1028000000029c04070000004c04c0000100700000),
([c5,c8,c9,b0,u4,a0,c0,c6],0x10100070000000000002c800000000070030),
([c5,c8,c7,b0,u4,a0,c0,c6],0x10100000000000005002c80000000000030),
([c5,c9,e0,b0,l6,a0,c0,c6],0x10100010000000100000000000000189000),
([c5,c9,d0,b0,l6,a0,c0,c6],0x10100010000000100000000000000000),
([c5,c8,c9,b0,y6,a0,c0,c6],0x1029c00000000407000000000001800700000),
([c5,d0,d2,b0,y8,a0,c0,c6],0x101000010001a000000001a0100000000000),
([c8,c7,d3,e6,q4,a0,c0,c6],0x1001da00400000020000000000001f000000),
([c5,c7,d3,b0,I1,a0,c0,c6],0x1004b00000000000000000000000000),
([c5,c7,d5,b0,P1,a0,c0,c6],0x101000100000001000000005000000000),
([c5,c7,d9,b0,P3,a0,c0,c6],0x1000001001a001d000101d0000101d0000000001f1a0),
([c5,c8,c7,b0,e5,d6,d1,c6],0x100000200300400000005c000000000000),
([c5,c8,c9,b0,u2,a0,d1,c6],0x10000000300049000000000000000000),
([c5,c7,d0,b0,e5,a0,d1,c6],0x1000001b005a000000000000000000000),
([c5,c8,c9,b0,d6,a0,d1,c6],0x10000000300040000005c000000000000),
([c5,c8,c7,b0,e5,a0,k4,c6],0x10000000002b0000000000000000000),
([c5,c8,c7,b0,x9,a0,e9,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,e5,a0,e9,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,d6,a0,e9,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,e5,a0,o5,c6],0x10000000001a9000000005900000000000),
([c5,c8,c7,b0,e5,v6,c0,c6],0x10000000000000000000000000000),
([c5,c7,d0,b0,e5,d6,c0,c6],0x100000050000000000000000000000),
([c5,c8,c7,b0,x9,g9,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,e5,g9,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,e5,p7,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,a1q,a0,c0,c6],0x10000000002b0000000000000000000),
([c5,c8,c7,b0,x9,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,a1V,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,m6,e5,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,e8,b0,e5,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,f9,b0,e5,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,j4,b0,e5,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,z2,b0,e5,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,j5,b0,e5,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,d0,b0,u2,a0,c0,c6],0x10000000000000000000000000000),
([c5,e7,d0,b0,e5,a0,c0,c6],0x10000000000000000000000000000),
([c5,d4,d0,b0,e5,a0,c0,c6],0x100000000000000000003c000000000),
([c5,c7,d9,b0,e5,a0,c0,c6],0x100000000000000000000050000000),
([c5,c7,i0,b0,e5,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,d6,g9,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,m6,d6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,b0,v6,a0,c0,c6],0x10000000002b000000000000000048000),
([c5,c8,c9,b0,f5,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,b0,g9,a0,c0,c6],0x1000000000000000000000180000000),
([c5,c8,c7,b0,a1w,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,f5,a0,c0,c6],0x10000000000000000000000000000),
([e3,c8,c7,b0,g9,a0,c0,c6],0x10028c0028c000000000000000000000000),
([c5,c8,c9,b0,p7,a0,c0,c6],0x1000000000000000000000000048000),
([c5,c8,c7,d2,p7,a0,c0,c6],0x10300000000000000004f0000000079000),
([c5,c8,c7,b0,a1T,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,e8,b0,d6,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,z4,b0,d6,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,f9,b0,d6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,j4,b0,d6,a0,c0,c6],0x1000000000000000000000000019000),
([c5,c7,Q3,b0,d6,a0,c0,c6],0x1000000000000000000000000019000),
([c5,c7,j5,b0,d6,a0,c0,c6],0x1000000000000000000000000019000),
([c5,c7,d5,b0,d6,a0,c0,c6],0x1005800050000000000000000002a00000),
([c5,c9,e0,b0,d6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,e0,b0,d6,a0,c0,c6],0x1000000000000000000000000019000),
([c5,d4,d0,b0,d6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c9,d0,b0,d6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,d9,b0,d6,a0,c0,c6],0x10019c000000006b000000000001c80000000),
([c5,c7,i0,b0,d6,a0,c0,c6],0x1000000000000000000000000019000),
([e3,c7,d0,b0,d6,a0,c0,c6],0x1001b000000000000000000000001b000),
([c5,c7,d0,b0,v6,a0,c0,c6],0x1000000000380001fb000000000001b00000),
([c5,c7,d0,b0,p7,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,E8,e5,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,e6,e5,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,A0,d6,a0,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,e6,d6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,b0,E9,e5,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,b0,g6,e5,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,b0,A1,d6,a0,c0,c6],0x1000000000000000000000000019000),
([c5,c7,b0,g6,d6,a0,c0,c6],0x1000000000000000000000000019000),
([c5,c8,b0,A2,d6,a0,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,c7,b0,a0,d1,g8],0x1000000000000000003f00000000000),
([c5,c8,c7,b0,a0,C2,d1,c6],0x10000000300000000000000000006900),
([c5,c8,c7,b0,a0,a1k,c0,c6],0x1000000000000000000000000006900),
([c5,c7,d0,b0,a0,C2,c0,c6],0x1000000000380001a8000001a801ea01b00001b01b01b000),
([c8,c7,b0,d6,a0,F2,c0,c6],0x100000000020000000000000000000),
([c8,c7,b0,u2,a0,A3,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,e5,a0,A3,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,d6,a0,A3,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,b0,a0,l0,d1,c6],0x100000003000000000000000000000),
([c5,c8,c9,b0,a0,v3,c0,c6],0x10000000003000000000000000480000),
([c8,d4,c7,b0,d6,g5,c0,c6],0x10000000000000000000000000000),
([c8,d7,c7,b0,a0,g5,c0,c6],0x1000000000000000000000000000019),
([c8,l8,c7,b0,a0,g5,c0,c6],0x1000000000000000000000000000019),
([c8,d4,c7,b0,a0,g5,c0,c6],0x1000000000000000000000000000019),
([c8,c9,c7,b0,a0,g5,c0,c6],0x1000000000000000000000000000019),
([c8,e4,c7,b0,a0,g5,c0,c6],0x1000000000000000000000000000019),
([c5,c7,d0,b0,a0,v3,c0,c6],0x10000000001a000000000000001b00000),
([c8,c7,h7,b0,a0,g5,c0,c6],0x100004000000001bd00000000004bd00000190),
([c8,c7,d3,b0,a0,g5,c0,c6],0x1000020000000000000000001f00000190),
([c8,c7,d8,b0,a0,g5,c0,c6],0x100000000198000000000000001f000000),
([c8,c7,d2,b0,a0,g5,c0,c6],0x103003000000000000003000001f01f000001a),
([c5,c7,d5,b0,a0,l0,c0,c6],0x10001a80000038029000000001a8002a001a8002a002a002a0),
([c5,c9,e0,b0,a0,l0,c0,c6],0x10001a8000000290001a80000000000018900000),
([c5,c9,d0,b0,a0,l0,c0,c6],0x10001a8000000290001a8000000000001c900000),
([c5,c7,d9,b0,a0,l0,c0,c6],0x100000001a001a0000000000000000000),
([c8,c7,b0,d6,a0,v9,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,e5,d6,g5,c0,c6],0x100000000001bd000000000000000000),
([c8,c7,b0,u2,a0,g5,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,e5,a0,g5,c0,c6],0x10000000000000000000000000000),
([c8,c9,b0,d6,a0,g5,c0,c6],0x10000000000000000000000000000),
([c7,d0,b0,d6,a0,g5,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,p7,a0,a1W,c0,c6],0x10000000000000000000000000000),
([c5,c8,e7,c9,b0,q7,c0,c6],0x10000000000000000000000000000),
([c5,c8,d4,c9,b0,q7,c0,c6],0x1000000000000000000004b00000000),
([c5,c8,j0,c9,b0,l9,c0,c6],0x10000000000000000000000000000),
([c5,c8,e7,c7,b0,q7,c0,c6],0x10000000000000000000000000000),
([c5,c8,j0,c7,b0,l9,c0,c6],0x10000000000000000000004b0000000),
([c5,c8,c9,c7,b0,l9,c0,c6],0x100000000600000000000004b0000000),
([c5,c8,e4,c7,b0,l9,c0,c6],0x10000000000000000000004b0000000),
([c5,c8,c7,b0,a0,N0,d1,c6],0x1000000030000005000000000000000),
([c5,c8,c7,b0,a0,a1C,c0,c6],0x100000020000000000000000000000),
([c5,c8,c9,b0,a0,q7,d1,c6],0x1000000030040000000000000000000),
([c5,c8,c9,b0,a0,w8,d1,c6],0x1000000030040000000000000000000),
([c5,c8,c9,b0,a0,Q8,c0,c6],0x10000002d000000000000000000480000),
([c5,c8,c9,b0,a0,z6,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,a0,z6,c0,c6],0x100000000000005000000000000000),
([c5,c9,e0,b0,a0,q7,c0,c6],0x10000000000000000000000000000),
([c5,c9,d0,b0,a0,q7,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,b0,a0,y7,c0,c6],0x1000000000000000000000000480000),
([c8,c7,f9,b0,a0,N2,c0,c6],0x10000000000000000000000000000),
([c5,d0,b0,d6,a0,N3,c0,c6],0x10000000000000000000000000000),
([c8,c7,b0,a0,y7,a1D,c0,c6],0x10000000000000000000000000000),
([c5,c7,d5,b0,a0,P2,c0,c6],0x1006b02a02a00000000003ae00005000002a00000),
([c5,c7,d9,b0,a0,a1u,c0,c6],0x100000001d001a01d000001d00000060000000),
([c5,c8,c7,d3,d2,C9,c0,c6],0x10304e03000000000303d0003bd03bd00003d004e04e0000),
([c5,c8,c7,h7,b0,C9,c0,c6],0x10304e03000000000300003bf03bf000058004e04e0000),
([c5,c8,c7,b0,a0,C7,d1,c6],0x100000003b000000000000000000000),
([c5,c8,c7,b0,a0,a1R,c0,c6],0x10000000000000000000000000000),
([c5,c7,d0,b0,a0,C7,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,b0,a0,i6,d1,c6],0x1000000049000000000000000000000),
([c5,c8,c7,b0,a0,a1U,c0,c6],0x10000000300500000004bc000000000000),
([c5,c8,c9,b0,a0,x4,c0,c6],0x100000000070000000000000000000),
([c5,c7,d0,b0,a0,x4,c0,c6],0x100000000000010000000000000000),
([c5,c7,d5,b0,a0,i6,c0,c6],0x100100000000000000000000000000),
([c5,c9,e0,b0,a0,i6,c0,c6],0x10000000000000000000000000000),
([c5,c9,d0,b0,a0,i6,c0,c6],0x10000000000000000000000000000),
([c5,c7,d9,b0,a0,i6,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,d3,b0,f4,c0,c6],0x104018b004018b2c03e04018b2c018b0005803e06001fe018b1fe018b04b040580020200400),
([c5,c8,c7,b0,f3,d1,c0,c6],0x100003002ee028000001aa00001aa01aa01aa00003b03b03b06903b069069),
([c5,c8,c7,b0,q5,d1,c0,c6],0x100000003b000001eb000000000003b00000),
([c5,c8,c9,b0,a0,d1,e9,c6],0x103f00000603a02802900000003f03f03f0001003a00000),
([c5,c8,c7,b0,a0,d1,e9,c6],0x100000003a000003f000000000003a00000),
([c5,c8,c7,h9,a0,d1,c0,c6],0x1000000203001f000000000000000006900),
([c5,c8,c7,b0,a0,d1,f4,c6],0x10000000400404000000005f0000000000),
([c5,c8,c7,R4,a0,d1,c0,c6],0x10000000300280000000007a0000000000),
([c5,c8,c7,b0,g9,d1,c0,c6],0x100000003a000005b000000000005b00000),
([c5,c8,R3,b0,a0,d1,c0,c6],0x1000000040038040000000028d0000000000),
([c5,c8,c7,m6,a0,d1,c0,c6],0x100000003000007d000000000007d00000),
([C4,c8,c7,b0,a0,d1,c0,c6],0x100000003b0000029b000000000003b00000),
([c5,c8,c7,i7,a0,d1,c0,c6],0x10000000300280000000001ce0000000000),
([m0,c8,c7,b0,a0,d1,c0,c6],0x100000003b000000000000000000000),
([R1,c8,c7,b0,a0,d1,c0,c6],0x100000003b000000000000000000000),
([c5,c8,f7,b0,a0,d1,c0,c6],0x100000004001dc04000000002b90000000000),
([R2,c8,c7,b0,a0,d1,c0,c6],0x100000003b0003b000000000000000000),
([C6,c8,c7,b0,a0,d1,c0,c6],0x100000003b000000000000000000000),
([p8,c8,c7,b0,a0,d1,c0,c6],0x100000003b0003b000000000000000000),
([c5,B8,c7,b0,a0,d1,c0,c6],0x100000003b000007b000007b0000003b00000),
([c5,t7,c7,b0,a0,d1,c0,c6],0x100000003b0000000000000000019003b00),
([c5,c8,c7,b0,a0,N5,c0,c6],0x1000000003b00000000000000000000),
([c5,c8,c7,b0,a0,N6,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,b0,a0,H7,c0,c6],0x1000000003b003b000000000000000000),
([j2,c8,c7,b0,a0,k4,c0,c6],0x10000000000002902900000000290000000),
([k0,c8,c7,b0,a0,k4,c0,c6],0x1000000003b0000000000000290000000),
([c8,c7,e8,b0,a0,d1,c0,c6],0x10000001e8028000006918f069000018f0000018f018f018f00001),
([c8,c7,n4,b0,a0,d1,c0,c6],0x100000003001f0000000000000000000),
([c8,c7,f9,b0,a0,d1,c0,c6],0x100000003000000000000000000000),
([c5,c7,j4,b0,a0,d1,c0,c6],0x100000003000000000000000000000),
([c5,c7,j5,b0,a0,d1,c0,c6],0x100000003000003c000003c0000003c00000),
([c5,c7,n0,b0,a0,d1,c0,c6],0x10000000100100000000000050000000),
([c5,c7,s4,b0,a0,d1,c0,c6],0x100000001003900002e000000000000000),
([c5,d4,d0,b0,a0,d1,c0,c6],0x10000000000003c000003c06000003c00000),
([c5,c7,d9,b0,a0,d1,c0,c6],0x1000000010000002e0000000050000000),
([c5,c7,i0,b0,a0,d1,c0,c6],0x1000000010000002e000000000000000),
([c5,c8,c7,b0,a0,P9,c0,c6],0x1000000028000001cf0000000000000000),
([c5,c8,c7,b0,a0,k1,c0,c6],0x100001c00001c001c006c03e1c0006c0606c0006006c28901c0000),
([s5,c8,c7,b0,a0,e9,c0,c6],0x103a0000000000001de000000000000000),
([c5,c8,c7,b0,a0,I7,c0,c6],0x1000000028019f000018a000018a018a018a00010019f18a00000),
([c5,c8,c7,d2,a0,o5,c0,c6],0x1019e019e00000019e019e00019e00004f04f04f00010000000),
([c5,c8,c7,b0,d6,f4,c0,c6],0x100000000400400000019c02ff00005800200000),
([c5,c7,d0,b0,a0,k4,c0,c6],0x1000000003800004d02900004d000002904d04d002900),
([c5,c7,d0,b0,a0,o5,c0,c6],0x1000000010000105902900005900000000000),
([c5,c7,d0,b0,a0,f4,c0,c6],0x1000058000068038058004b5f01ea000605f01ea01b00001b01b0000),
([c8,c7,b0,e6,a0,d1,c0,c6],0x1000000240690696e06906904000069006e000006e06e06e0000),
([c5,c7,b0,g6,a0,d1,c0,c6],0x10000006d0000030000004a0000004a00000),
([c5,c8,c7,n5,a0,d1,c0,c6],0x100000003b000000000000000000000),
([c5,c8,c7,b0,I9,d1,c0,c6],0x100000003b00000000000000000003b00),
([c8,c7,b0,a0,A3,d1,c0,c6],0x1000000000003001f000000000000000),
([c8,c7,b0,a0,g5,d1,c0,c6],0x10000000002003001bf000000000000000),
([c5,c8,c7,b0,l9,d1,c0,c6],0x10000000100380000000002be0000000000),
([c5,c8,c7,d2,a0,d1,c0,i5],0x1019e0003000019e0001019e00003b019e019e000101ab03b00000),
([c5,c8,c7,b0,d6,d1,c0,g7],0x1000000000040000000019c0000000000),
([c5,c8,c7,b0,a0,c0,a1i,c6],0x100000000003b000000000000000000),
([c5,c8,c9,b0,a0,d1,D2,c6],0x1000000030000000000500000001cd0000),
([H5,c8,c7,b0,a0,c0,D2,c6],0x100000000000001cd000000000000000),
([c5,c8,c7,h7,b0,a0,F0,c6],0x1002c000000000000001b9000000000000),
([c5,c8,c9,b0,a0,d1,D3,c6],0x100000003a028000000000500000000000),
([c5,d0,b0,a0,d1,c0,D3,c6],0x10003f000000003a000000503f0000003f0000),
([c5,c8,c7,b0,a0,c0,Q9,c6],0x1018a0018a0004028022801980000100018a018a018a000100018a0000),
([c5,c8,c9,b0,a0,d1,D4,c6],0x105900030404028001cd003a00004905905905900010000000),
([c5,c8,c9,b0,a0,d1,D5,c6],0x1050000004028040401c0060000505f0000000000),
([c5,c8,c9,b0,a0,c0,c6,Q6],0x100000000000000000000007000000),
([c5,c8,c9,b0,a0,c0,c6,M8],0x10000000000000000000000000000),
([c5,c8,c9,b0,a0,c0,c6,H2],0x10000000000000000000000000000),
([c5,c7,d0,b0,a0,c0,c6,H2],0x1000000000000029000000000000000),
([c5,c8,c9,b0,a0,c0,c6,y5],0x10000000700070000000000007000000),
([c8,c7,k6,b0,a0,c0,c6,y5],0x10000000000000000000000000000),
([c5,c7,d0,b0,a0,c0,c6,y5],0x10000000000000000000000000000),
([c8,c7,M9,b0,a0,c0,c6,v4],0x10000000000000000000000000000),
([c8,c7,k6,b0,a0,c0,c6,v4],0x10000000000000000000000000000),
([e3,c7,d0,b0,a0,c0,c6,v4],0x1004d001b000000078004d000004d01b000000000),
([c5,c7,d0,b0,a0,c0,c6,v4],0x100000000000004d000000000000000),
([c5,c8,c9,b0,a0,d1,c6,g4],0x100000002803000000005000000000000),
([j2,c8,c9,b0,a0,c0,c6,g4],0x100000000000290000000000290000006f0),
([k0,c8,c9,b0,a0,c0,c6,g4],0x10000000000000000000000000000),
([c5,c7,d5,b0,a0,c0,c6,g4],0x1004d001fb0000038002900000004d0004d002904d002900),
([c5,c9,e0,b0,a0,c0,c6,g4],0x1004d000000000004d000000000004d002900),
([c5,d4,d0,b0,a0,c0,c6,g4],0x1000000000038000000000000001b0000),
([j2,c7,d0,b0,a0,c0,c6,g4],0x10029000000000002900000290000000000),
([c5,c9,d0,b0,a0,c0,c6,g4],0x1004d000000000004d000000000004d002900),
([c5,c7,d9,b0,a0,c0,c6,g4],0x100000001a01a00000000000000000000),
([e3,c7,d0,b0,a0,c0,c6,g4],0x1004d001b0000000004d000004d01b000000000),
([k0,c7,d0,b0,a0,c0,c6,g4],0x100290000000000029000000000000000),
([c5,c8,c7,d3,b0,c0,c6,o0],0x1001c00601c01c0601c00026001c006060606001c0606001c001c00),
([c5,c8,c7,d3,d8,c0,c6,g7],0x1003e0018800002c018b0201880018b000188018b018b002c068018800188002c00),
([c5,c8,c7,d3,b0,c0,c6,D1],0x10023e003e04018b018b04018b003e0018b040018b018b018b018b0405803e0018b00400),
([c5,c8,c7,d3,d2,c0,c6,g7],0x1004040000000203d0040002fc02fc02fc002c03d04e004e002c00),
([c5,c8,c9,d3,b0,c0,c6,g7],0x1003e0402d04018b004018b002d000405802d018b03e01fc04058072d002d00400),
([c5,c8,c7,h7,b0,c0,c6,g7],0x10040404e002c0002c004e004002c02fb02fb02fb002c05804e004e002c00),
([c5,c7,d0,d3,b0,c0,c6,g7],0x10058001b03d06800580001b01ca058004b01b0605800001b001b006800),
([c5,c8,c7,b0,a0,c0,c6,P6],0x10028000006000000000001bc000000280000),
([c5,c8,c9,b0,a0,c0,c6,I3],0x1001cf01cf0000000000000001cf0000001cf0000),
([c5,c8,c7,b0,a0,c0,c6,I3],0x10001cf0000000000000001cf0000001cf0000),
([c5,c8,c9,b0,a0,c0,c6,H3],0x1001cf00000000000000000000000000),
([c5,c8,c7,d2,a0,c0,c6,H3],0x100280280000000000000000000000000),
([c5,c8,c9,b0,a0,c0,c6,z3],0x1006c06c000030001c02d00000006c00007006c0000),
([c5,c8,c7,b0,a0,c0,c6,z3],0x100606c00000001c03e00000006c0000006c0000),
([c5,c8,c7,b0,d6,c0,c6,o0],0x1001c000000001c0200000060000000780000),
([c5,c8,c9,b0,a0,c0,c6,o0],0x1006c0000030001c02d00000006c00007006c0000),
([e3,c8,c7,b0,a0,c0,c6,o0],0x1006c5e005e078005e30001c028c006c0005e05e05e0005e028c028c0028c000),
([c5,c8,c9,b0,a0,d1,c6,g8],0x100000002803a00000000503f03f0000000000),
([c5,c8,c9,b0,a0,e9,c6,g8],0x10003f0000000000000000000000000),
([c5,c8,c7,b0,a0,e9,c6,g8],0x1000000000003f00000000000000000),
([c5,c8,c9,b0,f5,c0,c6,g8],0x100000000000000005b000000000000),
([c5,c8,c7,b0,f5,c0,c6,g8],0x1000000000005b000005b000000000000),
([c5,c8,c9,g0,a0,c0,c6,g8],0x100000000000000007d000000000000),
([j1,c8,c9,b0,a0,c0,c6,g8],0x100000000000000001de000000000000),
([c5,c8,c7,g0,a0,c0,c6,g8],0x1000000000007d000007d000000000000),
([j1,c8,c7,b0,a0,c0,c6,g8],0x1000000000001de00000000000000000),
([c5,c9,e0,b0,a0,c0,c6,g8],0x10018000000000500000000000000000),
([c5,c7,e0,b0,a0,c0,c6,g8],0x100000000000000005000003f039000000),
([c5,c9,d0,b0,a0,c0,c6,g8],0x100000000000500000000000000000),
([c5,c7,d0,b0,a0,c0,c6,g8],0x1000000000005000005000000000000),
([c5,c8,c9,b0,a0,d1,c6,i9],0x100000002803a000000005000000000000),
([c5,d0,d3,b0,a0,c0,c6,i9],0x10000060001c000000001ad000000000000),
([c5,d0,d8,b0,a0,c0,c6,i9],0x1000000001a000000004f000000000000),
([c5,d0,d2,b0,a0,c0,c6,i9],0x1003a03a01c000001a01c0000001e9003a0000000000),
([c5,d0,b0,e5,a0,c0,c6,i9],0x100000000000000005000000000000),
([c5,d0,b0,d6,a0,c0,c6,i9],0x100000000000000001c8000000000000),
([c5,d0,b0,a0,d1,c0,c6,i9],0x1003f00000000003a00005003f0000003f0000),
([c5,c8,c7,b0,f3,c0,c6,O0],0x10000000200018c000000002ca00000018c0018c00),
([c8,c7,d3,b0,e6,c0,c6,g7],0x10040020040202c02c02002c02c90002004001da002fa02fa02fa003a902c068),
([c5,c8,c7,b0,a0,c0,c6,a1b],0x100000000000500000000000000000),
([c5,c7,d3,b0,g6,c0,c6,g7],0x1004002ce040406d02c02c0002c018b0006d00404b0006d39006d0002c0),
([c5,c7,d5,b0,a0,c0,c6,I0],0x1000100000000000005000000002bf0000),
([c5,c7,d0,b0,a0,c0,c6,I0],0x1000000000005000005000000000000),
([c5,c8,c7,b0,a0,c0,c6,a1P],0x10018a000003e0000000000018a00000018a0000),
([c5,c8,c9,b0,a0,c0,c6,q9],0x10018a000002d0000000000018a00000018a0000),
([c5,c8,c7,d2,a0,c0,c6,q9],0x10028028000000000000004bb01bc000000280000),
([c5,c8,c7,i7,a0,c0,c6,q9],0x10028000000000000006001bc0000002ae0000),
([e3,c8,c7,b0,a0,c0,c6,q9],0x10028000002ae0280000018a00018a018a018a0001018c000000),
([c5,c8,c7,b0,a0,c0,c6,q9],0x10028000002000000000002ca00000018c0000),
([c5,c7,d0,b0,a0,c0,c6,q9],0x1001000001b00000010000000000010000),
([c8,c7,b0,e6,a0,c0,c6,q9],0x100400000002800200000000000004af0000),
([c5,c7,b0,g6,a0,c0,c6,q9],0x1004000001ad019c028006d000000000000040000),
([c5,c8,c7,d2,a0,c0,c6,C8],0x10002cf000000000000002cf02cf0000002cf0000),
([c5,c7,d0,b0,a0,c0,c6,C8],0x1000000050000005900000000000590000),
([c5,c8,c9,b0,a0,d1,c6,i5],0x1000000004900000000500590000000000),
([c5,c8,c7,b0,a0,f4,c6,i5],0x10040000000019f0000001df001bc00000019f0000),
([c5,c8,c9,d2,a0,c0,c6,i5],0x10019e019e000000000000004c04c00000070000),
([c5,c8,c7,i7,a0,c0,c6,i5],0x1002b000000000000001ce002ca00000018c0000),
([c5,c8,f7,b0,a0,c0,c6,i5],0x1004000000001dc0000002b9001bc0000001dc0000),
([c5,c7,d5,b0,a0,c0,c6,i5],0x10059010005900100029010000004c0004c0000000),
([c5,c9,e0,b0,a0,c0,c6,i5],0x10059000000000004c000000000001ae0000),
([c5,d4,d0,b0,a0,c0,c6,i5],0x10000000000000000000000000000),
([c5,c7,d0,d2,a0,c0,c6,i5],0x10010100000000001000000000000000),
([c5,c9,d0,b0,a0,c0,c6,i5],0x10059000000000004c000000000000000),
([c5,c7,d9,b0,a0,c0,c6,i5],0x1001000000000001000000000000000),
([c5,c8,c7,b0,a0,c0,c6,O0],0x10000000200018c000000001bc00000018c0018c00),
([c5,c8,c7,b0,a0,c0,c6,a1f],0x100000005000000000001bc00000029e0029e00),
([c5,c8,c7,b0,a0,c0,c6,a1y],0x1000000050000500000000000000000),
([c5,c8,c7,b0,d6,c0,c6,D1],0x1002000000004000000019c00000000000),
([c5,c7,d0,b0,a0,c0,c6,D1],0x1001b0050001a000580005f000000000005f0000),
([c5,c8,c9,b0,a0,d1,c6,g7],0x1000000028040040000005000000000000),
([c5,c8,c9,b0,d6,c0,c6,g7],0x100000000004000000019c00000000000),
([c5,c8,c7,b0,p7,c0,c6,g7],0x10040000000018c000000002ca00000018c0000),
([c8,c7,e8,b0,a0,c0,c6,g7],0x1004000000002c0004000000000001da0000),
([c8,c7,f9,b0,a0,c0,c6,g7],0x1000000000068000000000000000000),
([c5,c7,d0,b0,d6,c0,c6,g7],0x1005800000000580019c058000000000001b0000),
([c5,c7,d5,b0,a0,c0,c6,g7],0x1001ea00058002a29006805802a0002a002a0605f02a005f02a002a0000),
([c5,c9,e0,b0,a0,c0,c6,g7],0x1005f0000029000580005f000000000001890000),
([c5,c9,d0,b0,a0,c0,c6,g7],0x1005f0000029000580005f000000000001c90000),
([c5,c7,d9,b0,a0,c0,c6,g7],0x10000019c001a01ca001ca000000000002aa0000000),
([c8,c7,b0,d6,g5,c0,c6,g7],0x100000000000000040000000019c00000),
([c5,c8,d4,c7,d2,b0,a0,d1,c0],0x1000000000005a000005a0003000000000300000000),
([c5,c8,d4,c7,h7,d2,b0,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,d4,c7,d3,d2,b0,c0,c6],0x10000000000000000000600000000000000000),
([c5,c8,c9,c7,d3,b0,a0,d1,c6],0x100005a00001000002cd00000000000000000000000),
([c5,c8,d4,c7,d3,d2,a0,c0,c6],0x10000000000000000000000000000300000000),
([c5,c8,c9,c7,d3,d2,a0,c0,c6],0x105a000000000007e000000000000000000000000),
([c5,c8,e4,c7,d3,d2,a0,c0,c6],0x100000000000003d000004e00002eb00000000000000),
([c5,c8,d4,c7,d2,b0,d6,c0,c6],0x1000000000000000000000000000000000000),
([c5,c8,d4,c7,d8,d2,a0,c0,c6],0x10000000000000000000000000000300000000),
([c5,c8,e7,c9,d2,b0,a0,c0,c6],0x105a000000000000000000000000000300000000),
([c5,c8,d4,c9,d2,b0,a0,c0,c6],0x105a00000000000000001e000604e0000000300000000),
([c5,c8,e7,c7,d2,b0,a0,c0,c6],0x105a00000000000000000000000000019d00000000),
([c5,c8,d4,e4,d2,b0,a0,c0,c6],0x10000003d0000000000000004e039e00000000000000),
([e3,c8,d4,c7,d2,b0,a0,c0,c6],0x10000003d0000000000000305e000000003900000000),
([c5,c8,R0,c7,d2,b0,a0,c0,c6],0x10000003d000000000000000000000019d00000000),
([c5,c8,f7,c7,d2,b0,a0,c0,c6],0x10000003d000000000000000000000019d00000000),
([c5,d4,c7,j5,d2,b0,a0,c0,c6],0x10000003d0000000000000002af000000000000000),
([c5,d4,c7,d0,d2,b0,a0,c0,c6],0x10000003d000001d0000000000000000000000000),
([c5,c7,s3,d0,d2,b0,a0,c0,c6],0x10000003d000001d000000000000000002af00000000),
([c5,c7,d0,h7,d2,b0,a0,c0,c6],0x1000000000580001e00000000000000000000001a00),
([c5,c7,d0,d3,d2,b0,a0,c0,c6],0x10000000001b0000001b01d0000000000000000001a00),
([c5,c8,d4,c7,b0,m8,a0,c0,c6],0x100000000000000000000000000001900000000),
([c5,c8,c7,d2,b0,s6,a0,c0,c6],0x1000000000000000000000000019d00000000000),
([c5,c8,c7,d3,d2,v0,a0,c0,c6],0x10000000000000000003d000000000000000000),
([c5,c8,c7,d2,b0,E4,a0,c0,c6],0x10000000003d000000000000000000000000000),
([c5,c8,c7,d3,d2,y8,a0,c0,c6],0x100000000000000000000000000000000002ab00),
([c5,c7,d0,d2,b0,e5,a0,c0,c6],0x105a00000000000001ea0000000000000000000000),
([c5,c7,d0,d2,b0,d6,a0,c0,c6],0x1000000000000000000000000000000001a0000),
([c5,c7,d0,d2,b0,a0,C9,c0,c6],0x10000000001a03d000058001ca00000000000000000000),
([c5,c8,d4,c7,d3,b0,d1,c0,c6],0x10000000000002cd0000006000000000000000000),
([c5,c8,l5,c7,b0,a0,d1,c0,c6],0x100000000000000000000000000000000000690),
([c5,c8,d4,c7,b0,a0,k4,c0,c6],0x100000000000000000000000000001900000000),
([c5,c8,d4,c7,b0,a0,o5,c0,c6],0x100000000000000000000000000003900000000),
([c5,c7,d0,d3,b0,a0,d1,c0,c6],0x10000001b0000000100007f01d000000000000000000),
([c5,c8,c7,h9,b0,a0,d1,c0,c6],0x100000020300003001f000000000000000000006906900),
([c5,c8,c7,b0,f3,a0,d1,c0,c6],0x1000030020002ee00300000000000000000000069069000),
([c5,c7,d0,b0,i3,a0,d1,c0,c6],0x1000000000000000001ba01d000000000000000000),
([c5,c7,d0,d2,b0,a0,c0,c6,g7],0x100000001a0003d0000580001ca0000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D7 : List StD := ([
([c5,c8,c9,b0,f5,d1],0x101c03a000005b00003a003a00),
([c5,c8,c9,g0,a0,d1],0x104028000007d0000300300),
([c5,D6,c9,b0,a0,c6],0x100038e03a038e0000000000),
([e3,d4,d5,b0,a0,c6],0x102a0006b02a005e0003c02a02a002a02a),
([c5,d0,b0,a0,k1,c6],0x100001c01c060060000288000),
([c5,F5,b0,a0,e9,c6],0x103f060603a000100000000),
([c5,d5,b0,a0,e9,c6],0x103f06003a000100000000),
([s5,d0,b0,a0,e9,c6],0x103a02880000000000000),
([e3,d0,b0,a0,e9,c6],0x103f05e0000003f0000000),
([c5,d5,b0,g9,c0,c6],0x105b0605b03a0001000005b000),
([c5,e0,b0,f5,c0,c6],0x105b0003a00005b00005b003a0),
([e3,d0,b0,g9,c0,c6],0x105b05e0000005b0000000),
([c5,d0,b0,f5,c0,c6],0x105b0003a00005b00005b003a0),
([c5,y1,b0,a0,c0,c6],0x10000400000000000),
([e3,d5,b0,a0,c6,i9],0x10005e00005010000000),
([c5,c8,c7,d3,d2,e5,d1],0x104002ba000005a0007e000305a0000300),
([c5,c8,c7,h7,b0,e5,d1],0x10400000000001b90000000000),
([c5,c8,e7,c9,b0,d6,d1],0x100000001c00003a80000000000),
([c5,c8,d4,c9,b0,d6,d1],0x1000000000000000000000),
([c5,c8,e7,c7,b0,d6,d1],0x1000000000000000000000),
([c5,c8,f2,c9,d2,a0,d1],0x1000000028003001990000000000),
([c5,c8,d7,c9,d2,a0,d1],0x1000000028003001990000000000),
([c5,c8,c9,c7,b0,f5,d1],0x1000000000005b0000000000),
([c5,c8,c9,c7,g0,a0,d1],0x1000000000007d0000000000),
([c5,c8,c9,d3,d2,a0,d1],0x104003028003005a0007e000305a004900300),
([c5,c8,c9,h7,b0,a0,d1],0x104000500000001b90000000000),
([c5,c8,c9,g0,b0,a0,d1],0x1003002800000007d00000003000),
([c5,c7,d5,d2,b0,a0,d1],0x100107f05000001003a07f010101e0001ba000),
([c5,c9,e0,d2,b0,a0,d1],0x100105a05000100003a05a0010000000),
([c5,c9,d0,d2,b0,a0,d1],0x100105a05000100003a05a0010000000),
([c5,d7,c7,d9,d2,a0,c0],0x10000100000000000000000),
([c5,c7,v7,d9,d2,a0,c0],0x10000100000000000000000),
([c5,c7,d9,d3,d2,a0,c0],0x10003d0001a01d01d00001d01d002eb00001d01d0),
([c5,c7,d9,d8,d2,a0,c0],0x1001cd000018d018d0001a018d02bd01a0018d018d00001a0),
([c5,c7,n0,d2,b0,a0,c0],0x10018d01d0000010101018d01d0101018d018d001d0010),
([c5,c9,j6,d2,b0,a0,c0],0x10018d0000018d00101800001018d018d000010),
([c5,c7,j6,d2,b0,a0,c0],0x10018d01d000018d00390018d01d0019d019d03900001a0),
([c5,d4,d9,d2,b0,a0,c0],0x1002bd01d0028a001d001d0000039a01d000001d0),
([c5,c9,d9,d2,b0,a0,c0],0x10018d0000018d001000001018d018d000010),
([e3,c7,d9,d2,b0,a0,c0],0x10018d0000018d000018d00000000010),
([c7,d9,o8,d2,b0,a0,c0],0x1001a01d0000100001001a01f00101d001a00489),
([c5,c8,c7,d2,m8,a0,d1],0x1001ab00001b8000001b8000003b01ab03b03b01ab01ab),
([c5,c8,c9,b0,w9,a0,d1],0x100000049000000000000000),
([c5,c8,c9,d2,i3,a0,d1],0x1000000000001b800000490004900),
([c5,c7,d9,b0,w9,a0,c0],0x1000000000000000000000),
([c5,c7,d9,d2,i3,a0,c0],0x1001db000001d00000000000000),
([c5,c8,c9,b0,Q7,a0,d1],0x1000049040490000029c00001000000),
([c5,c8,c9,b0,u4,a0,d1],0x10000100000002c800000000030),
([c5,c8,c7,b0,u4,a0,d1],0x10000100000002c800000000030),
([c5,c8,c9,b0,y6,a0,d1],0x100000049000000000000000),
([c5,d9,d2,b0,y8,a0,c0],0x100101d01a01d000000100000000001a),
([c5,c7,d5,b0,S1,a0,c0],0x100100000001000000000000),
([c5,c7,d9,d2,P3,a0,c0],0x10010000010000101d000000001a0),
([c5,c7,d0,b0,e5,d6,d1],0x1000000000000000000000),
([c5,c8,c9,b0,f5,a0,d1],0x101c01c0000000005b0000000000),
([c5,c7,d5,b0,d6,a0,d1],0x1002a0000000000000000000),
([c5,c9,e0,b0,d6,a0,d1],0x1000000000000000000000),
([c5,c9,d0,b0,d6,a0,d1],0x1000000000000000000000),
([c5,c8,c9,b0,a0,v3,d1],0x10000030000000000000000),
([c8,c7,b0,e5,d6,g5,d1],0x1000000000000000000000),
([c8,c9,b0,d6,a0,g5,d1],0x1000000000000000000000),
([c5,c7,d9,b0,a0,v3,c0],0x1000001a0000000000000000),
([c5,c8,c9,b0,a0,Q8,d1],0x1000000000000000000000),
([c5,c8,c9,b0,a0,z6,d1],0x1005800000000048b0000000000),
([c5,c8,c9,b0,a0,y7,d1],0x1000000000000000000000),
([c5,c8,c9,b0,a0,x4,d1],0x100000490000000000000000),
([c5,c7,d9,b0,a0,x4,c0],0x1000000000000000000000),
([c5,c8,c7,d2,f3,d1,c0],0x100001f80001f800001f801f800003b03b01ab03b01ab01ab),
([c5,c8,c7,b0,d6,d1,f4],0x1000000400000019c000000000),
([c5,c8,R3,b0,d6,d1,c0],0x1000000000000000000000),
([c5,c8,f7,b0,d6,d1,c0],0x1000000000000000000000),
([c8,c7,e8,d2,a0,d1,c0],0x1000019a0001ab19a000019a0000019a019a00001),
([c5,d4,d0,b0,d6,d1,c0],0x1000000000000000000000),
([c8,c7,d2,e6,a0,d1,c0],0x1000401ab19b001ab019b0001ab019b0000019b019b0000),
([c5,c7,b0,u6,a0,d1,c0],0x1000000000001b9000001b900000),
([e3,d4,c7,d5,b0,a0,c6],0x1000000000005e0000000000),
([e3,e4,c7,d5,b0,a0,c6],0x1000000000000000000000),
([e3,c7,H8,d5,b0,a0,c6],0x1001001000100000000000000),
([e3,c7,H9,d5,b0,a0,c6],0x100006b00058000000003c002a0002a0),
([e3,c7,s3,d5,b0,a0,c6],0x100000005e000000002a000000),
([e3,c7,n0,d5,b0,a0,c6],0x10010006b01002a10100106b002e02e000002910),
([e3,d4,d5,d0,b0,a0,c6],0x100007800000005e0000000000),
([e3,c7,d5,d9,b0,a0,c6],0x100000000002e00780002e000000),
([c5,c7,d5,d3,d8,a0,c6],0x1068000002a00001f900000000000),
([e3,c7,d5,a25,b0,a0,c6],0x100001fa02a00000002a007c07c02e900000),
([e3,c7,d5,P0,b0,a0,c6],0x1000078000000002a00507c000000),
([e3,c7,d5,d3,b0,a0,c6],0x102a000100000000000000000),
([c5,c7,d5,d8,d2,a0,c6],0x10000000100001a07f01a001e000000),
([c5,d4,d5,d8,b0,a0,c6],0x1007f0000000001c0000000000),
([c5,c7,d5,t9,b0,a0,c6],0x10000000000000001e000000),
([e3,c7,d5,d2,b0,a0,c6],0x1000002a0010010000001e000000),
([c5,c7,d5,b0,m8,a0,c6],0x100002dd0001d0000004c004c000000),
([c5,c7,d5,d8,P1,a0,c6],0x1001a000001f900000000000000),
([e3,c7,d5,b0,d6,a0,c6],0x102a000000000000000002a000),
([c5,c7,d5,b0,a0,C2,c6],0x1000003800000001ea02a001a8002a02a002a0),
([c5,c8,c9,d2,a0,d1,D4],0x1003000000001049019e0001000000),
([c5,c7,d5,b0,a0,C7,c6],0x1000000000000000000000),
([c5,c8,c7,d3,F1,f4,c6],0x100002c01f902003e00049803e002c06800188002c00),
([c5,c8,c7,d3,d8,f4,c6],0x100018802c01f902003e00018b018b002c06800188002c00),
([c5,c8,f7,d3,d8,c0,c6],0x1000000000002ec0000000000),
([c5,d4,d0,d3,d8,c0,c6],0x1000000000001c0000000000),
([c5,c8,c7,d3,b0,k1,c6],0x1001c01c01c00001c0060606001c06001c001c00),
([c5,c8,c7,d3,d2,f4,c6],0x1040000020040003ad03ad002c03d004e002c00),
([c5,c8,j7,d3,b0,f4,c6],0x1040403e0403e00004058048f03e01fc04058002d00400),
([c5,c8,c9,d3,b0,f4,c6],0x100403e04018b0002d04058018b018b01fc04058002d00400),
([c5,c8,c7,h7,b0,f4,c6],0x104002c002c0004002c03ab03ab002c058004e002c00),
([c5,c8,f7,d3,d2,c0,c6],0x1040000020040003ac03ac002c03d004e002c00),
([c5,c8,j7,d3,b0,c0,c6],0x104040000000002ec0000000000),
([c5,c8,f7,h7,b0,c0,c6],0x10000000000048e0000000000),
([c5,c8,y0,d3,b0,c0,c6],0x10040000000002ec0000000000),
([c5,c7,d0,d3,b0,f4,c6],0x1003d0680580001ca058004b06058000001b006800),
([c5,d4,d0,d3,d2,c0,c6],0x10000001b03d0003d01c0063d00003d0000),
([c5,d4,d5,d3,b0,c0,c6],0x107f0000001d00001c00000002a000),
([c5,e7,e0,d3,b0,c0,c6],0x1000000000001c0000000189000),
([c5,d4,e0,d3,b0,c0,c6],0x1003d000001d00001c0000000000),
([c5,d4,d0,h7,b0,c0,c6],0x100000006b00001c0000000000),
([c5,e7,d0,d3,b0,c0,c6],0x1000000000001c00000001c9000),
([c5,d4,d9,d3,b0,c0,c6],0x1001d3d006b00001d01d01d000001d00001d01d0),
([c5,d4,i0,d3,b0,c0,c6],0x1003d0000039d00000000000000),
([e3,d4,d0,d3,b0,c0,c6],0x1003d0000000001c0000000000),
([c5,c7,y9,d3,b0,c0,c6],0x1003d0000000000000000000),
([c5,f7,A4,d3,b0,c0,c6],0x1003d000001d000060000000000),
([c5,f7,d0,d3,b0,c0,c6],0x1003d000001d000060000000000),
([c5,c8,c9,b0,d6,d1,D5],0x100000040005800019c000000000),
([c8,c7,d3,h9,f3,c0,c6],0x1006802b000002c900002b0380001f01f001f019038),
([c5,c8,c9,b0,f3,d1,c6],0x1000049000000001aa0000049004900),
([c5,c8,c7,b0,f3,F3,c6],0x100000019f0000002de0000019f0019f00),
([c5,c8,c9,d2,f3,c0,c6],0x101f8000000000004c00000700700),
([c5,c8,R5,b0,f3,c0,c6],0x10000001dc0000003fd000001dc001dc00),
([c5,x5,d0,b0,f3,c0,c6],0x1000000000000000000000),
([c5,c7,d5,b0,f3,c0,c6],0x101ba001aa00001d000004c0004c000000),
([c5,c9,e0,b0,f3,c0,c6],0x1000000004c0000000001ae004c00),
([c5,d4,d0,b0,f3,c0,c6],0x1000000000000000000000),
([c5,c7,d0,d2,f3,c0,c6],0x1000000000000000000000),
([c5,c9,d0,b0,f3,c0,c6],0x1000000004c0000000000000),
([c5,c7,d9,b0,f3,c0,c6],0x1000000001d0000000000000),
([c8,d4,c7,b0,o6,c0,c6],0x100003d002000001c0000000000),
([c8,c7,d3,b0,e6,f4,c6],0x1000402c02c0202c02c900004001da003aa03aa003a902c068),
([c8,f7,d3,b0,e6,c0,c6],0x100002c002000000000048c00000),
([d4,d0,d3,b0,e6,c0,c6],0x100000038000001d000001c0038000),
([c5,c7,d3,b0,g6,f4,c6],0x10040402c02c002c048d0000404b00006d0002c0),
([c5,f7,d3,b0,g6,c0,c6],0x1004002c00000000000000000),
([c5,c8,c9,b0,w2,d1,c6],0x1000404900000001eb01eb04001000000),
([c5,c8,c9,b0,u7,c0,c6],0x10100000000002bb0000000000),
([c5,c8,c7,b0,u7,c0,c6],0x10100000000002bb0000000000),
([c5,c9,e0,b0,w2,c0,c6],0x101000000100000000000000),
([c5,c9,d0,b0,w2,c0,c6],0x101000000100000000000000),
([c5,c8,c9,b0,q5,d1,c6],0x100004900000000000000000),
([c5,d0,d2,b0,s6,c0,c6],0x10100001a0000001a01000000000),
([c5,c8,e7,b0,E5,c0,c6],0x106b0000001c000039c0000000000),
([c5,c8,d4,b0,E5,c0,c6],0x100000001c000039c0000000000),
([c5,c7,d5,b0,S0,c0,c6],0x101000000100000000000000),
([c5,c9,b0,w2,a2z,c0,c6],0x104040000000000000000000),
([c5,d4,d3,b0,I1,c0,c6],0x100003d000000060000000000),
([c5,c8,c9,h9,a0,d1,c6],0x10000300000000000000000),
([c5,c7,d5,h9,a0,c0,c6],0x10000038000001f001dd02a001dd002a02a002a0),
([c5,c9,e0,h9,a0,c0,c6],0x1000000001dd006f00000001890000),
([c5,c9,d0,h9,a0,c0,c6],0x1000000001dd0000000001c90000),
([c5,c7,d9,h9,a0,c0,c6],0x100001a0000001f00000000000),
([c5,c8,c9,R4,a0,d1,c6],0x100003028003a0600007a000000000),
([c5,c8,c9,b0,f5,d1,c6],0x100003a00000005b05b000000000),
([c5,c8,c9,b0,g9,d1,c6],0x100003a00000000000000000),
([c5,c8,c9,g0,a0,d1,c6],0x10000300000007d07d000000000),
([c5,c8,c9,m6,a0,d1,c6],0x10000300000000000000000),
([z5,c8,c9,b0,a0,d1,c6],0x10000490048a0000029b029b00010000490049),
([C4,c8,c9,b0,a0,d1,c6],0x100004900000000000000000),
([c5,c8,c9,i7,a0,d1,c6],0x10000300000000000000000),
([m0,c8,c9,b0,a0,d1,c6],0x100004900000000000000000),
([s5,c8,c9,b0,a0,d1,c6],0x1000049000000000001000000),
([R1,c8,c9,b0,a0,d1,c6],0x100004900000000000000000),
([c5,c8,j7,b0,a0,d1,c6],0x100004004000000000000000),
([R2,c8,c9,b0,a0,d1,c6],0x1000049004901c00000000000000),
([j1,c8,c9,b0,a0,d1,c6],0x100004900000000000000000),
([C6,c8,c9,b0,a0,d1,c6],0x100004900000000000000000),
([p8,c8,c9,b0,a0,d1,c6],0x10000490049000000000000000),
([c5,Q5,c9,b0,a0,d1,c6],0x100004900000000000000000),
([c5,B8,c9,b0,a0,d1,c6],0x100004900000000000000000),
([c5,t7,c9,b0,a0,d1,c6],0x10000490003a000000000000490490),
([c5,c8,c9,b0,a0,N5,c6],0x1000000000000000000000),
([c5,c8,c9,b0,a0,N6,c6],0x1000000000000000000000),
([c5,c8,c9,b0,a0,H7,c6],0x100000049000000000000000),
([j2,c8,c9,b0,a0,k4,c6],0x100000000000000029000006f0),
([k0,c8,c9,b0,a0,k4,c6],0x1000000000000000000000),
([c8,c7,u3,b0,a0,d1,c6],0x100002800000000000018f018f00001),
([c8,c9,k3,b0,a0,d1,c6],0x100003000000000000018f0000),
([c8,c9,e8,b0,a0,d1,c6],0x100003000000000000018f0000),
([c8,c9,n4,b0,a0,d1,c6],0x10000300000000000000000),
([c8,c9,f9,b0,a0,d1,c6],0x10000300000000000000000),
([c5,c9,t0,b0,a0,d1,c6],0x10000300000000000000000),
([c5,c9,j4,b0,a0,d1,c6],0x10000300000000000000000),
([c5,c7,I5,b0,a0,d1,c6],0x10000300000000000000000),
([c5,c9,z2,b0,a0,d1,c6],0x10000300000000000000000),
([c5,c9,j5,b0,a0,d1,c6],0x10000300000000000000000),
([c5,d4,d5,b0,a0,d1,c6],0x100007f007f00000060003c000000),
([c5,c9,n0,b0,a0,d1,c6],0x10000100000001010005000000),
([c5,e7,e0,b0,a0,d1,c6],0x100005a00000000000000000),
([c5,c9,j6,b0,a0,d1,c6],0x10000100000000000000000),
([c5,c9,s4,b0,a0,d1,c6],0x10000100000000000000000),
([c5,e7,d0,b0,a0,d1,c6],0x100005a000000006000000000),
([c5,c9,d9,b0,a0,d1,c6],0x10000100000000000000000),
([c5,c9,i0,b0,a0,d1,c6],0x10000100000000000000000),
([c5,c8,c9,b0,a0,P9,c6],0x1000000000000000000000),
([c5,c8,c7,b0,d6,k1,c6],0x10000001c000006000000780000),
([c5,c8,j7,b0,a0,k1,c6],0x10000001c0000006000001c0000),
([c5,c8,c9,b0,a0,k1,c6],0x10000001c0000006c000001c0000),
([J5,c8,c7,b0,a0,k1,c6],0x1007800001c001c0005e05e0005e028900289000),
([e3,c8,c7,b0,a0,k1,c6],0x1007800001c001c0006c06c0005e002890289000),
([c5,c8,c9,b0,f5,e9,c6],0x1000000000000000000000),
([c5,c8,c7,b0,f5,e9,c6],0x1000000000000000000000),
([c5,c8,c9,g0,a0,e9,c6],0x1000000000000000000000),
([s5,c8,c9,b0,a0,e9,c6],0x1000000000000000399000000),
([j1,c8,c9,b0,a0,e9,c6],0x1000000000000000000000),
([c5,c8,c7,g0,a0,e9,c6],0x1000000000000000000000),
([c5,c8,c9,b0,a0,I7,c6],0x100000000000018a000000000),
([e3,c8,c7,b0,a0,I7,c6],0x1000028000000018a018a0001000000),
([c5,c8,c9,d2,a0,o5,c6],0x1019e00000000004c04c000000000),
([c5,c8,c7,b0,a0,F3,c6],0x100000019f0000001bc0000019f0019f00),
([c5,c8,j7,b0,d6,f4,c6],0x100000040000019c0000000000),
([c5,c8,c9,b0,d6,f4,c6],0x100000040000019c0000000000),
([c5,c8,c7,b0,p7,f4,c6],0x100000019f0000002de0000019f0000),
([c5,c8,j7,b0,d6,c0,c6],0x1000000000000000000000),
([c5,c8,y0,b0,d6,c0,c6],0x1000000000000000000000),
([c5,c8,c9,g0,f5,c0,c6],0x1000000000000000000000),
([j1,c8,c9,b0,f5,c0,c6],0x1000000000000000000000),
([c5,c8,c9,b0,f5,c0,c6],0x1000000000000000000000),
([c5,c8,c7,g0,f5,c0,c6],0x1000000000000000000000),
([j1,c8,c7,b0,f5,c0,c6],0x1000000000000000000000),
([c5,c8,c7,b0,f5,c0,c6],0x1000000000000000000000),
([c5,c8,c7,b0,a20,c0,c6],0x1000000000000000000000),
([c5,c8,c9,J4,a0,c0,c6],0x101bb000000000001bb000001bb0000),
([c5,c8,c9,E3,a0,c0,c6],0x10000000000001bb000001bb0000),
([j1,c8,c9,g0,a0,c0,c6],0x1000000000000000000000),
([c5,c8,c9,g0,a0,c0,c6],0x1000000000000000000000),
([c5,c8,f7,b0,p7,c0,c6],0x1000000000000000000000),
([c5,c8,c7,b0,a23,c0,c6],0x10000000000001bc000003980039800),
([c5,c8,c7,b0,a2r,c0,c6],0x1000000000000000000000),
([e3,c8,c7,E3,a0,c0,c6],0x1000000001bb0001bb01bb0005e000000),
([c5,c8,c7,J4,a0,c0,c6],0x101bb000000000001bb000001bb0000),
([j1,c8,c7,g0,a0,c0,c6],0x1000000000000000000000),
([c5,c8,c7,g0,a0,c0,c6],0x1000000000000000000000),
([c5,c8,c7,a1Z,a0,c0,c6],0x1000000000000000000000),
([c5,c8,R5,b0,a0,c0,c6],0x10000001dc0000001bc000001dc001dc00),
([c5,c8,a22,b0,a0,c0,c6],0x10000000000001bc0000038f0038f00),
([c5,a2u,c9,b0,a0,c0,c6],0x1000000000000000000000),
([c5,N4,c9,b0,a0,c0,c6],0x10000000000000005000000),
([c5,H6,c9,b0,a0,c0,c6],0x100000000000000029000000),
([c5,c7,d5,b0,a0,k4,c6],0x100000000000001fa004d02904d002900),
([c5,c9,e0,b0,a0,k4,c6],0x100000000290000000004d002900),
([c5,c9,d0,b0,a0,k4,c6],0x100000000290000000004d002900),
([c8,c7,a26,b0,a0,c0,c6],0x10000300000000000000000),
([c8,c7,e8,b0,a0,f4,c6],0x10000002c0040000000001da0000),
([c8,c7,u3,d2,a0,c0,c6],0x10280000000000019a000019a019a00001),
([c8,c9,k3,d2,a0,c0,c6],0x1019a000000019a00000000019a0000),
([c8,c7,O6,d2,a0,c0,c6],0x1019a0000000790000000000000),
([c8,c7,a27,b0,a0,c0,c6],0x1000000000000000000000),
([c8,c9,e8,d2,a0,c0,c6],0x1019a000000019a00000000019a0000),
([c8,c7,S6,i7,a0,c0,c6],0x1000000002b0000000001da0000),
([c8,c7,e8,i7,a0,c0,c6],0x1000000002b0000000001da0000),
([c8,c7,a2o,b0,a0,c0,c6],0x10000002c002b0000000001da0000),
([c8,f7,S6,b0,a0,c0,c6],0x1000000000000000000000),
([c8,f7,e8,b0,a0,c0,c6],0x1000000000000000000000),
([c8,c7,a28,b0,a0,c0,c6],0x1000000000000000000000),
([c8,c7,f9,b0,a0,f4,c6],0x100000068000000000000000),
([c8,c7,v8,b0,a0,c0,c6],0x1000000000000000000000),
([c8,c7,f9,i7,a0,c0,c6],0x1000000000000000000000),
([c8,c7,a1X,b0,a0,c0,c6],0x1000000000000000000000),
([c8,c7,a1Y,b0,a0,c0,c6],0x1000000000000000000000),
([c8,f7,f9,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c7,a2p,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c9,a2y,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c9,x7,b0,a0,c0,c6],0x10000000000000005000000),
([e3,c7,x7,b0,a0,c0,c6],0x1000000000000000000000),
([c7,e8,I2,b0,a0,c0,c6],0x1000030002b00000000000000),
([c9,k3,t0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,e8,j4,d2,a0,c0,c6],0x1030000000300003000000000),
([c7,u3,j4,b0,a0,c0,c6],0x102800030002b00000000000000),
([c7,e8,x7,b0,a0,c0,c6],0x1000000002b00002b000000000),
([c9,e8,j4,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c7,d5,b0,a0,o5,c6],0x1000010000000007f004c000000),
([c5,c9,e0,b0,a0,o5,c6],0x1000000004c0000000000000),
([c5,c9,d0,b0,a0,o5,c6],0x1000000004c0000000000000),
([c5,c7,a2s,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c9,a2A,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c9,z1,b0,a0,c0,c6],0x10000000000000005000000),
([e3,c7,z1,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c7,d0,b0,d6,f4,c6],0x100000058019c0580000000001b0000),
([c5,c7,S3,b0,a0,f4,c6],0x10058000680580002a00602ad02a002ad002a0000),
([c5,c7,d5,b0,a0,f4,c6],0x1005800038058002a02a00601ea02a005f002a0000),
([c5,j7,J7,b0,a0,f4,c6],0x100000058002ad0000000001890000),
([c5,c9,e0,b0,a0,f4,c6],0x100000058001ea0000000001890000),
([c5,j7,d0,b0,a0,f4,c6],0x100000058002ad0000000001c90000),
([c5,c9,d0,b0,a0,f4,c6],0x100000058001ea0000000001c90000),
([c5,c7,d9,b0,a0,f4,c6],0x10019c001ca001ca0000000001df000000),
([c5,d4,d5,b0,d6,c0,c6],0x1000000000001c0000002a0000),
([c5,e7,e0,b0,d6,c0,c6],0x1000000000000000000000),
([c5,d4,e0,b0,d6,c0,c6],0x1000000000000000000000),
([c5,e7,d0,b0,d6,c0,c6],0x1000000000000000000000),
([c5,d4,d9,b0,d6,c0,c6],0x1000028a006b000000000000000),
([c5,d4,i0,b0,d6,c0,c6],0x1000000000000000000000),
([e3,d4,d0,b0,d6,c0,c6],0x1000000000007800000001b000),
([c5,c7,y9,b0,d6,c0,c6],0x1000000000000000000000),
([c5,f7,A4,b0,d6,c0,c6],0x1000000000000000000000),
([c5,f7,d0,b0,d6,c0,c6],0x1000000000000000000000),
([c5,d4,d0,b0,v6,c0,c6],0x1000000001fb0000000001b0000),
([c5,c9,e0,b0,f5,c0,c6],0x1000000000000000000000),
([c5,c7,e0,b0,f5,c0,c6],0x1000000000000000000000),
([c5,c9,d0,b0,f5,c0,c6],0x1000000000000000000000),
([c5,c7,d0,b0,f5,c0,c6],0x1000000000000000000000),
([c5,l5,d5,b0,a0,c0,c6],0x101ba003fc00001d000004c0004c000000),
([c5,D7,e0,b0,a0,c0,c6],0x1000000004c0000000001ae004c00),
([c5,x5,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,l5,d0,d2,a0,c0,c6],0x1000000000000000000000),
([c5,D7,d0,b0,a0,c0,c6],0x1000000004c0000000000000),
([c5,l5,d9,b0,a0,c0,c6],0x1000000001d0000000000000),
([c5,c7,d5,b0,J1,c0,c6],0x10100000000000000002bf0000),
([c5,c7,d0,b0,J1,c0,c6],0x1000000000000000000000),
([c5,d4,n0,b0,a0,c0,c6],0x100001d001d0000000006000000),
([c5,d4,E7,b0,a0,c0,c6],0x1000000000000000000000),
([c5,x2,d5,b0,a0,c0,c6],0x1000000000000000002a0000),
([c5,k2,d5,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c7,d5,J0,a0,c0,c6],0x10100000000000000002bf0000),
([a2f,c7,d5,b0,a0,c0,c6],0x101000000100000000000000),
([c5,c7,d5,i7,a0,c0,c6],0x10000038000000607a02a007a002a0000),
([m0,c7,d5,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c7,a2a,b0,a0,c0,c6],0x100000380000029001ac02bc0002901ac002900),
([c5,c7,a2h,b0,a0,c0,c6],0x100001000000004c01d0000000290),
([c5,c7,S3,b0,a0,c0,c6],0x1000000000000000002a0000),
([c5,f7,a2G,b0,a0,c0,c6],0x10000000000060000002a0000),
([c5,f7,d5,b0,a0,c0,c6],0x10000000000060000002a0000),
([a2g,c7,d5,b0,a0,c0,c6],0x1000000000000000000000),
([p8,c7,d5,b0,a0,c0,c6],0x10000000000002ac02a002ac000000),
([c5,d4,d0,b0,p7,c0,c6],0x1000000000000000000000),
([c5,e7,j6,b0,a0,c0,c6],0x1000000000000000000000),
([c5,e7,s4,b0,a0,c0,c6],0x1000000000000000000000),
([c5,d4,j6,b0,a0,c0,c6],0x100001d001d0000000006000000),
([c5,D8,e0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,E6,e0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c9,e0,g0,a0,c0,c6],0x1000000000000000000000),
([c5,c7,e0,g0,a0,c0,c6],0x1000000000000000000000),
([z5,c9,e0,b0,a0,c0,c6],0x101000000100000000000018906f0),
([c5,c9,e0,i7,a0,c0,c6],0x1000000007a0000000001890000),
([m0,c9,e0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c9,a2b,b0,a0,c0,c6],0x1000000001ac0000000001ac002900),
([c5,c9,a2w,b0,a0,c0,c6],0x1000000004c0000000001ae0000),
([c5,c9,a2x,b0,a0,c0,c6],0x1000000000000000000000),
([c5,j7,J7,b0,a0,c0,c6],0x1000000000000000000000),
([c5,j7,e0,b0,a0,c0,c6],0x1000000000000000000000),
([j1,c9,e0,b0,a0,c0,c6],0x1000000000000000000000),
([p8,c9,e0,b0,a0,c0,c6],0x10000001ae002ac0000000001890000),
([c5,e7,d9,b0,a0,c0,c6],0x1000000000000000000000),
([c5,e7,i0,b0,a0,c0,c6],0x1000000000000000000000),
([e3,d4,d9,b0,a0,c0,c6],0x1000000000000000000000),
([c5,d4,x6,b0,a0,c0,c6],0x100000038002bc0000000002e80000),
([e3,d4,i0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,d4,E1,b0,a0,c0,c6],0x1000000001d0000000000000),
([c5,D8,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,x2,d9,b0,a0,c0,c6],0x100001a00000000000000000),
([c5,E6,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,k2,d9,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c7,E1,d2,a0,c0,c6],0x101000000010000000000000),
([c5,c9,d0,g0,a0,c0,c6],0x1000000000000000000000),
([c5,c7,d0,g0,a0,c0,c6],0x1000000000000000000000),
([j2,c7,x6,b0,a0,c0,c6],0x10000000029000029000000000),
([c5,c7,d0,J0,a0,c0,c6],0x1000000000000000000000),
([z5,c9,d0,b0,a0,c0,c6],0x101000000100000000000000),
([c5,c9,d0,i7,a0,c0,c6],0x1000000007a0000000001c90000),
([m0,c9,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c9,x6,b0,a0,c0,c6],0x1000000001ac0000000001ac002900),
([c5,c9,E1,b0,a0,c0,c6],0x1000000004c0000000000000),
([c5,c9,y9,b0,a0,c0,c6],0x1000000000000000000000),
([c5,j7,A4,b0,a0,c0,c6],0x1000000000000000000000),
([c5,j7,d0,b0,a0,c0,c6],0x1000000000000000000000),
([j1,c9,d0,b0,a0,c0,c6],0x1000000000000000000000),
([p8,c9,d0,b0,a0,c0,c6],0x1000000002ac0000000000000),
([c5,c7,d9,i7,a0,c0,c6],0x100001a000000000001ce000000),
([c5,c7,d0,I8,a0,c0,c6],0x1000000007a0000000007a0000),
([m0,c7,d9,b0,a0,c0,c6],0x1000000000000000000000),
([c5,f7,d9,b0,a0,c0,c6],0x100001d001d0000000006000000),
([p8,c7,d9,b0,a0,c0,c6],0x1000000000000000000000),
([e3,c7,R7,b0,a0,c0,c6],0x1000000001ac00001ac02e800000000),
([e3,c7,x6,b0,a0,c0,c6],0x1000000001ac00001ac02e800000000),
([c5,c7,a21,b0,a0,c0,c6],0x1000000000000000000000),
([c5,c7,a24,b0,a0,c0,c6],0x1000000002df0000000000000),
([c5,c7,R7,b0,a0,c0,c6],0x1000000000000000000000),
([k0,c7,x6,b0,a0,c0,c6],0x100000000290000000000000),
([c5,c7,a2l,b0,a0,c0,c6],0x100000000100000000010000),
([c5,c7,a2m,b0,a0,c0,c6],0x10000000000000000039b0000),
([c5,c7,a2n,b0,a0,c0,c6],0x1000000000000000000000),
([c5,y0,a2F,b0,a0,c0,c6],0x1000000000000000000000),
([c5,y0,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,e8,d5,b0,a0,c0,c6],0x1010001000100000000000000),
([c9,k3,e0,b0,a0,c0,c6],0x1000000000000000000000),
([c9,e8,e0,b0,a0,c0,c6],0x1000000000000000000000),
([d4,z0,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,e8,d0,d2,a0,c0,c6],0x1010000000100001000000000),
([c7,u3,d0,b0,a0,c0,c6],0x101000100010000000000000029),
([c9,k3,d0,b0,a0,c0,c6],0x1000000000000000000000),
([d4,e8,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,e8,d9,b0,a0,c0,c6],0x100000000100001000000000),
([c9,e8,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,f9,E7,b0,a0,c0,c6],0x1000000000000000000000),
([c7,f9,d5,b0,a0,c0,c6],0x1000000000000000000000),
([c5,E0,e0,b0,a0,c0,c6],0x1000000002ea0000000001890000),
([c9,n4,s4,b0,a0,c0,c6],0x1000000000000000000000),
([c9,n4,e0,b0,a0,c0,c6],0x1000000000000000000000),
([c9,f9,e0,b0,a0,c0,c6],0x1000000000000000000000),
([d4,z4,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,E0,d0,b0,a0,c0,c6],0x1000000002ea0000000000000),
([c7,z8,i0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,z8,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c9,n4,d0,b0,a0,c0,c6],0x1000000000000000000000),
([d4,f9,i0,b0,a0,c0,c6],0x1000000000000000000000),
([d4,f9,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,v8,i0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,v8,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c9,f9,i0,b0,a0,c0,c6],0x1000000000000000000000),
([c9,f9,d0,b0,a0,c0,c6],0x1000000000000000000000),
([c5,d9,y1,b0,a0,c0,c6],0x100001d001d0000000040000000),
([c5,d0,d3,b0,a0,e9,c6],0x1006001c00000000000000000),
([c5,d0,z9,b0,a0,e9,c6],0x100001a00000000000000000),
([c5,d0,d8,b0,a0,e9,c6],0x100001a000000005000000000),
([c5,d0,d2,b0,a0,e9,c6],0x103a00001a01c0000003a000000000),
([c7,d0,R9,b0,a0,c0,c6],0x101000100000001000000000290),
([c7,d5,a2e,b0,a0,c0,c6],0x1010001000000010000000000),
([c9,e0,a2v,b0,a0,c0,c6],0x1000000000000000000000),
([c7,d0,w0,d2,a0,c0,c6],0x1010000000100001000000000),
([c7,d5,w0,b0,a0,c0,c6],0x1010001000000010000000000),
([d4,d0,w0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,d9,a2i,b0,a0,c0,c6],0x100001a00000000000000000),
([c9,d0,w0,b0,a0,c0,c6],0x1000000000000000000000),
([c7,d9,w0,b0,a0,c0,c6],0x100000000100001000000000),
([c7,x7,a2q,b0,a0,c0,c6],0x1000000000000000000000),
([c7,d9,a2j,b0,a0,c0,c6],0x100001a00000000000000000),
([c7,z1,a2t,b0,a0,c0,c6],0x1000000000000001f0000000),
([c7,d9,w3,b0,a0,c0,c6],0x10000101a0000000001f00000006a),
([c7,d0,w3,b0,a0,c0,c6],0x1000003800000006a00029006a06b000),
([c7,n0,J2,b0,a0,c0,c6],0x10000100000000001f0000000),
([c7,d5,J2,b0,a0,c0,c6],0x100000380006a0000001f0006a06b0006a),
([c7,d9,J2,b0,a0,c0,c6],0x100001a00000000001f0000000),
([c9,j6,J6,b0,a0,c0,c6],0x10000100000000006f00000006a),
([c9,e0,J6,b0,a0,c0,c6],0x1000000006a00006a006f0000000),
([c7,j6,J6,b0,a0,c0,c6],0x100001a00000000001f0000000),
([c7,d9,R8,b0,a0,c0,c6],0x100001000000000000000006a),
([c7,d0,R8,b0,a0,c0,c6],0x10000000000006a000000000),
([c7,n0,o8,b0,a0,c0,c6],0x10000100000000001f0000000),
([c7,d5,o8,b0,a0,c0,c6],0x100000380006a0000000006a06b0006a),
([d4,d9,o8,b0,a0,c0,c6],0x100001d001d000000004880000000),
([d4,d0,o8,b0,a0,c0,c6],0x100000038006b00006b000000000),
([c9,d9,o8,b0,a0,c0,c6],0x10000100000000006f00000006a),
([c9,d0,o8,b0,a0,c0,c6],0x1000000006a00006a000000000),
([c5,d0,x8,b0,g9,c0,c6],0x1006001c00000000000000000),
([c5,d0,d3,b0,g9,c0,c6],0x1006001c00000000000000000),
([c5,d0,d8,b0,g9,c0,c6],0x100001a00000000000000000),
([c5,d0,d2,b0,g9,c0,c6],0x103a00001a01c0000003a000000000),
([c5,c8,c9,w1,a0,d1,c6],0x1000049004900000039f0000049004900),
([c8,c9,q6,w1,a0,c0,c6],0x1000000700700700000006f0000),
([c8,c9,k6,w1,a0,c0,c6],0x10000000070000000000000),
([c5,c9,e0,w1,a0,c0,c6],0x10000004c004c0000000001890018900),
([c5,c9,d0,w1,a0,c0,c6],0x1000000004c0000000000000),
([c5,c7,d5,a2c,a0,c0,c6],0x101ba002a00001d000004c02a004c0002a00290),
([c8,c7,b0,u5,a0,d1,c6],0x10000000280000000006e06e00001),
([c8,c9,b0,e6,a0,d1,c6],0x100040000300000000006e0000),
([c8,c7,d2,u5,a0,c0,c6],0x10280000000000019b000019b019b00001),
([c7,d0,b0,u5,a0,c0,c6],0x101000000100001000000002900),
([c8,c7,b0,a29,a0,c0,c6],0x1000000000000000000000),
([c8,c7,d2,o6,a0,c0,c6],0x1019b04e019b007900004e04e0019b03d00019b019b0000),
([c7,d0,b0,o6,a0,c0,c6],0x1001b000000001b0000000003800),
([c8,c9,d2,e6,a0,c0,c6],0x1019b000019b00000000000019b0000),
([c7,d5,b0,e6,a0,c0,c6],0x107f00000000001d0000000000),
([c9,e0,b0,e6,a0,c0,c6],0x1000000000000000000000),
([d4,d0,b0,e6,a0,c0,c6],0x1000000000000000000000),
([c7,d0,d2,e6,a0,c0,c6],0x10000010000000000000002ab0),
([c9,d0,b0,e6,a0,c0,c6],0x1000000000000000000000),
([c7,d9,b0,e6,a0,c0,c6],0x1000001001a000001d000000000),
([c5,c9,b0,g6,a0,d1,c6],0x10000000300000000000000),
([c5,c7,b0,a2D,a0,c0,c6],0x1000000000000000000000),
([c5,c9,b0,u6,a0,c0,c6],0x101b900000000000000001b90000),
([e3,c7,b0,u6,a0,c0,c6],0x101b9000000000001b9003990000000),
([c7,b0,e6,I6,a0,c0,c6],0x100002b0000019003000019000000),
([c7,b0,u5,g6,a0,c0,c6],0x1040004000000030000000000),
([c7,b0,o6,g6,a0,c0,c6],0x1006d004000003900300006d000000),
([c7,b0,e6,u6,a0,c0,c6],0x10400002b00040000000000000),
([c9,b0,e6,g6,a0,c0,c6],0x1000000000000000000000),
([c7,d2,e6,g6,a0,c0,c6],0x1030000300030000000000000),
([c5,c7,h9,R6,a0,c0,c6],0x100000000000029000000001903fe),
([c5,c7,h9,F4,a0,c0,c6],0x100000001f00000000003ff000190),
([c5,c9,h9,D9,a0,c0,c6],0x1000006f0000299000006f006f02990299006f0299),
([c7,d3,e6,D9,a0,c0,c6],0x1006d02b002b0002b06d00038c000002b02dc01f02dc0),
([c7,b0,u6,a2E,a0,c0,c6],0x10000040000000000000000),
([c5,c8,b0,S5,a0,c0,c6],0x104040000000002db0000000000),
([c5,c8,c9,n5,a0,d1,c6],0x100004900000000000000000),
([c8,c9,k3,l6,a0,c0,c6],0x1000000000000000000000),
([c8,c9,e8,l6,a0,c0,c6],0x1000000000000000000000),
([c8,c9,n4,n5,a0,c0,c6],0x1000000000000000000000),
([c5,c9,s4,n5,a0,c0,c6],0x1000000000000000000000),
([c5,c9,e0,n5,a0,c0,c6],0x1000000000000000000000),
([c5,c9,d0,n5,a0,c0,c6],0x1000000000000000000000),
([c5,e0,b0,u4,a0,c0,c6],0x101000000000010000000000),
([c5,d0,b0,u4,a0,c0,c6],0x101000000000010000000000),
([c8,c9,e6,l6,a0,c0,c6],0x100000000002d00000000000),
([c5,c7,b0,S2,a0,c0,c6],0x10058006b00001f90000000000000),
([c5,c7,b0,a2k,a0,c0,c6],0x10000010000000000001db0000),
([c5,d3,b0,a2C,a0,c0,c6],0x100600000400000000000000),
([c5,c7,n0,F6,a0,c0,c6],0x10000100000000000000001f0),
([c5,c7,d5,F6,a0,c0,c6],0x10000000000004c06b004c000000),
([c5,c7,d9,F6,a0,c0,c6],0x1000000000000000000001f0),
([c5,d0,b0,x9,a0,e9,c6],0x1000000000000000000000),
([c5,d0,b0,e5,a0,e9,c6],0x1000000000000000000000),
([c5,d0,b0,d6,a0,e9,c6],0x1000000000000000000000),
([c5,d0,b0,x9,g9,c0,c6],0x1000000000000000000000),
([c5,d0,b0,e5,g9,c0,c6],0x1000000000000000000000),
([c5,d0,b0,x9,a0,c0,c6],0x1000000000000000000000),
([c5,d0,b0,d6,g9,c0,c6],0x1000000000000000000000),
([c5,d5,b0,g9,a0,c0,c6],0x100605b0600000000000000000),
([c5,e0,b0,f5,a0,c0,c6],0x1000000000000000000000),
([e3,d0,b0,g9,a0,c0,c6],0x10029a0029a00000000000000000),
([c5,d0,b0,f5,a0,c0,c6],0x1000000000000000000000),
([c5,c8,c9,b0,a0,d1,Q6],0x1000000000000000000000),
([c5,c8,c9,b0,a0,c0,S4],0x1000000000000000000000),
([c5,c8,c7,b0,a0,c0,S4],0x1000000000000000000000),
([c5,c8,c7,d2,a0,c0,P6],0x103000000000001bc0000030000),
([c5,c8,c9,b0,a0,d1,I3],0x10000000000001cf000000000),
([c5,c8,c9,b0,a0,d1,z3],0x100003001c0000006c000000000),
([c5,c8,c9,b0,f5,d1,g8],0x1000000000005b05b000000000),
([c5,c8,c9,g0,a0,d1,g8],0x1000000000007d07d000000000),
([j1,c8,c9,b0,a0,d1,g8],0x10000000000001de000000000),
([c5,c9,e0,b0,a0,d1,g8],0x10000000010000000000000),
([c5,c9,d0,b0,a0,d1,g8],0x10000000010000000000000),
([c5,c8,c9,d2,a0,d1,i5],0x100000000000019e000000000),
([c5,c7,d9,d2,a0,c0,i5],0x101000000010000000000000),
([c5,c8,c9,b0,d6,d1,g7],0x10000004000000000000000),
([c5,c8,c9,b0,I9,d1,c6],0x10000490003a000000000000490490),
([c8,d4,c7,b0,v9,c0,c6],0x1000000000000000000000),
([c7,d0,b0,a0,F2,c0,c6],0x1000000000000000000000),
([c8,c9,b0,a0,A3,d1,c6],0x10000000300000000000000),
([c8,c9,b0,a0,g5,d1,c6],0x10000000300000000000000),
([c7,d0,b0,a0,v9,c0,c6],0x1000000000000000000000),
([c8,c7,b0,d6,g5,f4,c6],0x10000000000400000019c00000),
([c8,f7,b0,d6,g5,c0,c6],0x1000000000000000000000),
([d4,d0,b0,d6,g5,c0,c6],0x1000000000000000000000),
([c7,d5,b0,a0,g5,c0,c6],0x1000000000000000000000),
([c9,e0,b0,a0,g5,c0,c6],0x1000000000000000000000),
([d4,d0,b0,a0,g5,c0,c6],0x1000000000000000000000),
([c9,d0,b0,a0,g5,c0,c6],0x1000000000000000000000),
([c7,d9,b0,a0,g5,c0,c6],0x100000001a00000000000000),
([c5,c8,c9,b0,l9,d1,c6],0x10000100000000000000000),
([c8,c9,n4,b0,l9,c0,c6],0x1000000000000000000000),
([c8,c7,n4,b0,l9,c0,c6],0x1000000000000000000000),
([c8,c7,f9,b0,l9,c0,c6],0x1000000000000000000000),
([c5,e7,e0,b0,q7,c0,c6],0x1000000000000000000000),
([c5,c9,s4,b0,l9,c0,c6],0x1000000000000000000000),
([c5,c9,e0,b0,l9,c0,c6],0x1000000000000000000000),
([c5,e7,d0,b0,q7,c0,c6],0x1000000000000000000000),
([c5,c9,d0,b0,l9,c0,c6],0x1000000000000000000000),
([c5,c8,c9,n5,l9,c0,c6],0x1000000000000000000000),
([c5,c8,c7,n5,l9,c0,c6],0x1000000000000000000000),
([c5,e0,b0,a0,z6,c0,c6],0x1000000000000000000000),
([c5,d0,b0,a0,z6,c0,c6],0x1000000000000000000000),
([c5,d4,d5,b0,P2,c0,c6],0x1006b00000000060000002a0000),
([c5,c7,n0,b0,F7,c0,c6],0x1000010000001000002be000000),
([c5,c7,d5,b0,F7,c0,c6],0x1000000000000000002a0000),
([c5,c7,d9,b0,F7,c0,c6],0x1000010000001000002be000000),
([c5,e0,b0,a0,d1,e9,c6],0x100000003a000003f000003a0000),
([c5,d0,b0,a0,d1,e9,c6],0x100000003a000003f000003a0000),
([t7,c7,b0,a0,k4,c0,c6],0x100000000000038d038d00000000),
([c5,d0,b0,g9,d1,c0,c6],0x100000003a000005b000005b0000),
([c5,d0,b0,a0,k1,c0,c6],0x100001c00001c001c006c601c00006c28801c000),
([s5,d0,b0,a0,e9,c0,c6],0x103a0000000000001de00000000),
([c8,c7,b0,I9,c0,D2,c6],0x1000000000000000000000),
([c5,c8,c9,b0,a0,Q9,c6],0x1018a000280280000028018a018a0001000000),
([c8,c7,b0,A0,a0,F0,c6],0x1000000000000000000000),
([c5,c7,b0,A1,a0,F0,c6],0x1002c001b900000000000000000),
([c5,c8,b0,A2,a0,F0,c6],0x1002c0000000002db0000000000),
([e3,c7,d5,b0,a0,c6,v4],0x1002a00000290000002a004d000002e90),
([e3,c7,d5,b0,a0,c6,g4],0x1002a00000290000002a004d000000),
([c5,d5,d8,b0,a0,c6,i9],0x1000001a0000004c0000000000),
([e3,c7,d5,b0,a0,c6,I0],0x10000000000050000000000),
([c5,d5,b0,a0,d1,D3,c6],0x100000003a000005000000000),
([t7,c9,b0,a0,c0,c6,g4],0x1000000000002900000000006f),
([D6,c7,b0,a0,c0,c6,g4],0x1000000000000000000000),
([H6,c7,b0,a0,c0,c6,g4],0x1000000000000000000000),
([c5,d0,d3,b0,c0,c6,o0],0x1001c00601c01c0601c0006001c00606001c001c0),
([c5,e0,b0,a0,c0,c6,z3],0x1006c06c00000001c0006c000006c000),
([c5,d0,b0,a0,c0,c6,z3],0x100606c00000001c0006c000006c000),
([c5,d0,b0,d6,c0,c6,o0],0x1001c000000001c0001c0000078000),
([c5,d5,b0,a0,c0,c6,o0],0x1006c600601c006001c01c060006006006c1ff000),
([c5,e0,b0,a0,c0,c6,o0],0x1006c000000001c0006c000006c000),
([e3,d0,b0,a0,c0,c6,o0],0x1006c5e005e078005e0001c05e006c5e00029a029a0029a00),
([c5,e0,b0,a0,e9,c6,g8],0x1000000000000000000000),
([c5,d0,b0,a0,e9,c6,g8],0x1000000000003f0000000000),
([c5,e0,b0,f5,c0,c6,g8],0x1000000000005b0000000000),
([c5,d0,b0,f5,c0,c6,g8],0x1000000000005b0000000000),
([c5,e0,g0,a0,c0,c6,g8],0x1000000000007d0000000000),
([j1,e0,b0,a0,c0,c6,g8],0x1000000000001de0000000000),
([c5,d0,g0,a0,c0,c6,g8],0x1000000000007d0000000000),
([j1,d0,b0,a0,c0,c6,g8],0x1000000000001de0000000000),
([c5,d5,b0,a0,d1,c6,i9],0x1000000003a00050000000000),
([c5,c7,d9,h7,d2,b0,a0,c0],0x10000019c0018d000000000028a0000000001a00),
([c5,c7,d9,d2,b0,e5,a0,c0],0x10000000000000000000000000000),
([c5,c7,d9,d2,b0,d6,a0,c0],0x10000000000000000028a00000001a0000),
([c5,c8,d4,c7,d3,d2,d1,c0],0x100000005a00005a00000000000000000),
([c5,c8,l5,c7,d2,a0,d1,c0],0x10000000000000000000000000001ab0),
([c5,c7,d0,d3,d2,a0,d1,c0],0x1005a0000000007f01d00005a000000000000),
([c5,d4,d0,d2,b0,a0,d1,c0],0x1000000000007f01d00005a000000000000),
([c5,c7,d0,d2,i3,a0,d1,c0],0x1000000000001ba01d0000000000000000),
([c5,c8,e7,c9,d3,b0,d1,c6],0x1005a000000006b01c01c004900000000000000),
([c5,c8,e7,c7,d3,b0,d1,c6],0x1005a000000000060000000000000000),
([c5,c8,e7,c9,d3,d2,c0,c6],0x105a000000000000000000000000000),
([c5,c8,d4,c9,d3,d2,c0,c6],0x105a000000000000600000003d00000000),
([c5,c8,e7,c7,d3,d2,c0,c6],0x105a000000000000000000000000000),
([c5,d4,d0,h7,d2,b0,c0,c6],0x10000000000028a00000000000000000),
([c5,d4,d0,d3,d2,b0,c0,c6],0x1000000000001d000000006000000000),
([c8,d4,c7,d3,d2,e6,c0,c6],0x100000000000000000001da000000000),
([c5,c8,c7,x8,d2,s6,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,d3,d2,s6,c0,c6],0x10000000000000000000000000000),
([c5,c8,c7,h7,b0,E4,c0,c6],0x10000000000000000000000000000),
([c5,c7,d0,d3,b0,e5,d1,c6],0x10001b05a000000000000000000000000),
([c5,c7,d0,d3,d2,e5,c0,c6],0x105a000000000000000000000000000),
([c5,c7,d9,d3,b0,e5,c0,c6],0x10000000000000000000000000000),
([c5,c8,c9,N7,b0,a0,d1,c6],0x1000000000003a0000000000000004900),
([c5,c8,c9,a2B,b0,a0,d1,c6],0x10000000000000000000000000000),
([c5,c9,e0,d3,b0,a0,d1,c6],0x100005a0000100000000000000000000),
([c5,c9,d0,d3,b0,a0,d1,c6],0x100005a0000100000000000000000000),
([c5,c8,c9,h9,b0,a0,d1,c6],0x1000030003000000000000000000000),
([c5,c7,d9,d3,d8,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,d5,a2d,b0,a0,c0,c6],0x1000000000000000000000007800000),
([c5,c7,d5,d3,d2,a0,c0,c6],0x107f0000000002a01d00000000000000000),
([c5,c9,e0,d3,d2,a0,c0,c6],0x105a000000000000000000000000000),
([c5,c7,e0,d3,d2,a0,c0,c6],0x1000000000001d00000003d0000000000),
([c5,d4,d0,d3,d2,a0,c0,c6],0x1000000000001d00000000000000000),
([c5,c9,d0,d3,d2,a0,c0,c6],0x105a000000000000000000000000000),
([c5,c7,d9,d3,d2,a0,c0,c6],0x1003d00000000000000003d00028b0000000),
([c5,c7,i0,d3,d2,a0,c0,c6],0x1000000000002eb00000003d0000000000),
([e3,c7,d0,d3,d2,a0,c0,c6],0x100000000001b000000003d0000000000),
([c5,c9,j6,d3,b0,a0,c0,c6],0x10000000000000000000000000000),
([c5,c9,d9,d3,b0,a0,c0,c6],0x10000000000000000000000000000),
([e3,c7,d9,d3,b0,a0,c0,c6],0x10000000000000001db0000000000000),
([c5,c7,d0,d2,b0,a0,f4,c6],0x10000003d00058001ca00000000000000000),
([c5,d4,d0,d2,b0,d6,c0,c6],0x10000000000028a00000000000000000),
([c5,d4,d0,d8,d2,a0,c0,c6],0x1000000000002bd07f0000000000000000),
([c5,d4,d9,d8,b0,a0,c0,c6],0x100002bd000000000000000000000000),
([c5,d4,d5,d2,b0,a0,c0,c6],0x107f00007f0000001d000000000600000000),
([c5,e7,e0,d2,b0,a0,c0,c6],0x105a000000000000000000000000000),
([c5,d4,e0,d2,b0,a0,c0,c6],0x10000003d000001d00000000000000000),
([c5,e7,d0,d2,b0,a0,c0,c6],0x105a000000000000000000000000000),
([c5,d4,d9,d2,b0,a0,c0,c6],0x10028a00003d0006b00000000000040000000),
([c5,d4,i0,d2,b0,a0,c0,c6],0x10000003d0000039e00000000000000000),
([e3,d4,d0,d2,b0,a0,c0,c6],0x10000003d000000000000005e00000000),
([c5,R0,d0,d2,b0,a0,c0,c6],0x10000003d000001d00000000000000000),
([c5,c7,y9,d2,b0,a0,c0,c6],0x10000003d0000000000000000000000),
([c5,f7,A4,d2,b0,a0,c0,c6],0x10000003d000001d00000000000000000),
([c5,f7,d0,d2,b0,a0,c0,c6],0x10000003d000001d00000000000000000),
([c5,c7,d5,b0,f3,a0,c0,c6],0x10002a0000000000000000000000000),
([c7,d0,d3,d2,e6,a0,c0,c6],0x100000000000000001d000000000000),
([c5,c7,d0,b0,m8,a0,d1,c6],0x10000000000001d0000000000000000),
([c5,d4,d0,b0,m8,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,d0,d2,m8,a0,c0,c6],0x1000000000001db02dd0000000000000000),
([c5,d4,d5,b0,i3,a0,c0,c6],0x10000000000000000000000000000),
([c5,c7,d5,d2,i3,a0,c0,c6],0x101ba00002dd0000001d00000000000000000),
([c5,d0,d2,b0,s6,a0,c0,c6],0x100000000000000001d000000000000),
([c5,c8,c9,b0,o9,a0,c0,c6],0x105a000000000000000000000000000),
([c5,c8,c7,b0,o9,a0,c0,c6],0x105a000000000000000000000000000),
([c5,d0,d2,b0,E4,a0,c0,c6],0x10000000003d000000039a000000000000),
([c5,d0,d3,d2,y8,a0,c0,c6],0x100000000000000001d000000000002ab0),
([c5,c7,d3,b0,J3,a0,c0,c6],0x10019c00000000000000000000000000),
([c5,c7,d3,d2,I1,a0,c0,c6],0x10000000000000000003d0000000000),
([c5,c7,d5,b0,a0,v3,c0,c6],0x1000000000000000000000002a00000),
([c5,d4,d0,d3,b0,d1,c0,c6],0x10000000000007f01d0000060000000000),
([c5,c7,d0,b0,f3,d1,c0,c6],0x10000000000001ba01d000000000000000),
([c5,c8,c7,b0,f3,F3,c0,c6],0x1000000000000000002de00000019f00000),
([c5,l5,d0,b0,a0,d1,c0,c6],0x10000000000001ba01d000000000000000),
([c5,c8,c7,b0,a0,F3,c0,c6],0x1000000000000000001bc00000019f00000),
([c5,c7,d0,b0,a0,H7,c0,c6],0x10000000000001fa02df000000000000000),
([c5,d4,d0,b0,a0,k4,c0,c6],0x10000000000001fa02bc000000000000000),
([c5,d4,d0,b0,a0,o5,c0,c6],0x10000000000007f01d000000000000000),
([c7,d0,b0,e6,a0,d1,c0,c6],0x10000001b0010000000007f01d0000000000),
([c5,c7,d5,b0,a0,c0,c6,y5],0x1001fa0000000002df00000000000000000),
([c5,d4,d5,b0,a0,c0,c6,g4],0x1001fa001fb00000002bc00000000000002a0000),
([c5,d4,d5,b0,a0,c0,c6,i5],0x1007f0000000001d00000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D6 : List StD := ([
([e3,d5,b0,g9,c6],0x105e0001000000),
([s5,F5,b0,a0,c6],0x10000000000),
([c5,c7,d5,d8,S1,a0],0x1000000000000000),
([c5,d4,d9,d3,d2,c0],0x100001d00003d001d03d001d01d0),
([c5,d4,d5,d3,d8,c6],0x10000001f901c00000000),
([e3,d4,d5,d3,b0,c6],0x103d0000001c00000000),
([c5,c8,c9,d2,f3,d1],0x100000001f8000049004900),
([c5,c7,d9,d2,f3,c0],0x100001d00000000000),
([c5,c8,c9,b0,u7,d1],0x100000002bb00000000),
([c5,c8,c7,b0,u7,d1],0x100000002bb00000000),
([c5,d9,d2,b0,s6,c0],0x1001a01d00001000000001a),
([c5,c8,j7,b0,d6,d1],0x1000000000000000),
([c5,c8,c9,g0,f5,d1],0x100000003fa00000000),
([j1,c8,c9,b0,f5,d1],0x100000003f900000000),
([c5,c8,c9,b0,f5,d1],0x100000003ef00000000),
([c5,c8,c9,J4,a0,d1],0x100000001bb00000000),
([j1,c8,c9,g0,a0,d1],0x100000003f800000000),
([c5,c8,c9,g0,a0,d1],0x100000003ee00000000),
([c8,c7,u3,d2,a0,d1],0x10000000000019a00001),
([c8,c9,k3,d2,a0,d1],0x10000000000019a0000),
([c8,c9,e8,d2,a0,d1],0x10000000000019a0000),
([c5,d4,d5,b0,d6,d1],0x1000000000000000),
([c5,e7,e0,b0,d6,d1],0x1000000000000000),
([c5,e7,d0,b0,d6,d1],0x1000000000000000),
([c5,c9,e0,b0,f5,d1],0x10000100000000000),
([c5,c9,d0,b0,f5,d1],0x10000100000000000),
([c5,c9,e0,g0,a0,d1],0x10000100000000000),
([c5,c9,d0,g0,a0,d1],0x10000100000000000),
([c5,l5,d9,d2,a0,c0],0x100001d00000000000),
([c7,e8,d9,d2,a0,c0],0x100001000100000000),
([c7,d9,w0,d2,a0,c0],0x100001000100000000),
([c8,c7,d2,u5,a0,d1],0x10000000000019b00001),
([c8,c9,d2,e6,a0,d1],0x104000000000019b0000),
([c7,d9,d2,e6,a0,c0],0x1001000001d00000002ab0),
([c5,c9,b0,u6,a0,d1],0x1000000000000000),
([c5,c8,b0,S5,a0,d1],0x1040000002db00000000),
([c5,e0,b0,u4,a0,d1],0x100001000100000000),
([c5,d0,b0,u4,a0,d1],0x100001000100000000),
([c5,c7,d5,d8,S0,c6],0x100001f900000000000),
([e3,d4,d5,b0,d6,c6],0x1000000078000002a000),
([e3,c7,d5,b0,J1,c6],0x1000000000000000),
([e3,c7,d5,J0,a0,c6],0x1000000000000000),
([c7,u3,d5,b0,a0,c6],0x10010010000000000029),
([c7,z8,d5,b0,a0,c6],0x1000000000000000),
([c7,d5,R9,b0,a0,c6],0x10010000010000000290),
([c7,d5,w3,b0,a0,c6],0x10000000000006b0006a),
([c9,j6,w3,b0,a0,c6],0x100100000006f0000006a),
([c9,e0,w3,b0,a0,c6],0x10000000006f02900000),
([c9,d9,w3,b0,a0,c6],0x100100000006f0000006a),
([c9,d0,w3,b0,a0,c6],0x100000000002900000),
([c5,d5,d8,b0,g9,c6],0x1001a0000000000000),
([c5,F5,z9,b0,a0,c6],0x100280000000000000),
([c7,d5,b0,u5,a0,c6],0x10000100010000002900),
([c7,d5,b0,o6,a0,c6],0x102a0007f002a00000003800),
([c5,c9,h9,R6,a0,c6],0x1000000000000006f03eb),
([e3,d5,b0,g9,a0,c6],0x101ff01ff0000000000000),
([c7,d5,b0,a0,F2,c6],0x1000000000000000),
([c7,d5,b0,a0,v9,c6],0x1000000000000000),
([c5,d0,d3,b0,k1,c6],0x1001c01c01c00001c006001c001c0),
([c5,y1,d3,b0,c0,c6],0x10040000000000000),
([d4,d0,b0,o6,c0,c6],0x100003d001b02da00001c0000),
([c7,d3,f3,D9,c0,c6],0x10002b06802b00038c00002b003fb0),
([c5,e0,b0,u7,c0,c6],0x101000000100000000),
([c5,d0,b0,u7,c0,c6],0x101000000100000000),
([c5,d4,b0,S2,c0,c6],0x1006b0001f9001c00000000),
([t7,c9,b0,a0,k4,c6],0x10000000000000006f),
([c5,d5,b0,g9,d1,c6],0x100003a00000000000),
([c5,d0,b0,d6,k1,c6],0x10000001c001c000078000),
([c5,F8,b0,a0,k1,c6],0x1001c000401c00060001c000),
([c5,d5,b0,a0,k1,c6],0x1001c00001c006060001c000),
([c5,J7,b0,a0,k1,c6],0x10000001c006000078000),
([c5,e0,b0,a0,k1,c6],0x10000001c006000078000),
([J5,d0,b0,a0,k1,c6],0x1007800001c005e1c0002880028800),
([e3,d0,b0,a0,k1,c6],0x1007800001c001c0000288028800),
([c5,e0,b0,f5,e9,c6],0x1000000000000000),
([c5,d0,b0,f5,e9,c6],0x1000000000000000),
([s5,F5,b0,a0,e9,c6],0x1000000000000000),
([s5,d5,b0,a0,e9,c6],0x1000000000000000),
([c5,e0,g0,a0,e9,c6],0x1000000000000000),
([j1,e0,b0,a0,e9,c6],0x1000000000000000),
([c5,d0,g0,a0,e9,c6],0x1000000000000000),
([c5,y1,b0,d6,c0,c6],0x1000000000000000),
([c5,e0,g0,f5,c0,c6],0x1000000000000000),
([j1,e0,b0,f5,c0,c6],0x1000000000000000),
([c5,e0,b0,f5,c0,c6],0x1000000000000000),
([c5,d0,g0,f5,c0,c6],0x1000000000000000),
([j1,d0,b0,f5,c0,c6],0x1000000000000000),
([c5,d0,b0,f5,c0,c6],0x1000000000000000),
([c5,F8,b0,a0,c0,c6],0x1000000000000000),
([j1,e0,g0,a0,c0,c6],0x1000000000000000),
([c5,a2K,b0,a0,c0,c6],0x1000000000000000),
([c5,a2J,b0,a0,c0,c6],0x1000000000000000),
([j1,d0,g0,a0,c0,c6],0x1000000000000000),
([e3,y1,b0,a0,c0,c6],0x1000000000000000),
([c5,a2I,b0,a0,c0,c6],0x1000000000000000),
([c5,a2H,b0,a0,c0,c6],0x1000000000000000),
([y1,o8,b0,a0,c0,c6],0x100001d001d000000000),
([c5,b0,a2L,a0,c0,c6],0x1000000000000000),
([d4,d0,b0,v9,c0,c6],0x1000000000000000),
([c5,c7,F6,F7,c0,c6],0x10000100000000000),
([D6,c9,b0,a0,c6,g4],0x100000002900000000),
([e3,d5,b0,a0,c6,o0],0x1005e07805e001c05e001ff001ff01ff01ff00),
([c5,c7,d9,d3,d2,e5,c0],0x1000000000000000000000),
([c5,c9,j6,d3,d2,a0,c0],0x1000000000000000000000),
([c5,c9,d9,d3,d2,a0,c0],0x1000000000000000000000),
([e3,c7,d9,d3,d2,a0,c0],0x10000000000003d000000000),
([c5,e7,j6,d2,b0,a0,c0],0x1000000000000000000000),
([c5,e7,d9,d2,b0,a0,c0],0x1000000000000000000000),
([e3,d4,d9,d2,b0,a0,c0],0x10003d000000000000000000),
([c5,c7,d0,d2,m8,a0,d1],0x100000001d00000000000000),
([c5,c7,d3,d2,J3,a0,c0],0x10000000000003d000000000),
([c5,d4,d0,d3,d2,d1,c0],0x100000007f01d0005a0000000000),
([c5,c7,d0,d2,f3,d1,c0],0x100000001ba01d0000000000000),
([c5,l5,d0,d2,a0,d1,c0],0x100000001ba01d0000000000000),
([c7,d0,d2,e6,a0,d1,c0],0x10000100000007f01d000000000),
([e3,c7,d5,d3,d2,a0,c6],0x10000002a0000003d00000007f00),
([e3,d4,d5,d2,b0,a0,c6],0x10003d000000000005e0000000),
([c5,d4,d5,b0,m8,a0,c6],0x1000000000000000000000),
([c5,d4,d9,d3,d8,c0,c6],0x1000000000000000000000),
([c5,e7,e0,d3,b0,d1,c6],0x1005a00000000001c000000000),
([c5,e7,d0,d3,b0,d1,c6],0x1005a00000000006000000000),
([c5,d4,d5,d3,d2,c0,c6],0x107f0000001d000000600003d0000),
([c5,e7,e0,d3,d2,c0,c6],0x105a00000000000000000000),
([c5,e7,d0,d3,d2,c0,c6],0x105a00000000000000000000),
([c5,e7,j6,d3,b0,c0,c6],0x1000000000000000000000),
([c5,e7,d9,d3,b0,c0,c6],0x1000000000000000000000),
([e3,d4,d9,d3,b0,c0,c6],0x1003d000000000000000002da00),
([c5,x5,d5,b0,f3,c0,c6],0x1000000000000000000000),
([c5,d4,d5,b0,f3,c0,c6],0x1000000000000000000000),
([c5,c7,d5,d2,f3,c0,c6],0x101ba0000001d00000000000000),
([d4,d0,d3,d2,e6,c0,c6],0x1000000000001d000000001da00),
([c5,d0,x8,d2,s6,c0,c6],0x1000000000001d0000000000),
([c5,d0,d3,d2,s6,c0,c6],0x1000000000001d0000000000),
([c5,c8,c9,d3,o9,c0,c6],0x105a00000000000000000000),
([c5,c8,c7,d3,o9,c0,c6],0x102ba00000000000000000000),
([c5,d0,h7,b0,E4,c0,c6],0x1000000000003ed0000000000),
([c5,d4,d3,b0,J3,c0,c6],0x100003d00000000000000000),
([c5,x5,d5,b0,a0,c0,c6],0x1000000000000000000000),
([c5,l5,d5,d2,a0,c0,c6],0x101ba0000001d00000000000000),
([c7,d0,d2,o6,a0,c0,c6],0x10000000000007f0000003d000),
([c7,d9,b0,o6,a0,c0,c6],0x10000000000000000002da000),
([c7,d5,d2,e6,a0,c0,c6],0x107f000010000001d0000000000),
([c5,c9,h9,F4,a0,c0,c6],0x1000000000000003ec0000000),
([c7,d3,e6,F4,a0,c0,c6],0x100000000000000000002dc00),
([c5,e0,b0,o9,a0,c0,c6],0x105a00000000000000000000),
([c5,d0,b0,o9,a0,c0,c6],0x105a00000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D5 : List StD := ([
([d4,d5,b0,o6,c6],0x1003d02a00001c000),
([c5,e0,b0,u7,d1],0x100001000000),
([c5,d0,b0,u7,d1],0x100001000000),
([J5,F8,b0,a0,c6],0x10001c0000000),
([e3,F8,b0,a0,c6],0x10000000000),
([d4,d5,b0,v9,c6],0x10000000000),
([c5,e7,j6,d3,d2,c0],0x1000000000000000),
([c5,e7,d9,d3,d2,c0],0x1000000000000000),
([c7,d9,d2,o6,a0,c0],0x10000000000003d000),
([c5,j6,b0,o9,a0,c0],0x1000000000000000),
([c5,d9,b0,o9,a0,c0],0x1000000000000000),
([c7,d3,f3,F4,c0,c6],0x100006800000000000),
([c5,e0,d3,o9,c0,c6],0x102ba00000000000000),
([c5,d0,d3,o9,c0,c6],0x102ba00000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
noncomputable def b15_D4 : List StD := ([
([c5,j6,d3,o9,c0],0x10000000000),
([c5,d9,d3,o9,c0],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D3 : List StD := []
theorem b15_I3 : LevelN false b15_T 3 b15_D3 := by intro s h; cases h
theorem b15_C4x0:lv false b15_T b15_t 3 b15_D3 b15_D4 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I4 : LevelN false b15_T 4 b15_D4 := levelStep b15_B b15_W b15_I3 (chunks 24 b15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C4x0
  ))
theorem b15_C5x0:lv false b15_T b15_t 4 b15_D4 b15_D5 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I5 : LevelN false b15_T 5 b15_D5 := levelStep b15_B b15_W b15_I4 (chunks 24 b15_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C5x0
  ))
theorem b15_C6x0:lv false b15_T b15_t 5 b15_D5 b15_D6 0:=lF (by decide +kernel)
theorem b15_C6x1:lv false b15_T b15_t 5 b15_D5 b15_D6 1:=lF (by decide +kernel)
theorem b15_C6x2:lv false b15_T b15_t 5 b15_D5 b15_D6 2:=lF (by decide +kernel)
theorem b15_C6x3:lv false b15_T b15_t 5 b15_D5 b15_D6 3:=lF (by decide +kernel)
theorem b15_C6x4:lv false b15_T b15_t 5 b15_D5 b15_D6 4:=lF (by decide +kernel)
theorem b15_C6x5:lv false b15_T b15_t 5 b15_D5 b15_D6 5:=lF (by decide +kernel)
theorem b15_C6x6:lv false b15_T b15_t 5 b15_D5 b15_D6 6:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I6 : LevelN false b15_T 6 b15_D6 := levelStep b15_B b15_W b15_I5 (chunks 24 b15_D6 7 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C6x0
  · exact b15_C6x1
  · exact b15_C6x2
  · exact b15_C6x3
  · exact b15_C6x4
  · exact b15_C6x5
  · exact b15_C6x6
  ))
theorem b15_C7x0:lv false b15_T b15_t 6 b15_D6 b15_D7 0:=lF (by decide +kernel)
theorem b15_C7x1:lv false b15_T b15_t 6 b15_D6 b15_D7 1:=lF (by decide +kernel)
theorem b15_C7x2:lv false b15_T b15_t 6 b15_D6 b15_D7 2:=lF (by decide +kernel)
theorem b15_C7x3:lv false b15_T b15_t 6 b15_D6 b15_D7 3:=lF (by decide +kernel)
theorem b15_C7x4:lv false b15_T b15_t 6 b15_D6 b15_D7 4:=lF (by decide +kernel)
theorem b15_C7x5:lv false b15_T b15_t 6 b15_D6 b15_D7 5:=lF (by decide +kernel)
theorem b15_C7x6:lv false b15_T b15_t 6 b15_D6 b15_D7 6:=lF (by decide +kernel)
theorem b15_C7x7:lv false b15_T b15_t 6 b15_D6 b15_D7 7:=lF (by decide +kernel)
theorem b15_C7x8:lv false b15_T b15_t 6 b15_D6 b15_D7 8:=lF (by decide +kernel)
theorem b15_C7x9:lv false b15_T b15_t 6 b15_D6 b15_D7 9:=lF (by decide +kernel)
theorem b15_C7x10:lv false b15_T b15_t 6 b15_D6 b15_D7 10:=lF (by decide +kernel)
theorem b15_C7x11:lv false b15_T b15_t 6 b15_D6 b15_D7 11:=lF (by decide +kernel)
theorem b15_C7x12:lv false b15_T b15_t 6 b15_D6 b15_D7 12:=lF (by decide +kernel)
theorem b15_C7x13:lv false b15_T b15_t 6 b15_D6 b15_D7 13:=lF (by decide +kernel)
theorem b15_C7x14:lv false b15_T b15_t 6 b15_D6 b15_D7 14:=lF (by decide +kernel)
theorem b15_C7x15:lv false b15_T b15_t 6 b15_D6 b15_D7 15:=lF (by decide +kernel)
theorem b15_C7x16:lv false b15_T b15_t 6 b15_D6 b15_D7 16:=lF (by decide +kernel)
theorem b15_C7x17:lv false b15_T b15_t 6 b15_D6 b15_D7 17:=lF (by decide +kernel)
theorem b15_C7x18:lv false b15_T b15_t 6 b15_D6 b15_D7 18:=lF (by decide +kernel)
theorem b15_C7x19:lv false b15_T b15_t 6 b15_D6 b15_D7 19:=lF (by decide +kernel)
theorem b15_C7x20:lv false b15_T b15_t 6 b15_D6 b15_D7 20:=lF (by decide +kernel)
theorem b15_C7x21:lv false b15_T b15_t 6 b15_D6 b15_D7 21:=lF (by decide +kernel)
theorem b15_C7x22:lv false b15_T b15_t 6 b15_D6 b15_D7 22:=lF (by decide +kernel)
theorem b15_C7x23:lv false b15_T b15_t 6 b15_D6 b15_D7 23:=lF (by decide +kernel)
theorem b15_C7x24:lv false b15_T b15_t 6 b15_D6 b15_D7 24:=lF (by decide +kernel)
theorem b15_C7x25:lv false b15_T b15_t 6 b15_D6 b15_D7 25:=lF (by decide +kernel)
theorem b15_C7x26:lv false b15_T b15_t 6 b15_D6 b15_D7 26:=lF (by decide +kernel)
theorem b15_C7x27:lv false b15_T b15_t 6 b15_D6 b15_D7 27:=lF (by decide +kernel)
theorem b15_C7x28:lv false b15_T b15_t 6 b15_D6 b15_D7 28:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I7 : LevelN false b15_T 7 b15_D7 := levelStep b15_B b15_W b15_I6 (chunks 24 b15_D7 29 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C7x0
  · exact b15_C7x1
  · exact b15_C7x2
  · exact b15_C7x3
  · exact b15_C7x4
  · exact b15_C7x5
  · exact b15_C7x6
  · exact b15_C7x7
  · exact b15_C7x8
  · exact b15_C7x9
  · exact b15_C7x10
  · exact b15_C7x11
  · exact b15_C7x12
  · exact b15_C7x13
  · exact b15_C7x14
  · exact b15_C7x15
  · exact b15_C7x16
  · exact b15_C7x17
  · exact b15_C7x18
  · exact b15_C7x19
  · exact b15_C7x20
  · exact b15_C7x21
  · exact b15_C7x22
  · exact b15_C7x23
  · exact b15_C7x24
  · exact b15_C7x25
  · exact b15_C7x26
  · exact b15_C7x27
  · exact b15_C7x28
  ))
theorem b15_C8x0:lv false b15_T b15_t 7 b15_D7 b15_D8 0:=lF (by decide +kernel)
theorem b15_C8x1:lv false b15_T b15_t 7 b15_D7 b15_D8 1:=lF (by decide +kernel)
theorem b15_C8x2:lv false b15_T b15_t 7 b15_D7 b15_D8 2:=lF (by decide +kernel)
theorem b15_C8x3:lv false b15_T b15_t 7 b15_D7 b15_D8 3:=lF (by decide +kernel)
theorem b15_C8x4:lv false b15_T b15_t 7 b15_D7 b15_D8 4:=lF (by decide +kernel)
theorem b15_C8x5:lv false b15_T b15_t 7 b15_D7 b15_D8 5:=lF (by decide +kernel)
theorem b15_C8x6:lv false b15_T b15_t 7 b15_D7 b15_D8 6:=lF (by decide +kernel)
theorem b15_C8x7:lv false b15_T b15_t 7 b15_D7 b15_D8 7:=lF (by decide +kernel)
theorem b15_C8x8:lv false b15_T b15_t 7 b15_D7 b15_D8 8:=lF (by decide +kernel)
theorem b15_C8x9:lv false b15_T b15_t 7 b15_D7 b15_D8 9:=lF (by decide +kernel)
theorem b15_C8x10:lv false b15_T b15_t 7 b15_D7 b15_D8 10:=lF (by decide +kernel)
theorem b15_C8x11:lv false b15_T b15_t 7 b15_D7 b15_D8 11:=lF (by decide +kernel)
theorem b15_C8x12:lv false b15_T b15_t 7 b15_D7 b15_D8 12:=lF (by decide +kernel)
theorem b15_C8x13:lv false b15_T b15_t 7 b15_D7 b15_D8 13:=lF (by decide +kernel)
theorem b15_C8x14:lv false b15_T b15_t 7 b15_D7 b15_D8 14:=lF (by decide +kernel)
theorem b15_C8x15:lv false b15_T b15_t 7 b15_D7 b15_D8 15:=lF (by decide +kernel)
theorem b15_C8x16:lv false b15_T b15_t 7 b15_D7 b15_D8 16:=lF (by decide +kernel)
theorem b15_C8x17:lv false b15_T b15_t 7 b15_D7 b15_D8 17:=lF (by decide +kernel)
theorem b15_C8x18:lv false b15_T b15_t 7 b15_D7 b15_D8 18:=lF (by decide +kernel)
theorem b15_C8x19:lv false b15_T b15_t 7 b15_D7 b15_D8 19:=lF (by decide +kernel)
theorem b15_C8x20:lv false b15_T b15_t 7 b15_D7 b15_D8 20:=lF (by decide +kernel)
theorem b15_C8x21:lv false b15_T b15_t 7 b15_D7 b15_D8 21:=lF (by decide +kernel)
theorem b15_C8x22:lv false b15_T b15_t 7 b15_D7 b15_D8 22:=lF (by decide +kernel)
theorem b15_C8x23:lv false b15_T b15_t 7 b15_D7 b15_D8 23:=lF (by decide +kernel)
theorem b15_C8x24:lv false b15_T b15_t 7 b15_D7 b15_D8 24:=lF (by decide +kernel)
theorem b15_C8x25:lv false b15_T b15_t 7 b15_D7 b15_D8 25:=lF (by decide +kernel)
theorem b15_C8x26:lv false b15_T b15_t 7 b15_D7 b15_D8 26:=lF (by decide +kernel)
theorem b15_C8x27:lv false b15_T b15_t 7 b15_D7 b15_D8 27:=lF (by decide +kernel)
theorem b15_C8x28:lv false b15_T b15_t 7 b15_D7 b15_D8 28:=lF (by decide +kernel)
theorem b15_C8x29:lv false b15_T b15_t 7 b15_D7 b15_D8 29:=lF (by decide +kernel)
theorem b15_C8x30:lv false b15_T b15_t 7 b15_D7 b15_D8 30:=lF (by decide +kernel)
theorem b15_C8x31:lv false b15_T b15_t 7 b15_D7 b15_D8 31:=lF (by decide +kernel)
theorem b15_C8x32:lv false b15_T b15_t 7 b15_D7 b15_D8 32:=lF (by decide +kernel)
theorem b15_C8x33:lv false b15_T b15_t 7 b15_D7 b15_D8 33:=lF (by decide +kernel)
theorem b15_C8x34:lv false b15_T b15_t 7 b15_D7 b15_D8 34:=lF (by decide +kernel)
theorem b15_C8x35:lv false b15_T b15_t 7 b15_D7 b15_D8 35:=lF (by decide +kernel)
theorem b15_C8x36:lv false b15_T b15_t 7 b15_D7 b15_D8 36:=lF (by decide +kernel)
theorem b15_C8x37:lv false b15_T b15_t 7 b15_D7 b15_D8 37:=lF (by decide +kernel)
theorem b15_C8x38:lv false b15_T b15_t 7 b15_D7 b15_D8 38:=lF (by decide +kernel)
theorem b15_C8x39:lv false b15_T b15_t 7 b15_D7 b15_D8 39:=lF (by decide +kernel)
theorem b15_C8x40:lv false b15_T b15_t 7 b15_D7 b15_D8 40:=lF (by decide +kernel)
theorem b15_C8x41:lv false b15_T b15_t 7 b15_D7 b15_D8 41:=lF (by decide +kernel)
theorem b15_C8x42:lv false b15_T b15_t 7 b15_D7 b15_D8 42:=lF (by decide +kernel)
theorem b15_C8x43:lv false b15_T b15_t 7 b15_D7 b15_D8 43:=lF (by decide +kernel)
theorem b15_C8x44:lv false b15_T b15_t 7 b15_D7 b15_D8 44:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I8 : LevelN false b15_T 8 b15_D8 := levelStep b15_B b15_W b15_I7 (chunks 24 b15_D8 45 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C8x0
  · exact b15_C8x1
  · exact b15_C8x2
  · exact b15_C8x3
  · exact b15_C8x4
  · exact b15_C8x5
  · exact b15_C8x6
  · exact b15_C8x7
  · exact b15_C8x8
  · exact b15_C8x9
  · exact b15_C8x10
  · exact b15_C8x11
  · exact b15_C8x12
  · exact b15_C8x13
  · exact b15_C8x14
  · exact b15_C8x15
  · exact b15_C8x16
  · exact b15_C8x17
  · exact b15_C8x18
  · exact b15_C8x19
  · exact b15_C8x20
  · exact b15_C8x21
  · exact b15_C8x22
  · exact b15_C8x23
  · exact b15_C8x24
  · exact b15_C8x25
  · exact b15_C8x26
  · exact b15_C8x27
  · exact b15_C8x28
  · exact b15_C8x29
  · exact b15_C8x30
  · exact b15_C8x31
  · exact b15_C8x32
  · exact b15_C8x33
  · exact b15_C8x34
  · exact b15_C8x35
  · exact b15_C8x36
  · exact b15_C8x37
  · exact b15_C8x38
  · exact b15_C8x39
  · exact b15_C8x40
  · exact b15_C8x41
  · exact b15_C8x42
  · exact b15_C8x43
  · exact b15_C8x44
  ))
theorem b15_C9x0:lv false b15_T b15_t 8 b15_D8 b15_D9 0:=lF (by decide +kernel)
theorem b15_C9x1:lv false b15_T b15_t 8 b15_D8 b15_D9 1:=lF (by decide +kernel)
theorem b15_C9x2:lv false b15_T b15_t 8 b15_D8 b15_D9 2:=lF (by decide +kernel)
theorem b15_C9x3:lv false b15_T b15_t 8 b15_D8 b15_D9 3:=lF (by decide +kernel)
theorem b15_C9x4:lv false b15_T b15_t 8 b15_D8 b15_D9 4:=lF (by decide +kernel)
theorem b15_C9x5:lv false b15_T b15_t 8 b15_D8 b15_D9 5:=lF (by decide +kernel)
theorem b15_C9x6:lv false b15_T b15_t 8 b15_D8 b15_D9 6:=lF (by decide +kernel)
theorem b15_C9x7:lv false b15_T b15_t 8 b15_D8 b15_D9 7:=lF (by decide +kernel)
theorem b15_C9x8:lv false b15_T b15_t 8 b15_D8 b15_D9 8:=lF (by decide +kernel)
theorem b15_C9x9:lv false b15_T b15_t 8 b15_D8 b15_D9 9:=lF (by decide +kernel)
theorem b15_C9x10:lv false b15_T b15_t 8 b15_D8 b15_D9 10:=lF (by decide +kernel)
theorem b15_C9x11:lv false b15_T b15_t 8 b15_D8 b15_D9 11:=lF (by decide +kernel)
theorem b15_C9x12:lv false b15_T b15_t 8 b15_D8 b15_D9 12:=lF (by decide +kernel)
theorem b15_C9x13:lv false b15_T b15_t 8 b15_D8 b15_D9 13:=lF (by decide +kernel)
theorem b15_C9x14:lv false b15_T b15_t 8 b15_D8 b15_D9 14:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I9 : LevelN false b15_T 9 b15_D9 := levelStep b15_B b15_W b15_I8 (chunks 24 b15_D9 15 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C9x0
  · exact b15_C9x1
  · exact b15_C9x2
  · exact b15_C9x3
  · exact b15_C9x4
  · exact b15_C9x5
  · exact b15_C9x6
  · exact b15_C9x7
  · exact b15_C9x8
  · exact b15_C9x9
  · exact b15_C9x10
  · exact b15_C9x11
  · exact b15_C9x12
  · exact b15_C9x13
  · exact b15_C9x14
  ))
theorem b15_C10x0:lv false b15_T b15_t 9 b15_D9 b15_D10 0:=lF (by decide +kernel)
theorem b15_C10x1:lv false b15_T b15_t 9 b15_D9 b15_D10 1:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I10 : LevelN false b15_T 10 b15_D10 := levelStep b15_B b15_W b15_I9 (chunks 24 b15_D10 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C10x0
  · exact b15_C10x1
  ))
theorem b15_C11x0:lv false b15_T b15_t 10 b15_D10 b15_D11 0:=lF (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I11 : LevelN false b15_T 11 b15_D11 := levelStep b15_B b15_W b15_I10 (chunks 24 b15_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C11x0
  ))
theorem b15_L : LowN false b15_R b15_T 12 := lowSearch b15_B b15_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b15_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b15_T
theorem graph_proper : proper graph := (baseOK_ok b15_B).prop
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
  have b := baseOK_ok b15_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b15_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b15_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340266769509959282793543092711549042688 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [13, 5]⟩, ⟨GateOp.and, [14, 6]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.and, [16, 4]⟩, ⟨GateOp.or, [15, 17]⟩]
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
  exact excludes b15_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b8_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_110730__k12

theorem PEqualNP.Outside.V_meta_110730__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266769509959282793543092711549042688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266769509959282793543092711549042688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_110730__k12.wg, 18⟩, PEqualNP.Outside.V_meta_110730__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_110730__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_110730__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
