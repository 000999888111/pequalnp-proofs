import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97352__k13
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
  bif Nat.blt i 198 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 250 then (match t.seps[i-198]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 259 then (match t.kws[i-250]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else (match t.perms[i-259]? with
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
      cases h1 : Nat.blt i 198
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 250
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 259
          · rw [h3,cond_false] at hi
            cases hg : t.perms[i-259]? with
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
            cases hg : t.kws[i-250]? with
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
          cases hg : t.seps[i-198]? with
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


def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P f y [] else frc (nth P (Nat.pred v)) fun h => rdS P f y (h :: acc)

def w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def w5 : Nat := 0xf000f000f000f000f000f000f000f000
def w6 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w7 : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w8 : Nat := 0xff000000ff000000ff000000ff000000
def w9 : Nat := 0xff000000ff000000ff000000ff00
def w10 : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def w11 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def w12 : Nat := 0xffffff00ffffff00ffffff00ffffff00
def w13 : Nat := 0xff000000ff000000ff000000ff0000
def w14 : Nat := 0xcccccc00cccccc00cccccc00cccccc
def w15 : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def w16 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def w17 : Nat := 0x88888888888888888888888888888888
def w18 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w19 : Nat := 0x22222222222222222222222222222222
def w20 : Nat := 0x44444444444444444444444444444444
def w21 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w22 : Nat := 0xfafafafafafafafafafafafafafafafa
def w23 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w24 : Nat := 0x50505050505050505050505050505050
def w25 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w26 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def w27 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def w28 : Nat := 0x55005500550055005500550055005500
def w29 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w30 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w31 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w32 : Nat := 0x30303030303030303030303030303030
def w33 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w34 : Nat := 0xffccffccffccffccffccffccffccffcc
def w35 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def w36 : Nat := 0x33003300330033003300330033003300
def w37 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def w38 : Nat := 0xf000f000f000f000f000f000f000f0
def w39 : Nat := 0xf000f000f000f000f000f000f000f00
def w40 : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w41 : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w42 : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w43 : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w44 : Nat := 0xcececececececececececececececece
def w45 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w46 : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w47 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w48 : Nat := 0xeecceecceecceecceecceecceecceecc
def w49 : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def w50 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w51 : Nat := 0x50f050f050f050f050f050f050f050f0
def w52 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w53 : Nat := 0x33223322332233223322332233223322
def w54 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w55 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w56 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w57 : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w58 : Nat := 0xbabababababababababababababababa
def w59 : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w60 : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w61 : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def w62 : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w63 : Nat := 0x30f030f030f030f030f030f030f030f0
def w64 : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w65 : Nat := 0x55445544554455445544554455445544
def w66 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w67 : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w68 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w69 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w70 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w71 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w72 : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w73 : Nat := 0x55505550555055505550555055505550
def w74 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w75 : Nat := 0x33303330333033303330333033303330
def w76 : Nat := 0x66666666666666666666666666666666
def w77 : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w78 : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w79 : Nat := 0xffffffff00000000ffffffff00000000
def w80 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w81 : Nat := 0x55550000555500005555000055550000
def w82 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w83 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w84 : Nat := 0xaaaaaaaa00000000aaaaaaaa
def w85 : Nat := 0x55555555000000005555555500000000
def w86 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w87 : Nat := 0xcccccccc00000000cccccccc00000000
def w88 : Nat := 0xcccccccc00000000cccccccc
def w89 : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w90 : Nat := 0xf0f0f0f000000000f0f0f0f0
def w91 : Nat := 0xff00ff0000000000ff00ff0000000000
def w92 : Nat := 0xff00ff0000000000ff00ff00
def w93 : Nat := 0xffff000000000000ffff000000000000
def w94 : Nat := 0xffff000000000000ffff0000
def w95 : Nat := 0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w96 : Nat := 0x5f5f5f5f000000005f5f5f5f00000000
def w97 : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w98 : Nat := 0x5555ffff000000005555ffff00000000
def w99 : Nat := 0xffffffff55550000ffffffff55550000
def w100 : Nat := 0xaaaaffff00000000aaaaffff00000000
def w101 : Nat := 0x55550000ffff000055550000ffff0000
def w102 : Nat := 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w103 : Nat := 0xffff0000aaaa0000ffff0000aaaa0000
def w104 : Nat := 0xcccccccc44444444cccccccc44444444
def w105 : Nat := 0xffff000055550000ffff000055550000
def w106 : Nat := 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0
def w107 : Nat := 0xaaaa0000ffff0000aaaa0000ffff0000
def w108 : Nat := 0xc000c000c000c000c000c000c000c000
def w109 : Nat := 0x3f003f003f003f003f003f003f003f00
def w110 : Nat := 0xc0c0c0c000000000c0c0c0c000000000
def w111 : Nat := 0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w112 : Nat := 0xc0c0c0c000000000c0c0c0c0
def w113 : Nat := 0x3f3f3f3f000000003f3f3f3f00000000
def w114 : Nat := 0xcc000000cc000000cc000000cc000000
def w115 : Nat := 0xcc00cc0000000000cc00cc0000000000
def w116 : Nat := 0xcc00cc0000000000cc00cc00
def w117 : Nat := 0x3300ff003300ff003300ff003300ff00
def w118 : Nat := 0xcccc000000000000cccc000000000000
def w119 : Nat := 0xffffffffcccc0000ffffffffcccc0000
def w120 : Nat := 0xcccc000000000000cccc0000
def w121 : Nat := 0x3333ffff000000003333ffff00000000
def w122 : Nat := 0x30303030f0f0f0f030303030f0f0f0f0
def w123 : Nat := 0x33003300ff00ff0033003300ff00ff00
def w124 : Nat := 0x33330000ffff000033330000ffff0000
def w125 : Nat := 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
def w126 : Nat := 0xaaaaaaaa22222222aaaaaaaa22222222
def w127 : Nat := 0xf0f0f0f030303030f0f0f0f030303030
def w128 : Nat := 0xff00ff0033003300ff00ff0033003300
def w129 : Nat := 0xffff000033330000ffff000033330000
def w130 : Nat := 0xf000f00000000000f000f00000000000
def w131 : Nat := 0xf000f00000000000f000f000
def w132 : Nat := 0x50505050000000005050505000000000
def w133 : Nat := 0xc0c0c0ccccccccc0c0c0c0ccccccccc
def w134 : Nat := 0xf000f00ff00ff000f000f00ff00ff00
def w135 : Nat := 0xcccccccc0c0c0c0ccccccccc0c0c0c0c
def w136 : Nat := 0xff00ff000f000f00ff00ff000f000f00
def w137 : Nat := 0xff00000000000000ff00000000000000
def w138 : Nat := 0xffffffffff000000ffffffffff000000
def w139 : Nat := 0xff00000000000000ff000000
def w140 : Nat := 0xffffff0000000000ffffff00000000
def w141 : Nat := 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w142 : Nat := 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa
def w143 : Nat := 0xcc00cccccccccc00cc00cccccccccc
def w144 : Nat := 0xf000f0f0f0f0f000f000f0f0f0f0f0
def w145 : Nat := 0xff0000ffff000000ff0000ffff0000
def w146 : Nat := 0xcccccccc00cc00cccccccccc00cc00cc
def w147 : Nat := 0xf0f0f0f000f000f0f0f0f0f000f000f0
def w148 : Nat := 0xffff000000ff0000ffff000000ff0000
def w149 : Nat := 0xaaaa000000000000aaaa000000000000
def w150 : Nat := 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w151 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w152 : Nat := 0x55550000000000005555000000000000
def w153 : Nat := 0xcccccccccccc0000cccccccccccc
def w154 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f0
def w155 : Nat := 0xff00ff00ff000000ff00ff00ff00
def w156 : Nat := 0xcccccccc0000cccccccccccc0000cccc
def w157 : Nat := 0xff00ff000000ff00ff00ff000000ff00
def w158 : Nat := 0xcccccccc44440000cccccccc44440000
def w159 : Nat := 0x55555555aaaaaaaa55555555aaaaaaaa
def w160 : Nat := 0xffffaaaaaaaa0000ffffaaaaaaaa
def w161 : Nat := 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
def w162 : Nat := 0xc000c00000000000c000c00000000000
def w163 : Nat := 0x3fff3fff000000003fff3fff00000000
def w164 : Nat := 0xc0ffc0ff00000000c0ffc0ff00000000
def w165 : Nat := 0x3f3f0000ffff00003f3f0000ffff0000
def w166 : Nat := 0x3f003f00ff00ff003f003f00ff00ff00
def w167 : Nat := 0xff00ff00c000c000ff00ff00c000c000
def w168 : Nat := 0xff00ff003f003f00ff00ff003f003f00
def w169 : Nat := 0xc000c000ff00ff00c000c000ff00ff00
def w170 : Nat := 0xc000c0c0c0c0c000c000c0c0c0c0c0
def w171 : Nat := 0xc0c0c0c000c000c0c0c0c0c000c000c0
def w172 : Nat := 0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa
def w173 : Nat := 0xcc00000000000000cc00000000000000
def w174 : Nat := 0x33ffffff0000000033ffffff00000000
def w175 : Nat := 0xeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaa
def w176 : Nat := 0x30f030f0f0f0f0f030f030f0f0f0f0f0
def w177 : Nat := 0x33ff0000ffff000033ff0000ffff0000
def w178 : Nat := 0xffff000033ff0000ffff000033ff0000
def w179 : Nat := 0xcc00cc000c000c00cc00cc000c000c00
def w180 : Nat := 0xcc00cc00cc000000cc00cc00cc00
def w181 : Nat := 0xcc00cc000000cc00cc00cc000000cc00
def w182 : Nat := 0xccff00ff00000000ccff00ff00000000
def w183 : Nat := 0x3030f0f0f0f0f0f03030f0f0f0f0f0f0
def w184 : Nat := 0x3300ff00ff00ff003300ff00ff00ff00
def w185 : Nat := 0xff00ff00cc000000ff00ff00cc000000
def w186 : Nat := 0xff00ff003300ff00ff00ff003300ff00
def w187 : Nat := 0xcc000000ff00ff00cc000000ff00ff00
def w188 : Nat := 0xcc0000cccc000000cc0000cccc0000
def w189 : Nat := 0xcccc000000cc0000cccc000000cc0000
def w190 : Nat := 0x30003000f000f00030003000f000f000
def w191 : Nat := 0xcf00cf000f000f00cf00cf000f000f00
def w192 : Nat := 0xc0f0c0f000f000f0c0f0c0f000f000f0
def w193 : Nat := 0x33000000ff00000033000000ff000000
def w194 : Nat := 0xccff000000ff0000ccff000000ff0000
def w195 : Nat := 0xcc00ff000000ff00cc00ff000000ff00
def w196 : Nat := 0xffccccccff000000ffccccccff000000
def w197 : Nat := 0xcccccc0000000000cccccc00000000
def w198 : Nat := 0xf000f00030003000f000f00030003000
def w199 : Nat := 0xf000f0c0f0c0f000f000f0c0f0c0f0
def w200 : Nat := 0xff00000033000000ff00000033000000
def w201 : Nat := 0xff0000ccff000000ff0000ccff0000
def w202 : Nat := 0xff00cc00ff000000ff00cc00ff00
def w203 : Nat := 0xff000000ffccccccff000000ffcccccc
def w204 : Nat := 0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaa
def w205 : Nat := 0xaaa0aaaaaaaaaaa0aaa0aaaaaaaaaaa
def w206 : Nat := 0xccc0ccccccccccc0ccc0ccccccccccc
def w207 : Nat := 0xcccccccc0ccc0ccccccccccc0ccc0ccc
def w208 : Nat := 0xf300f30033003300f300f30033003300
def w209 : Nat := 0xc0ccc0cc00cc00ccc0ccc0cc00cc00cc
def w210 : Nat := 0x33003300f300f30033003300f300f300
def w211 : Nat := 0xffaaffaaafaaafaaffaaffaaafaaafaa
def w212 : Nat := 0xaa00aaa0aaa0aa00aa00aaa0aaa0aa
def w213 : Nat := 0xcc00ccc0ccc0cc00cc00ccc0ccc0cc
def w214 : Nat := 0xff33333300000000ff33333300000000
def w215 : Nat := 0xcccccccccccccc00cccccccccccccc
def w216 : Nat := 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f0
def w217 : Nat := 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
def w218 : Nat := 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa
def w219 : Nat := 0xffccccccccccccccffcccccccccccccc
def w220 : Nat := 0xcccccccccc000000cccccccccc000000
def w221 : Nat := 0xf0f0f0f0f0000000f0f0f0f0f0000000
def w222 : Nat := 0xcccccccc00cccccccccccccc00cccccc
def w223 : Nat := 0xcc000000cccccccccc000000cccccccc
def w224 : Nat := 0xf030f03030303030f030f03030303030
def w225 : Nat := 0xff33000033330000ff33000033330000
def w226 : Nat := 0xcc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0c
def w227 : Nat := 0xcc00cccc0000cccccc00cccc0000cccc
def w228 : Nat := 0xff00ff00ffff0000ff00ff00ffff0000
def w229 : Nat := 0x30303030f030f03030303030f030f030
def w230 : Nat := 0x33330000ff33000033330000ff330000
def w231 : Nat := 0xf0f0f000f0f00000f0f0f000f0f0
def w232 : Nat := 0xcccccc00cccc0000cccccc00cccc
def w233 : Nat := 0xffff0000ff00ff00ffff0000ff00ff00
def w234 : Nat := 0x5050f0f0f0f0f0f05050f0f0f0f0f0f0
def w235 : Nat := 0x8888cccccccccccc8888cccccccccccc
def w236 : Nat := 0xa0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0
def w237 : Nat := 0xff00330033003300ff00330033003300
def w238 : Nat := 0xf0f0000000000000f0f00000
def w239 : Nat := 0xa0a0a0a0a0a00000a0a0a0a0a0a0
def w240 : Nat := 0xaaaafafafafafafaaaaafafafafafafa
def w241 : Nat := 0x5050505050500000505050505050
def w242 : Nat := 0xaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0a
def w243 : Nat := 0xc0c0c0c0c0c00000c0c0c0c0c0c0
def w244 : Nat := 0xcccc0c0c0c0c0c0ccccc0c0c0c0c0c0c
def w245 : Nat := 0xf000f000f0000000f000f000f000
def w246 : Nat := 0xff000f000f000f00ff000f000f000f00
def w247 : Nat := 0xcccc00cc00cc00cccccc00cc00cc00cc
def w248 : Nat := 0x33003300ff00330033003300ff003300
def w249 : Nat := 0xaa00aaaaaa00aa00aa00aaaaaa00aa
def w250 : Nat := 0xffaaffaaaaaaffaaffaaffaaaaaaffaa
def w251 : Nat := 0xcc00cccccc00cc00cc00cccccc00cc
def w252 : Nat := 0x3fff0000ffff00003fff0000ffff0000
def w253 : Nat := 0x33333333c0c0c0c033333333c0c0c0c0
def w254 : Nat := 0x3f3f3f3ff0f0f0f03f3f3f3ff0f0f0f0
def w255 : Nat := 0x3f3f0000ff3f00003f3f0000ff3f0000
def w256 : Nat := 0x30f0f0f0f0f0f0f030f0f0f0f0f0f0f0
def w257 : Nat := 0x33333333cccc000033333333cccc0000
def w258 : Nat := 0x3030f0f0f030f0f03030f0f0f030f0f0
def w259 : Nat := 0x3f0f0000ff0f00003f0f0000ff0f0000
def w260 : Nat := 0x3000f0f0f000f0f03000f0f0f000f0f0
def w261 : Nat := 0xf0c0c0c0f0000000f0c0c0c0f0000000
def w262 : Nat := 0xc0c0c0f0f0f0f000c0c0c0f0f0f0f0
def w263 : Nat := 0xffffffff00000000ffffffff000000
def w264 : Nat := 0xaaffaaaaaaaaaa00aaffaaaaaaaaaa
def w265 : Nat := 0xf0aaf0aaaaaaaaaaf0aaf0aaaaaaaaaa
def w266 : Nat := 0x5555aaaaaaaaaaaa5555aaaaaaaaaaaa
def w267 : Nat := 0xaaaaf0f0f0f0f0f0aaaaf0f0f0f0f0f0
def w268 : Nat := 0x8888c8c8c8c8c8c88888c8c8c8c8c8c8
def w269 : Nat := 0xffaaafaaafaaafaaffaaafaaafaaafaa
def w270 : Nat := 0xaaa0aaa0aaa0aa00aaa0aaa0aaa0aa
def w271 : Nat := 0xccc0ccc0ccc0cc00ccc0ccc0ccc0cc
def w272 : Nat := 0xffffffffffffffff0000000000000000
def w273 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w274 : Nat := 0xffffffffffff0000ffffffffffff0000
def w275 : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w276 : Nat := 0xcccccccccccc0000cccccccccccc0000
def w277 : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w278 : Nat := 0xff00ff00ff000000ff00ff00ff000000
def w279 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w280 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w281 : Nat := 0xeeeeeeeecccccccceeeeeeeecccccccc
def w282 : Nat := 0xffaaffaaff00ff00ffaaffaaff00ff00
def w283 : Nat := 0xffcc0000ffcc0000ffcc0000ffcc0000
def w284 : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w285 : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w286 : Nat := 0xffff0000f0f00000ffff0000f0f00000
def w287 : Nat := 0xffffff0000000000ffffff0000000000
def w288 : Nat := 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w289 : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w290 : Nat := 0xffeeaaaaffcc0000ffeeaaaaffcc0000
def w291 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w292 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def w293 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def w294 : Nat := 0xff00ff00ff00ff000000000000000000
def w295 : Nat := 0xffffffff000000000000000000000000
def w296 : Nat := 0xa000a000a000a000a000a000a000a000
def w297 : Nat := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w298 : Nat := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w299 : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def w300 : Nat := 0xa0a0a0a0a0a0a0a00000000000000000
def w301 : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w302 : Nat := 0xfafafafa00000000fafafafa00000000
def w303 : Nat := 0xfafafafafafafafa0000000000000000
def w304 : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def w305 : Nat := 0xaa00aa0000000000aa00aa0000000000
def w306 : Nat := 0xffffffffaa00aa00ffffffffaa00aa00
def w307 : Nat := 0xaa00aa00aa00aa000000000000000000
def w308 : Nat := 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w309 : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w310 : Nat := 0xffffaaaa00000000ffffaaaa00000000
def w311 : Nat := 0xffffaaaaffffaaaa0000000000000000
def w312 : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w313 : Nat := 0xffffaaaaffff0000ffffaaaaffff0000
def w314 : Nat := 0xaaaaaaaa000000000000000000000000
def w315 : Nat := 0xff00ff00aa00aa00ff00ff00aa00aa00
def w316 : Nat := 0xfafafafafafafafaf0f0f0f0f0f0f0f0
def w317 : Nat := 0xf000f000f000f0000000000000000000
def w318 : Nat := 0xfffff0f000000000fffff0f000000000
def w319 : Nat := 0xfffff0f0fffff0f00000000000000000
def w320 : Nat := 0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w321 : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def w322 : Nat := 0xf0f0f0f0000000000000000000000000
def w323 : Nat := 0xff00ff00f000f000ff00ff00f000f000
def w324 : Nat := 0xfffffffff0f0f0f00000000000000000
def w325 : Nat := 0xfafafafafafafafaaaaaaaaaaaaaaaaa
def w326 : Nat := 0xffffff00ffff0000ffffff00ffff0000
def w327 : Nat := 0xff00ff00000000000000000000000000
def w328 : Nat := 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa
def w329 : Nat := 0xa000a00000000000a000a00000000000
def w330 : Nat := 0xffa0ffa0ff00ff00ffa0ffa0ff00ff00
def w331 : Nat := 0xffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0
def w332 : Nat := 0xffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0
def w333 : Nat := 0xa0a0a0a0a0a00000a0a0a0a0a0a00000
def w334 : Nat := 0xfafafafa000000000000000000000000
def w335 : Nat := 0xfaf0faf0f0f0f0f0faf0faf0f0f0f0f0
def w336 : Nat := 0xfaf0faf0aa00aa00faf0faf0aa00aa00
def w337 : Nat := 0xfaf0faf0faf0faf0aa00aa00aa00aa00
def w338 : Nat := 0xaa00aa00aa000000aa00aa00aa000000
def w339 : Nat := 0xf000a000f000a000f000a000f000a000
def w340 : Nat := 0xf0f0a0a000000000f0f0a0a000000000
def w341 : Nat := 0xff00aa0000000000ff00aa0000000000
def w342 : Nat := 0xfa00fa00f000f000fa00fa00f000f000
def w343 : Nat := 0xfafafafaf0f0f0f00000000000000000
def w344 : Nat := 0xffffaaaaffff0000ffff0000ffff0000
def w345 : Nat := 0xaaaaa0a000000000aaaaa0a000000000
def w346 : Nat := 0xfafafafaf0f0f0f0aaaaaaaa00000000
def w347 : Nat := 0xffaaffaaff00ff00aaaaaaaa00000000
def w348 : Nat := 0xf000f000a000a000f000f000a000a000
def w349 : Nat := 0xfafafafaaaaaaaaaf0f0f0f000000000
def w350 : Nat := 0xffaaffaaaaaaaaaaff00ff0000000000
def w351 : Nat := 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaa
def w352 : Nat := 0xf000f000f0000000f000f000f0000000
def w353 : Nat := 0xfffffafafffffafaaaaaaaaaaaaaaaaa
def w354 : Nat := 0xfa00fa00aa00aa00fa00fa00aa00aa00
def w355 : Nat := 0xfafafafaaaaaaaaaaaaaaaaaaaaaaaaa
def w356 : Nat := 0xfff0fff0ff00ff00f0f0f0f000000000
def w357 : Nat := 0xfa00fa00fa00fa00aa00aa00aa00aa00
def w358 : Nat := 0xfafafafa00000000aaaaaaaa00000000
def w359 : Nat := 0xfff0fff0f0f0f0f0ff00ff0000000000
def w360 : Nat := 0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0
def w361 : Nat := 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa
def w362 : Nat := 0xf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0
def w363 : Nat := 0xffaaffaa00000000aaaaaaaa00000000
def w364 : Nat := 0xfafafafafafaaaaafafafafafafaaaaa
def w365 : Nat := 0xffaaffaaffaaaaaaffaaffaaffaaaaaa
def b0_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b0_R : List Nat := [0, 1, 2]
def b0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[(3,2),(5,4),(3,1),(6,4),(5,1),(6,2)],[],[[]])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_P : List Nat := [198,199,200,201,202,203]
noncomputable def b0_D3 : List StD := ([
([w0,w1,w2],0x1034560125601234)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P 900 p.2 [])
def b0_D2 : List StD := []
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_C3x0 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 16 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_L : LowN true b0_R b0_T 4 := lowSearch b0_B b0_I3 (by decide +kernel)
def b1_T : Nat := 0xfac0fac0fac0fac0fac0fac0fac0fac0
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
def b1_Z : List SliceD := []
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  intro s h; cases h
def b1_C : List (Nat × List (Nat × Nat × Nat)) := []
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[(6,4),(7,5),(6,2),(7,3),(9,8),(9,1),(12,4),(12,8),(11,3)],[],[[]])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_P : List Nat := [198,200,203,205,199,201,202,204,206]
noncomputable def b1_D3 : List StD := ([
([w0,w1,w2,w3],0x102401319012407318026015)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P 900 p.2 [])
def b1_D2 : List StD := []
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_C3x0 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 16 b1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  ))
theorem b1_L : LowN true b1_R b1_T 4 := lowSearch b1_B b1_I3 (by decide +kernel)
def b2_T : Nat := 0xeee0c000eee0c000eee0c000eee0c000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b2_B b0_B b0_L (by decide +kernel)
theorem b2_S1 : SliceN true b2_R b2_T (0xf0f0f0f0,4,[0, 3, 1, 4]) := mkSlice (w:=4) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S2 : SliceN true b2_R b2_T (0xff00ff00,4,[0, 2, 1, 4]) := mkSlice (w:=8) b2_B b1_B b1_L (by decide +kernel)
theorem b2_S3 : SliceN true b2_R b2_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b2_B b0_B b0_L (by decide +kernel)
def b2_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0xf0f0f0f0,4,[0, 3, 1, 4]),(0xff00ff00,4,[0, 2, 1, 4]),(0x88888888,4,[2, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,b2_S1,b2_S2,b2_S3,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[(14,12),(15,13),(26,24),(22,20),(14,10),(21,17),(25,17),(25,9),(14,6),(21,5),(22,18),(26,18),(22,6),(29,13),(15,11),(26,10),(15,7)],[],[[]])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_P : List Nat := [198,201,202,206,203,204,207,0,200,205,199,1,2,212,210,3,259,214,208,209,213,211]
noncomputable def b2_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x1062847290351d1a290351d6282901812018120181190181c0181c0181c01811b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
noncomputable def b2_D5 : List StD := ([
([w0,w1,w5,w2,w3,w4],0x1071a0571a01d6072e04030120120119012071f062c052b0181c011b),
([w0,w1,w6,w2,w3,w4],0x104601d1a03460704282905012012011901201a2d046031e0181c011b),
([w7,w0,w1,w2,w3,w4],0x104601d1a046012012011901a2d046052b011b07046030120181c),
([w0,w1,w2,w8,w3,w4],0x1028701a06035035031d2901201201190119071f042a0181c031e011b),
([w9,w0,w1,w2,w3,w4],0x102870350350120120119071f062c031e011b01a040350120181c)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
noncomputable def b2_D4 : List StD := ([
([w10,w0,w1,w2,w4],0x10350120119071f031e011b046035012042a),
([w11,w0,w1,w3,w4],0x1046012012071f042a011b0350350119031e)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P 900 p.2 [])
def b2_D3 : List StD := []
theorem b2_I3 : LevelN true b2_T 3 b2_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C4x0 : levelOK true b2_T b2_t 3 (b2_D3.map Prod.fst) ((b2_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I4 : LevelN true b2_T 4 b2_D4 := levelStep b2_B b2_W b2_I3 (chunks 16 b2_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C5x0 : levelOK true b2_T b2_t 4 (b2_D4.map Prod.fst) ((b2_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I5 : LevelN true b2_T 5 b2_D5 := levelStep b2_B b2_W b2_I4 (chunks 16 b2_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2_C6x0 : levelOK true b2_T b2_t 5 (b2_D5.map Prod.fst) ((b2_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := levelStep b2_B b2_W b2_I5 (chunks 16 b2_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C6x0
  ))
theorem b2_L : LowN true b2_R b2_T 7 := lowSearch b2_B b2_I6 (by decide +kernel)
def b3_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b3_R : List Nat := [0, 1, 2, 3]
def b3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[],[],[[]])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_P : List Nat := [0]
noncomputable def b3_D4 : List StD := ([
([w0,w1,w2,w3],0x1010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P 900 p.2 [])
def b3_D3 : List StD := []
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b3_C4x0 : levelOK true b3_T b3_t 3 (b3_D3.map Prod.fst) ((b3_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 16 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
theorem b3_L : LowN true b3_R b3_T 5 := lowSearch b3_B b3_I4 (by decide +kernel)
def b4_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0xaaaaaaaa,5,[1, 2, 3, 4]) := mkSlice (w:=1) b4_B b3_B b3_L (by decide +kernel)
theorem b4_S1 : SliceN true b4_R b4_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b4_B b0_B b0_L (by decide +kernel)
theorem b4_S2 : SliceN true b4_R b4_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b4_B b0_B b0_L (by decide +kernel)
def b4_Z : List SliceD := [(0xaaaaaaaa,5,[1, 2, 3, 4]),(0x44444444,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,b4_S1,b4_S2,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[(21,17),(14,12),(22,20),(14,10),(14,6),(24,16),(21,5),(24,8),(15,13),(15,7),(22,6),(21,13),(25,17),(25,9)],[],[[]])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_P : List Nat := [199,201,198,200,202,204,203,2,205,206,0,259,1,207,208,210,209,211]
noncomputable def b4_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x10576191c01d2301d3201814018140181d301b1801b1801b1801b1d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
noncomputable def b4_D5 : List StD := ([
([w0,w1,w2,w8,w3,w4],0x10562901907023023021d1c01401401181c0123061f051e01b18023011a),
([w0,w1,w2,w3,w4,w12],0x10605071929021d1c02302301181c014014012301b180192a0728023011a),
([w9,w0,w1,w2,w3,w4],0x10671c0230230140140123061f0728023011a0190502301401b18),
([w13,w0,w1,w2,w3,w4],0x105191c02302301401401230192a051e023011a060702301401b18)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
noncomputable def b4_D4 : List StD := ([
([w14,w0,w2,w3,w4],0x1057023023061f051e0230140140123011a),
([w11,w0,w1,w3,w4],0x1057014014061f051e011a0230230123023),
([w0,w15,w2,w3,w4],0x10619023023014014012306190728023011a),
([w0,w1,w16,w3,w4],0x107192902302301401401230192a0728023011a),
([w9,w13,w0,w1,w2],0x10123023011a023014061f023014051e029)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P 900 p.2 [])
def b4_D3 : List StD := []
theorem b4_I3 : LevelN true b4_T 3 b4_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C4x0 : levelOK true b4_T b4_t 3 (b4_D3.map Prod.fst) ((b4_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I4 : LevelN true b4_T 4 b4_D4 := levelStep b4_B b4_W b4_I3 (chunks 16 b4_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C5x0 : levelOK true b4_T b4_t 4 (b4_D4.map Prod.fst) ((b4_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I5 : LevelN true b4_T 5 b4_D5 := levelStep b4_B b4_W b4_I4 (chunks 16 b4_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b4_C6x0 : levelOK true b4_T b4_t 5 (b4_D5.map Prod.fst) ((b4_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := levelStep b4_B b4_W b4_I5 (chunks 16 b4_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C6x0
  ))
theorem b4_L : LowN true b4_R b4_T 7 := lowSearch b4_B b4_I6 (by decide +kernel)
def b5_T : Nat := 0xe800e800e800e800e800e800e800e800
def b5_R : List Nat := [0, 1, 2, 3]
def b5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
theorem b5_S0 : SliceN true b5_R b5_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b5_B b0_B b0_L (by decide +kernel)
def b5_Z : List SliceD := [(0xff00,4,[0, 1, 2])]
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  unfold b5_Z
  simp only [List.forall_mem_cons]
  exact ⟨b5_S0,by simp⟩
def b5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[],[],[[]])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_P : List Nat := [0]
noncomputable def b5_D4 : List StD := ([
([w0,w1,w2,w3],0x1010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P 900 p.2 [])
def b5_D3 : List StD := []
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b5_C4x0 : levelOK true b5_T b5_t 3 (b5_D3.map Prod.fst) ((b5_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 16 b5_D4 1 (by omega) (by decide +kernel) (by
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
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],[[]])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_P : List Nat := [0]
noncomputable def b6_D4 : List StD := ([
([w0,w1,w2,w3],0x1010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P 900 p.2 [])
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b6_C4x0 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 16 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_L : LowN true b6_R b6_T 5 := lowSearch b6_B b6_I4 (by decide +kernel)
def b7_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b7_R : List Nat := [0, 1, 2, 3]
def b7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
def b7_Z : List SliceD := []
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  intro s h; cases h
def b7_C : List (Nat × List (Nat × Nat × Nat)) := []
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[(7,6),(9,8),(7,5),(10,8),(7,3),(12,8),(9,1),(10,2),(12,4),(11,3),(13,5),(10,3),(14,6),(9,3),(9,5)],[],[[]])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_P : List Nat := [198,199,200,201,202,203,204,205,259,206,207,208,210,209,211,212]
noncomputable def b7_D5 : List StD := ([
([w0,w1,w2,w3],0x105671a190347181903456190127181901256190123419)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
noncomputable def b7_D4 : List StD := ([
([w17,w0,w1,w2,w3],0x105607180560271805602419071b0560301),
([w0,w1,w18,w2,w3],0x1056071a056037180356040171801560201319),
([w19,w0,w1,w2,w3],0x1056071805601718015601419071805190302),
([w20,w0,w1,w2,w3],0x10560371803560271805603219071805190401),
([w21,w0,w1,w2,w3],0x1071a0340340271802619034071c0503401),
([w0,w1,w2,w22,w3],0x107180571a060340340340171802015190134),
([w23,w0,w1,w2,w3],0x1071a03403401718016190134071805031902),
([w24,w0,w1,w2,w3],0x10571a0340340271805219034071a06031901),
([w25,w0,w1,w2,w3],0x105603403401181e01560134070519031902),
([w0,w1,w2,w3,w26],0x101805190560319034034010271e056034),
([w27,w0,w1,w2,w3],0x10560340340218190560340705603401),
([w28,w0,w1,w2,w3],0x1056034034017190156013401805603402),
([w0,w29,w1,w2,w3],0x1071a071804619071d0503012012012012),
([w0,w1,w2,w30,w3],0x107180571a06037180403519012012012012),
([w31,w0,w1,w2,w3],0x1071a0371803619012012012071805040119),
([w32,w0,w1,w2,w3],0x10571a071805419012012012071a06030119),
([w0,w33,w1,w2,w3],0x10560371f03560180519040120120120119),
([w0,w1,w2,w3,w34],0x10705190560304181f0560119012012012),
([w35,w0,w1,w2,w3],0x10560741905601201201201805603012),
([w36,w0,w1,w2,w3],0x105603181903560120120120705604012),
([w0,w1,w5,w2,w3],0x10572801a0603403403190120120119012),
([w0,w1,w2,w3,w37],0x10705061a2803190340340119012012012),
([w38,w0,w1,w2,w3],0x10761903403401201201201a05034012),
([w39,w0,w1,w2,w3],0x1051a190340340120120120706034012)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
noncomputable def b7_D3 : List StD := ([
([w17,w18,w2,w3],0x10560271a0560171b0156019),
([w0,w1,w40,w3],0x10560340340171801560134),
([w0,w1,w41,w3],0x105607180354012012012),
([w19,w20,w2,w3],0x1056014014032032019),
([w0,w1,w42,w3],0x1056037180356012012012),
([w0,w43,w1,w3],0x1034056034027180340152),
([w21,w1,w22,w3],0x1027180340340171c0190134),
([w0,w44,w2,w3],0x10560340340171801560134),
([w0,w45,w2,w3],0x1071a034034012012012),
([w23,w24,w1,w3],0x10340160160520352019),
([w0,w46,w2,w3],0x10571a034034012012012),
([w47,w0,w2,w3],0x1056027180560340340132),
([w0,w48,w2,w3],0x105603403401181b01560134),
([w49,w0,w2,w3],0x1056012012034034012),
([w0,w1,w50,w3],0x105603403401181c01560134),
([w51,w0,w1,w3],0x1034012012056034012),
([w0,w52,w2,w3],0x10560340340271a0560132),
([w53,w0,w2,w3],0x1056012012034034012),
([w0,w1,w54,w3],0x1056034034027180152034),
([w55,w0,w1,w3],0x1034012012056034012),
([w27,w28,w1,w2],0x103405603401701701e),
([w0,w29,w30,w3],0x107180371d019012012012),
([w56,w1,w2,w3],0x1056037180356012012012),
([w57,w1,w2,w3],0x1071a034034012012012),
([w31,w32,w0,w3],0x101203601360540154019),
([w58,w1,w2,w3],0x10571a034034012012012),
([w59,w1,w2,w3],0x10560718056012012012),
([w1,w60,w2,w3],0x10560120120371b0356012),
([w61,w1,w2,w3],0x1056034034012012012),
([w0,w1,w62,w3],0x10560371d0356012012012),
([w63,w0,w1,w3],0x1034012012056034012),
([w64,w1,w2,w3],0x105604181a056012012012),
([w65,w1,w2,w3],0x1056034034012012012),
([w0,w1,w66,w3],0x105607180354012012012),
([w67,w0,w1,w3],0x1034012012056034012),
([w35,w36,w0,w2],0x1012056012031801201f),
([w1,w2,w68,w3],0x10120571c012034012034),
([w69,w1,w2,w3],0x1056034034012012012),
([w0,w2,w70,w3],0x10340571d034012012012),
([w71,w0,w2,w3],0x1056012012034034012),
([w72,w1,w2,w3],0x10181a034034012012012),
([w73,w1,w2,w3],0x1056034034012012012),
([w0,w74,w2,w3],0x1071a034034012012012),
([w75,w0,w2,w3],0x1056012012034034012),
([w38,w39,w0,w1],0x1012034012034012028)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
noncomputable def b7_D2 : List StD := ([
([w76,w2,w3],0x1056012012),
([w77,w1,w3],0x1034012012),
([w78,w0,w3],0x10120340134)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P 900 p.2 [])
def b7_D1 : List StD := []
theorem b7_I1 : LevelN true b7_T 1 b7_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C2x0 : levelOK true b7_T b7_t 1 (b7_D1.map Prod.fst) ((b7_D2.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I2 : LevelN true b7_T 2 b7_D2 := levelStep b7_B b7_W b7_I1 (chunks 16 b7_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C2x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C3x0 : levelOK true b7_T b7_t 2 (b7_D2.map Prod.fst) ((b7_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C3x1 : levelOK true b7_T b7_t 2 (b7_D2.map Prod.fst) ((b7_D3.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C3x2 : levelOK true b7_T b7_t 2 (b7_D2.map Prod.fst) ((b7_D3.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I3 : LevelN true b7_T 3 b7_D3 := levelStep b7_B b7_W b7_I2 (chunks 16 b7_D3 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C3x0
  · exact b7_C3x1
  · exact b7_C3x2
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C4x0 : levelOK true b7_T b7_t 3 (b7_D3.map Prod.fst) ((b7_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C4x1 : levelOK true b7_T b7_t 3 (b7_D3.map Prod.fst) ((b7_D4.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := levelStep b7_B b7_W b7_I3 (chunks 16 b7_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C4x0
  · exact b7_C4x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b7_C5x0 : levelOK true b7_T b7_t 4 (b7_D4.map Prod.fst) ((b7_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 16 b7_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  ))
theorem b7_L : LowN true b7_R b7_T 6 := lowSearch b7_B b7_I5 (by decide +kernel)
def b8_T : Nat := 0xff88c080e0000000ff88c080e0000000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5]
def b8_E : List (Nat × Nat × Nat) := [(0,28,29),(1,28,30),(2,25,29),(3,21,29),(4,13,29),(5,7,39)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xcccccccccccccccc,7,[0, 3, 2, 4, 5]) := mkSlice (w:=2) b8_B b2_B b2_L (by decide +kernel)
theorem b8_S1 : SliceN true b8_R b8_T (0xff00ff00ff00ff00,7,[0, 1, 2, 5, 4]) := mkSlice (w:=8) b8_B b4_B b4_L (by decide +kernel)
theorem b8_S2 : SliceN true b8_R b8_T (0x4444444444444444,5,[2, 4, 5, 3]) := mkSlice (w:=2) b8_B b5_B b5_L (by decide +kernel)
theorem b8_S3 : SliceN true b8_R b8_T (0x8888888888888888,5,[3, 2, 4, 5]) := mkSlice (w:=3) b8_B b3_B b3_L (by decide +kernel)
theorem b8_S4 : SliceN true b8_R b8_T (0x5050505050505050,5,[1, 4, 5, 3]) := mkSlice (w:=4) b8_B b5_B b5_L (by decide +kernel)
theorem b8_S5 : SliceN true b8_R b8_T (0xaa00aa00aa00aa00,5,[1, 2, 5, 4]) := mkSlice (w:=9) b8_B b3_B b3_L (by decide +kernel)
theorem b8_S6 : SliceN true b8_R b8_T (0xaaaa0000aaaa0000,4,[1, 2, 3, 5]) := mkSlice (w:=17) b8_B b1_B b1_L (by decide +kernel)
theorem b8_S7 : SliceN true b8_R b8_T (0xaaaaaaaa00000000,4,[2, 3, 4, 1]) := mkSlice (w:=33) b8_B b1_B b1_L (by decide +kernel)
theorem b8_S8 : SliceN true b8_R b8_T (0xc0c0c0c0c0c0c0c0,4,[0, 4, 3, 5]) := mkSlice (w:=6) b8_B b1_B b1_L (by decide +kernel)
theorem b8_S9 : SliceN true b8_R b8_T (0x4400440044004400,4,[2, 4, 5]) := mkSlice (w:=10) b8_B b0_B b0_L (by decide +kernel)
theorem b8_S10 : SliceN true b8_R b8_T (0xcccc0000cccc0000,4,[0, 2, 3, 5]) := mkSlice (w:=18) b8_B b1_B b1_L (by decide +kernel)
theorem b8_S11 : SliceN true b8_R b8_T (0xf000f000f000f000,5,[0, 1, 5, 4]) := mkSlice (w:=12) b8_B b6_B b6_L (by decide +kernel)
theorem b8_S12 : SliceN true b8_R b8_T (0xf0f00000f0f00000,6,[0, 1, 5, 3]) := mkSlice (w:=20) b8_B b7_B b7_L (by decide +kernel)
theorem b8_S13 : SliceN true b8_R b8_T (0xf0f0f0f000000000,4,[0, 4, 3, 1]) := mkSlice (w:=36) b8_B b1_B b1_L (by decide +kernel)
def b8_Z : List SliceD := [(0xcccccccccccccccc,7,[0, 3, 2, 4, 5]),(0xff00ff00ff00ff00,7,[0, 1, 2, 5, 4]),(0x4444444444444444,5,[2, 4, 5, 3]),(0x8888888888888888,5,[3, 2, 4, 5]),(0x5050505050505050,5,[1, 4, 5, 3]),(0xaa00aa00aa00aa00,5,[1, 2, 5, 4]),(0xaaaa0000aaaa0000,4,[1, 2, 3, 5]),(0xaaaaaaaa00000000,4,[2, 3, 4, 1]),(0xc0c0c0c0c0c0c0c0,4,[0, 4, 3, 5]),(0x4400440044004400,4,[2, 4, 5]),(0xcccc0000cccc0000,4,[0, 2, 3, 5]),(0xf000f000f000f000,5,[0, 1, 5, 4]),(0xf0f00000f0f00000,6,[0, 1, 5, 3]),(0xf0f0f0f000000000,4,[0, 4, 3, 1])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,b8_S1,b8_S2,b8_S3,b8_S4,b8_S5,b8_S6,b8_S7,b8_S8,b8_S9,b8_S10,b8_S11,b8_S12,b8_S13,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(12,[]),(1,[]),(2,[]),(3,[]),(4,[]),(9,[]),(12,[(0,0,1)]),(12,[(3,0,1)]),(7,[]),(5,[]),(12,[(0,0,3)]),(12,[(3,0,3)]),(12,[(0,0,2)]),(12,[(1,0,2)]),(13,[]),(12,[(2,0,2)]),(12,[(3,0,2)]),(8,[]),(11,[]),(12,[(0,1,3)]),(10,[]),(12,[(0,1,2)]),(12,[(2,1,2)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(12,[(0,2,3)]),(12,[(3,2,3)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(0,[(2,3,4)]),(1,[(3,3,4)]),(6,[]),(12,[(2,0,2),(2,1,4)]),(12,[(3,1,3)]),(12,[(1,1,2)]),(12,[(3,1,2)]),(12,[(0,1,3),(1,0,4)]),(12,[(0,1,3),(2,0,4)]),(12,[(2,1,2),(1,0,4)]),(12,[(2,1,2),(2,0,4)]),(12,[(2,1,3)]),(1,[(1,3,4)]),(12,[(1,2,3)]),(12,[(2,2,3)]),(1,[(2,3,4)]),(11,[(1,0,2)]),(12,[(0,2,3),(1,0,4)]),(12,[(0,2,3),(2,0,4)]),(12,[(0,2,3),(2,1,4)]),(1,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(2,2,5)]),(1,[(0,3,4),(2,2,5)]),(5,[(0,0,2)]),(12,[(1,1,2),(0,1,2)]),(3,[(0,0,2)]),(0,[(0,2,4),(2,3,5)]),(3,[(2,0,3)]),(5,[(2,0,3)]),(1,[(1,3,4),(0,1,5)]),(12,[(1,2,3),(0,1,4)]),(12,[(3,0,2),(2,1,4)])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[(29,28),(39,38),(30,28),(39,37),(51,50),(29,25),(30,26),(29,21),(30,22),(29,13),(30,14),(39,7),(46,14),(51,49),(56,24),(39,35),(56,48),(51,35),(46,38),(46,44),(46,42),(57,49),(51,19),(56,40),(46,15),(58,50),(60,44),(31,23),(31,15),(60,28),(58,26),(47,45),(47,15),(57,41),(61,53),(55,23),(58,42),(31,27),(46,54),(29,53),(29,45),(57,25),(47,43),(55,53),(30,54),(39,15),(39,23),(30,27),(56,27),(39,45),(51,43),(56,54)],[],[[]])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_P : List Nat := [198,203,199,205,207,213,200,215,201,216,259,209,204,6,202,208,9,206,212,3,4,214,220,211,5,1,210,221,22,217,19,15,10,218,0,26,2,23,32,18,27,21,28,227,219,29,17,30,223,25,14,31,224,228,20,13,24,51,52,16,239,47,48,234,49,36,46,43,225,55,236,230,41,44,53,50,34,33,222,37,12,232,237,235,242,238,35,229,39,40,226,54,38,245,7,11,231,42,45,61,8,240,249,246,243,56,247,248,241,57,58,244,59,60,233]
noncomputable def b8_D9 : List StD := ([
([w0,w1,w2,w3,w4,w79],0x105183a1c1b041a4d1c1b044d181a3a1b0263a2b1b0263a518023a62e4d1b07194b2b1b05283a194b1b042a4d194b1b021d3a384b1b0131c3b1b0133a5281b01342a4d1b011f21d3a1b0137194b1b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D8 : List StD := ([
([w17,w0,w1,w2,w3,w4,w79],0x105181c2b1bf1b01e41a01e41a03926039260391e604b73e04b573e04b471e04b273902c2d02c2d02c2d02c2d04b12c02c2d02c2d02c2d02c62d04b192c04b),
([w20,w0,w1,w2,w3,w4,w79],0x105181cd1c291b01e41a01e41a026392b291b02639181cd01e42e04b192b1b04b5193804b41e04b2193802c2d02c2d02c2d02c2d04b12c02c2d02c2d02c2d02c2d03904b),
([w21,w0,w1,w2,w3,w4,w79],0x103a51801e41a01e3a1a0391d4a0391d4a0391e2e02c71902c3a502c41e02c393802c1c1f1b02c3a502c41e03a1f2c02c71902c1c1b02c3a502c41e02d02c71903a),
([w24,w0,w1,w2,w3,w4,w79],0x103a51804941a03a51803926039260392602d71902d3a502d471902d39202d3902d3902d3903a1f2c02d71902d3902d3902d3902c02d71903a),
([w25,w0,w1,w2,w3,w4,w79],0x105181c2b1c81b04d2a1a04d2a1a039260392604d39602c71902c571904d2c1902c39202c4902c4904d32c02c4902c71902c4902c4902d02c4902c74904d),
([w28,w0,w1,w2,w3,w4,w79],0x105181a91c291b04d45d04d4181b026392b291b02639181a904d45d02d71902d571904d2d402d273802d1e02d1e04d32c02d1e02d71902d1e02d1e02c02d1e02d71904d),
([w80,w0,w1,w2,w3,w4,w79],0x103a283c01e41a01e3a1a03926039260391e602c71902c3a1902c41e02c39202c31c1b03a32c02c41e02c3a202c71902c2f1b02d02c41e02c3a202c73803a),
([w81,w0,w1,w2,w3,w4,w79],0x103a51804941a0493a1a03a2603a260493a602d71902d3a502d49402d3a202d33b1b03a32c02d2a4902d3a1d02d71902d2b1b02c02d2a4902d3a1d02d71903a),
([w82,w0,w1,w2,w3,w4,w79],0x105183b2b29781b01e41a01e41a03926039260391e602c71902c571902c41e02c39202c119f1b02c151b02c141e02c123902c171902d02c183a1b02c5d1e02c63902c71902c3),
([w0,w1,w2,w3,w4,w79,w83],0x102c02d283a1b05186b1c291b02d2a4904941a04941a02d1d391b026392f294802639186b04942e02d71902d71902d571902d49402d273802d102d319f1b02d2831f02d2a4902d1d31f02d719),
([w84,w0,w1,w2,w3,w4,w79],0x105183b2b297c1b01e41a01e41a03926039260391e602c71902c571902c41e02c39202c31b02c531f02c41e02c23902c71902d02c53a1b02c41e02c23902c74b1b02c1),
([w85,w0,w1,w2,w3,w4,w79],0x105185f1c291b04941a04941a026392f291b02639185f04942e02d71902d571902d49402d273802d11b02d1281b02d12a4902d11d1b02d171902c02d3c3a1b02d1a4902d4a391b02d73e02d3),
([w0,w29,w1,w2,w3,w4,w79],0x103a518041a1e1c1b03a51803a22f1b03a251803a22e1b04b382b1b04b3a504b4383f04b3a01c2f581b03a528042a1e581b04b0390132c2d03a5280132c2d03a21f2c04b138390132c2d),
([w0,w33,w1,w2,w3,w4,w79],0x105186f1c1b04d42e04d4181b0263f2f1b0263f186f04d42e04b192b1b04b5193804b4d04b2193801e1c1b01e53a1b04b01e2391b04d01e1301e1304d42e01e11f04b11e01e11b),
([w0,w86,w1,w2,w3,w4,w79],0x103a53c041a1e1c1b03a51a1b03a2603a2603a2604b192b1b04b3a04b4193e04b3a201c2f5a1b04b042a1e5a1b03a21d03a0132c2d03a53c0132c2d03a21d04b1193e011f2c2d),
([w0,w87,w1,w2,w3,w4,w79],0x105183d1b041a1e1b041a1e183d1b0263d2b1b0263d5180263d2e1e1b04b2b1b04b571b04b471b04b271b04b05183d1b041a1e1b026393d1b04b191b0132c2d0132c2d0132c2d011f2c2d04b171b0132c2d),
([w88,w0,w1,w2,w3,w4,w79],0x105184e291b041a1e291b041a1e184e1b0264e2b480264e5180264e2e1e1b04b2b1b04b5193804b4193e04b219380132c2d0132c2d0132c2d011f2c2d04b1193e04b0528293a4e1b042a1e291b021d48391b04b71b012c2d1b),
([w0,w1,w5,w2,w3,w4,w79],0x103a51804d1c2e1b04d3a1803f62f1b03f6183a04d3a03f1c1b03f3a1803904d07191e2b1b03a52804d192e6903f6381b03f194b1b013394903a52804d32e5d03f61f1e03f32c2d0133949),
([w0,w1,w89,w2,w3,w4,w79],0x103a518041a3f2f481b03a51803a2f1b03a251803a22e1b03903a56d041a3f481b03a61b0719792b481b03a528042a3f19791b03a21d071979481b013392f481b03a5280133943f1b03a21d013392d481b0133919791b),
([w90,w0,w1,w2,w3,w4,w79],0x103a518041a3f2f291b03a51803a2f1b03a51803a64a07196a2b291b03a528042a3f196a1b03a6381b013392f2903a528013392903a64a013392903903a518041a3f291b03a21b07194b296a1b013392d29),
([w0,w1,w2,w8,w3,w4,w79],0x103a1c181b04d1c1a1b04d3a01c2b1b04d03a03a2603a2604d3a603a2607191e2b1b03a19181b04d191a1b07191e1b03a21d013491e03a3181e04d31a1b013491e03a21d0134971e),
([w0,w1,w2,w91,w3,w4,w79],0x105184c1c1b04d1c1b04d4181b04d053c4c1b04d1a1b0263f2f1b0263f184c04d461b024a3f1b07191e1b05287191e4c1b04d42a073e1e1b021d3f381e1b013491e013491e04d42a01491e1b011f491e0134971e),
([w92,w0,w1,w2,w3,w4,w79],0x10518591c291b04d1c1b04d1a2e0263f2f480263f185904d61a2e07191e291b052859191e1b04d191a2e021d3f381e1b013491e013491e04d31a5d011f491e0134971e04d0518293a591b04d41b0263f481b07191e291b013491e),
([w0,w1,w2,w3,w93,w4,w79],0x103a1c1b03a03a181b041a5e1c1b03a51a1b042e5e1b03a2603a2603a21b03a2607195b1b03a52807385b1b042a5e195b1b03a21d0131c3b1b03a528011f2c2d1b01342a5e1b03a21d0137195b1b),
([w94,w0,w1,w2,w3,w4,w79],0x103a1c1b041a6c1c291b03a1a183c03a2603a2603a26071968291b03a19183c042a6c19681b03a21d013291c3b03a3183c013292a6c1b03a21d013297681b03a03a51b041a4d296c1b03a2607194b29681b013292c2d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D7 : List StD := ([
([w17,w0,w1,w2,w3,w93,w4,w79],0x101bf1c02f018041a041a042e02602602391b026073e0528074b1b042a021d011c3b01528012c2d0142a0121d05b101c3b051bb02c2d0418d02601903),
([w94,w17,w0,w1,w2,w3,w4,w79],0x101bf1c041a041a026026026073e073e042a021d011c3b01183c0142a0121d068101c3b0183c0418d0260190302f05041a026073e012c2d02c2d),
([w20,w0,w87,w2,w3,w4,w79],0x102952b1b0291e401e41a02922b5c02651801e42e04b0518193801e41a026193802c2d02c2d02c2d02c2d02c2d02c2d02c2d02c2d02c2d02c2d04b),
([w20,w0,w1,w89,w2,w3,w4,w79],0x10518041a041a0392f025180242e01c056d041a060192f2b0528042a021d01938012f2b015280142a0121d012c2d079102f6e0528042a021d02c2d0703),
([w20,w0,w1,w2,w3,w93,w4,w79],0x1029502f018041a041a042e02602602391b0260191c1b052801938042a021d011c3b01528012c2d0142a0121d05b101c3b052802c2d042a021d0703),
([w0,w1,w2,w3,w4,w79,w95],0x102c0296b280296b50291e2a0291e401e6b1a039291d039291d0391d60391e602c29702c29702c6b502c41e02c393806b2d2902c481c02c2902c2902c2902c719),
([w96,w0,w1,w2,w3,w4,w79],0x105f51801e41a01e5f1a03924a03924a0391e2e02c71902c5f502c41e02c39202c11f02c5f502c11f02c5f202c11f02c05f51801e41a03924a02c73e05f48),
([w85,w21,w1,w2,w3,w4,w79],0x105f51804941a0495f1a0391d4a0391d4a039492e02c71902c5f502c49402c393802c11c2902c5f502c49402d02c12d02c02d5f3c02d1e1a02d394a02c493e048),
([w25,w0,w1,w2,w3,w93,w4,w79],0x101c81c02f01802a1a052a1a02a2e02602602391b0260719052807380719021d031c3b0528031f05e3021d071901c198052802c4904021d071b801),
([w94,w25,w0,w1,w2,w3,w4,w79],0x101c81c02a1a02a1a026026026071907190719021d031c3b031f06c3021d071901c1980181c904021d071b80102f0502a1a0260719032c2d02c49),
([w28,w0,w1,w89,w2,w3,w4,w79],0x10518045d045180392f025180245d01c056d041aa06071905280418d021d0719032f2b05280394021d031f071902f2b052802a021d02d1e071901),
([w28,w0,w1,w2,w8,w4,w79],0x101a91c181b045d1c2b04d01a92601a92601a92601e71901e1a91901e471901e1a920491e0491e0491e0491e04971e0491e0491e01a91e0491e04971e04d),
([w28,w0,w1,w2,w3,w93,w4,w79],0x1029502f018045d0451b045d02602602391b0260719052807380418d021d031c3b0528031f05e3021d071901c3b052802d1e02a021d071901),
([w0,w1,w2,w3,w4,w79,w97],0x102c0296b280296b280291e2a0291e401e6b1a039291d039292039260391e602c29702c29702c6b1902c41e02c39206b2d2902c482f02c2902c2902c2902c719),
([w98,w0,w1,w2,w3,w4,w79],0x105f53c01e41a01e5f1a03926039260391e602c71902c5f502c41e02c39202c1302c5f502c1302c5f202c1302c05f53c01e41a0392602c71905f32c),
([w85,w80,w1,w2,w3,w4,w79],0x105f283c04941a0495f1a039260392603949602c71902c5f1902c49402c39202c12f2902d02c49402c5f202c12d02c02d5f302d1e302d394a02c493e01f2c2d),
([w0,w1,w2,w3,w4,w79,w99],0x102d0297c50297c50492940492940497c1a0297c20297c207c260497c602d291b02d29702d7c502d49402d7c207c2c2902d482b02d7c302d2a4902d7c1d02d719),
([w0,w100,w1,w2,w3,w4,w79],0x1029785049294049781a0297820782604978602d29702d78502d49402d78202d02978504929402978202d29702d1302d782802d1302d781d02d1307832c),
([w81,w82,w1,w2,w3,w4,w79],0x1029785049294049781a0392920392603949602c29702c78502c49402c39202d02c2902c2902c2902c71902d12b2902c02d1e2a02d391d02c4910291f),
([w101,w0,w1,w2,w3,w4,w79],0x1029781c0291e401e781a039292039260391e602c29702c781902c41e02c39202c1302c2902c2902c2902c130781c2d02c0291e403929202c2970782c),
([w82,w1,w2,w3,w4,w79,w83],0x102c02d1281b029519f4f02d1e2a04929404941a02d391d0392920392603949602c49102c29702c571902c49402c3920291b02d02c2902c2902c2902c719),
([w82,w0,w1,w2,w3,w93,w4,w79],0x1029502b018041a041a042e02602602391b026071905280738042a021d013b19f01528012c2d0142a0121d0171901c05290782d045d026071903),
([w0,w1,w102,w2,w3,w4,w79],0x106b4850494840496b1a0391d2f290391d186b039492e03906b4828049482a02d02d48702d6b502d49402d393802d48702d3902d3902d3902d6b1d06b2d02d719),
([w0,w1,w2,w3,w93,w4,w79,w83],0x103b052804f1c01b02f018042a041a041a042e021d02602602391b0260719071905280738042a021d01031c19f0528031f042a021d0719),
([w0,w1,w2,w3,w103,w4,w79],0x104f281c2906b1c2c02d04941a0494f1a0494f2a06b2604f2866b04f6b1d0496b602d71902d4f1902d4f702d49402d6b202d33b1b02d6b2806b2d02d2a4902d6b1d02d719),
([w0,w104,w2,w3,w4,w79],0x105183b2b2919e1b01e41a01e41a03926039260391e602c71902c571902c41e02c39202c1302c1302c1302c11f02c13),
([w0,w1,w2,w3,w105,w4,w79],0x107c51c2907c4f02c01e41a01e7c1a01e42a039260392603921d0391e602c71902c7c502c71902c41e02c39202c31c1b02c7c507c2c02c41e02c7c202c719),
([w84,w85,w1,w2,w3,w4,w79],0x102954f1b04929404941a0392920392603949602c29702c571902c49402c39202c02d31f02d1e302d394a02c493e02d02c151b02c49402c123902c12d0291b),
([w84,w85,w1,w2,w3,w4],0x104941a0392603949602c571902c49402c39202d31f02d1e302d394a02c493e02c11c02c49402c12f02c11c02c19f2d),
([w84,w0,w1,w2,w3,w93,w4,w79],0x1029502b018041a041a042e02602602391b026071905280738042a021d033b1b0528031f042a021d071901c052804f042a021d075b1b01),
([w106,w0,w1,w2,w3,w4,w79],0x105f51804941a0495f1a0394a2f1b0394a184f039492e02d71902d5f502d49402d393802d3902d3902d3902d5f4a02d11f03905f51804941a02d02d73e05f2d),
([w107,w0,w1,w2,w3,w4,w79],0x104f1c3c1b04941a0494f1a05f2604f65f0495f602d71902d4f1902d49402d5f202d1302d5f302d1302d5f1d02d1305f1c2c02d0494f1a04f5f602d4f1905f2d),
([w85,w0,w1,w89,w2,w3,w4,w79],0x10518041a041a0392f025180242e01c056d041a0607190528042a021d07190392f015280142a0121d01480171902b053c041a02391b039073e03),
([w85,w0,w1,w2,w3,w93,w4,w79],0x104f1c02f018041a041a042e02602602391b026071905280738042a021d011c1b01528012c2d0142a0121d0171903b053a1b05f2c041a024a073e03),
([w0,w108,w29,w1,w2,w3,w4,w79],0x10518042e04518021c2f025180242e01c2b0528046901e201c2f052805840601901c3b052802a01e03f04d013013013011f013013012c2d),
([w0,w108,w1,w2,w3,w4,w79],0x106f51801e42e01e6f1803f2603f2601e6f601e192b1b01e6f501e46901e3f201c3b291b06f52805801e03f01e1301e6f501e1301e3f201e1301e12d1b),
([w109,w0,w1,w2,w3,w4,w79],0x1019d51801e2a1a01e19d1a05826058260581e6058192b1b05819d50583f190582601e1301e19d501e130581e205811e0582b291b05854f19d04581e01e03f0581e1),
([w0,w110,w29,w1,w2,w3,w4,w79],0x10518041a041a022f5c025180242e0382f2b0528042a07920582f0528042a01d0701c053a1b041a01b048029013013013011f013013013),
([w0,w110,w1,w2,w3,w4,w79],0x103d518041a2f2b03d51803d22f1b03d251803d22e1b0797380793d507947380793d205803d51b041a4d1b063d1b0480132f2b03d52801342a03d21d07917380132c2d),
([w0,w1,w2,w3,w4,w79,w111],0x10292f02954f1af02951c1eb02944d1b02941c3b041a51802925802958205826058260294b39029581b058519380584193e0582602913029130291302913029584a029581),
([w112,w0,w29,w1,w2,w3,w4,w79],0x10518041a041a022f5c025180242e0382f2b0528042a06a20582f0528042a06019013013013011f01301301c0528042a01b01b01b012c2d),
([w112,w0,w1,w2,w3,w4,w79],0x10294e502942f2b04e5180294e204e2604e2606a292b06a4e506a4193e06a4e2029130294e28029130294e4a06a2910580294e280292a4d1b0481d076a2902912c2d),
([w113,w0,w1,w2,w3,w4,w79],0x1018a518041a1c3b018a51805821b05821818a05822e1b05873805818a5058473805821d0131c3b018a52801342a05821d058173802f581b058184f18a0582e4d1b058264b0587380581f2c2d),
([w0,w29,w87,w2,w3,w4,w79],0x103d518041a2b1b03d51803d22b1b03d251803d22e1b04b03d518041a381e03d2381b072b29581b03d528042a71b04b03d480132b2d03d52801342a03d21f2c013382c01372d),
([w0,w29,w1,w5,w3,w4,w79],0x103a51801e1c2e1b01e3a1803f21c1b03f3a1803901e382b1b01e3a501e383f01e3f2061c2f1b03a52801e62e5801e03901e1301e3a501e1301e3f201e1301e13),
([w90,w0,w29,w1,w3,w4,w79],0x103a518041a2f2b03a51806a382b1b06a3a506a4383f062f581b03a528042a64a0390132f2b03a52801342a06a1383901364a03903a5180241a1b06a2381b06a21b01322c),
([w0,w29,w1,w2,w91,w3,w4,w79],0x1051801e1c0451803b053c01a021c2f025180241b02391b01c381b0528042a0384b1b01e201c2f0528042a0581b01d07013013013012c2d011f013013),
([w92,w0,w29,w1,w2,w3,w4,w79],0x1051801e1c0518021c2f02518021a2e01c381b052801a2e01e201c2f052801a2e01d07013013013011f01301303b05180402391b0384b1b029581b013),
([w1,w60,w2,w3,w4,w79],0x105184f1c291b04942e0494181b0261a82f291b0265184f1a804942e02d1302d1302d1302d11f02d192b1b02d5193802d49402d2193802d13),
([w61,w1,w2,w3,w4,w79],0x105181c2f1bd1b01e41a01e41a03926039260391e602c71902c571902c41e02c39202c1302c1302c1302c11f02c13),
([w0,w114,w1,w2,w3,w4,w79],0x106f51801e41a01e6f1a06f2606f2601e6f601e192b1b01e6f501e41a01e6f201c6e291b01e05a06f21d071e1b01e1301e6f501e1301e6f201e1301e12d1b),
([w0,w115,w1,w2,w3,w4,w79],0x105181c2f01e42e01e4181b0261c2f02651801e42e01e71901e571901e42a01e273801e053a1881b01a1e1b024a391b03e1e1b01e1301e1301e1301e11f01e1301e12d1b),
([w116,w0,w1,w2,w3,w4,w79],0x102951c2f0291e401e41a0292480482601e4860291e2b01e5193801e41a01e482029130291e029130291e0291301e029284f1b02a291e0291d4807291e02912c2d),
([w0,w33,w87,w2,w3,w4,w79],0x105182b1b01e42e01e4181b0262b5c02651801e42e04b0518193801e4191b026193801e72b2901e571b04b01e271b01e72901e1301e1301e1301e11f01e1301e171b),
([w0,w33,w1,w89,w2,w3,w4,w79],0x10518042e0451803f2f025180242e01c056d041aa060192f2b05280794021d0193802f6e052802a021d01e481b07013013013011f01301301391b),
([w90,w0,w33,w1,w2,w3,w4,w79],0x10518042e0451803f2f0518042e0192f2b052806a40193802f6e052802a064a07013013013011f01301392901c0518042e020194b1b0291e1b013),
([w0,w33,w1,w2,w8,w4,w79],0x106f1c181b042e1c2b04d06f2606f2606f2601e192b1b01e6f1901e4191b01e6f201e1c1a1b01e6f1a06f1e01e6f204d01e1301e6f301e1301e6f201e1301e11a1b),
([w0,w33,w1,w2,w3,w93,w4,w79],0x106f1c02f018042e0451b042e026026023f1b0260191c1b05280193805b4021d01c3b052801e1b02a021d07013013011f013011f013011b),
([w94,w0,w33,w1,w2,w3,w4,w79],0x106f1c042e04183c0260260260191c1b019380684021d01c3b01818802a021d07013013013011f01301291b02f05042e0260194b1b0291e1b013),
([w0,w114,w86,w1,w2,w3,w4,w79],0x1053c041a041a0260260260191c2b01e5041a021d01c2f01801e5a021d03801c6e01e02a021d01b04d013013013011f013011f012c2d),
([w117,w0,w1,w2,w3,w4,w79],0x105a51801e2a6901e5a18019d2605a51801e19d601e192b1b01e19d501e2a193e01e19d201e1301e5a501e1301e19d201e1305a3b291b01e041e5a05a19d2019d1e01e5a1),
([w0,w118,w86,w1,w2,w3,w4,w79],0x1053c041a041a0260260260191c2b05b5042a021d05a1c028042a021d0702f01b0469023a1b01b029013013013011f013011f011f),
([w0,w118,w1,w2,w3,w4,w79],0x103d53c041a1c3b03d51a1b03d2603d2603d2605b71905b3d505b471905b3d205a0183d1b04694d1b03d21b0385b1b0131c3b03d52801342a03d21d05b1719011f2c2d),
([w0,w1,w2,w3,w4,w79,w119],0x10291c0291af50295a502944d1b02942f6e05a5180291af20291af205a48601af2601af4b290295a1b05a51805a4193e05a1af202913029130295a3029130291af1d0295a1),
([w120,w0,w86,w1,w2,w3,w4,w79],0x1053c041a041a0260260260191c2b0685042a021d05a1c018042a021d038013013013011f013011f02f01b042a021d01b01b012c2d),
([w120,w0,w1,w2,w3,w4,w79],0x10294e502941c3b04e5180294e204e2604e26068292b0684e50684193e0684e2029130294e3029130294e1d06829105a028294e0292a4d1b0294e1d07682902912c2d),
([w121,w0,w1,w2,w3,w4,w79],0x105a53c041a2f6e05a51a1b018a2605a53c018a2605a71905a52805a471905a18a20132f6e05a52801342a018a21d05a171901c5a1b05a53c05a1a4d1b05a18a6018a194b05a32c2d),
([w0,w86,w87,w2,w3,w4,w79],0x103d53c041a2b1b03d51a1b03d2603d2603d2604b03d5191b041a193e03d26072b295a1b04b042a71b03d21d03d19290132b2d03d53c01342a03d21d013193e011f72d),
([w0,w86,w1,w2,w8,w3,w79],0x101e1c1a1b053c1c2b05a03a2601e3a603a2601e192b1b01e193e01e5191b01e3a201c2f181b01e1a185a01e03a21d03a01e1301e1301e1301e3a201e1301e11f),
([w0,w86,w1,w2,w91,w3,w4,w79],0x1053c01e1c0451b03b053c01a026026026024a0191c1b01e5042a0193e021d01c2f028042a05a1b021d07013013013012c2d011f013011f),
([w92,w0,w86,w1,w2,w3,w4,w79],0x1053c01e1c051a2e0260260260191c1b01e50193e021d01c2f02801a69021d07013013013011f013011f03b053c040260194b1b0295a1b013),
([w88,w0,w87,w2,w3,w4,w79],0x102952b1b02942b1b041a518029248048260482604b05181938041a193e04826029130291302913029481d0291304b0297281b02972a1b02971d4804b029171b),
([w0,w110,w87,w1,w2,w3,w4,w79],0x10518041a041a022b5c025180242e0792b0528042a021d02f0518041a03d1b038058053d1b041a06048039013013013011f013013013),
([w122,w0,w87,w1,w2,w3,w4,w79],0x10518041a041a062b5c0518042e06a2b0528042a0761b02f0518041a03d1b038013013013011f01301306a5c0518041a0203d29039013),
([w122,w0,w1,w2,w3,w4,w79],0x103d518041a2f2b03d51803d62f1b03d51803d64a06a73806a3d506a473806a3d380132f2b03d52801342a03d64a06a173806a5803d518041a4d1b021b03d480132c2d),
([w0,w115,w87,w1,w2,w3,w4,w79],0x10518042e0451802602602601e2b0528042a021d01c051801e1b02601901e0518801a024a01b04d013013013011f013013012c2d),
([w123,w0,w87,w1,w2,w3,w4,w79],0x1051801a2b1b051802602602601e2b0528071a1b021d01c051801e1b026019013013013011f01301301e051804026074b2904d013),
([w123,w0,w1,w2,w3,w4,w79],0x105181c2f01e1c1a1b01e1a690261c2f02651801e61a6901e71901e571901e71901e273801e1301e1301e1301e11f01e1301e05184f1b041e1b026391b01e71901e13),
([w0,w118,w87,w1,w2,w3,w4,w79],0x1053c041a041a02602602605b2b0528042a021d01c03d1b041a02601905a0180469023d1b01b04f013013013011f013013011f),
([w124,w0,w87,w1,w2,w3,w4,w79],0x10182b1b041a041a0260260260682b07181b042a021d01c03d1b041a026019013013013011f0130130682b05041a02603d2904f013),
([w124,w0,w1,w2,w3,w4,w79],0x103d1c181b041a1c3b03d1a1818803d2603d2603d260687190683d1906847190683d20131c3b03d31818801342a03d21d06817190685a051b041a4d1b03d2603d19680132c2d),
([w0,w87,w1,w5,w2,w3,w4,w79],0x1051802e2b1b0518062b5c051801e602b5c0518040201e2b0528072e690761b074b1b01c051802e6906391b03f1b019013013013011f013013013),
([w0,w87,w1,w89,w2,w3,w4,w79],0x10518041a041a03d2b025180242e05c056d041a060792b0528042a021d074802f0518041a02391b07939019013013013011f013013013),
([w90,w0,w87,w1,w2,w3,w4,w79],0x10518041a041a03d2b0518042e06a2b0528042a0761b02f0518041a06391b019013013013011f01301305c0518041a020729058013),
([w0,w87,w1,w2,w8,w3,w4,w79],0x10182b1b01a2b1b01e1802b1b050402602602602601e2b07181b071a1b074b1b021d01c0183a1b01a4d1b01b026019013013013013011f013013),
([w0,w87,w1,w2,w91,w3,w4,w79],0x1051801e1b0451802b053c01a026026026024a01e1b0528042a074b1b021d01c0518044d1b01e026019013013013012c2d011f013013),
([w0,w87,w1,w2,w91,w3,w4],0x101e4181b053c2b1b01a1e1b02651801e461b024a2b5c01e571b01e42a01e72b1b01e271b05181c2f01e41c1b01e0261c2f0191e1b01e1301e1301e12d1b01e11f01e1301e13),
([w92,w0,w87,w1,w2,w3,w4,w79],0x1051801e1b051802602602602970528071a2e021d01c051801a2e026019013013013011f01301302b051804026072901e013),
([w92,w0,w87,w1,w2,w3,w4],0x101e1a2e02651801e61a2e01e571b01e71a2e01e271b05181c2f01e1c1a2e0261c2f02901e1301e1301e11f01e1301e1305182b1b041e1b0262b5c01e72b2901e01e13),
([w0,w87,w1,w2,w3,w93,w4,w79],0x103d1b02b018041a041a042e026026023d1b02605b1b0528074b1b042a021d01c053a1b05b4f041a026019013013011f013011f013013),
([w0,w87,w1,w2,w3,w93,w4],0x10183d1b03d51a1b042e2b1b03d2603d22b1b03d2605b3d505b72b1b05b471b05b3d203d51c1b05b5a041a1c3b03d260195b1b03d528011f2b2d01342a03d21d05b171b0131c3b),
([w94,w0,w87,w1,w2,w3,w4,w79],0x103d1b041a041a0260260260682907183c042a021d01c0183c041a026019013013013011f01301302b05041a026072905a013),
([w94,w0,w87,w1,w2,w3,w4],0x103d1a183c03d2603d260683d3c068471b0683d203d1c183c041a1c3b03d2602903d3183c01342a03d21d06817290131c3b053d1b041a2b1b03d2606872b2905a0132b2d),
([w88,w125,w1,w2,w3,w4,w79],0x102952b1b02942b1b041a518029248048260482602d2b2902d5193802d4193e02d48202d48102d1302d1302d484a02d1302c029284f1b0292a491b0291d4802d291b02c),
([w125,w1,w2,w3,w4,w79],0x105184f1c291b04941a04941a0261b92f4802648184f1b904942e02d192b1b02d5193802d49402d2193802d1302d1302d1302d11f02d13),
([w88,w126,w1,w2,w3,w4,w79],0x102952b1b0291e401e41a0292480482601e48602c2b2902c5193802c41e02c48202c48102c2902c2902c2902c1302c029281ba1b0291e2a0291d48072c2902d),
([w126,w1,w2,w3,w4,w79],0x105181ba3b291b01e41a01e41a03926039260391e602c71902c571902c41e02c39202c1302c1302c1302c11f02c13),
([w0,w1,w127,w2,w3,w4,w79],0x104e48504842f2b04e51804e1d2f2904e51804e1d2e1b0795804e48280482a4d1b029079482b0794e50794193e0794e3804e387904812f2b04e52801342a04e1d1ac0481f2c2d0791193e),
([w88,w0,w1,w2,w128,w3,w4,w79],0x1051802a29051801e052804026026026021d01e2b052802a193e0193e021d013013013013011f01301c05280292a04d021d01b011e1b),
([w0,w1,w2,w128,w3,w4,w79],0x105181c2f01e2a1c2901e2a181b01e05284f1b0290261c2f02651801e2a61b021d391b01e192b1b01e5193801e2a193e01e193e01e2193801e1301e1301e1301e1301e11f01e13),
([w88,w0,w1,w2,w3,w129,w4,w79],0x10282905b2b05041a041a042a026026021d02605b2b028193804e19042a021d013013013013011f01301c0292804f042a021d01b011b),
([w0,w1,w2,w3,w129,w4,w79],0x104e281c2905b5a029041a1c3b04e281a1b042a4d1b04e2604e2604e21d04e2605b192b1b05b4e1904e195b05b4193e05b4e20131c3b04e281bb0132c2d01342a04e21d05b1193e),
([w88,w0,w1,w5,w2,w3,w4,w79],0x1051802e2b1b0518062b5c051801e602b5c0518040201e2b05280193e019380193e013013013011f01301301c052802e4d1b06391b0293f1b07013949),
([w88,w0,w1,w2,w8,w3,w4,w79],0x10182b1b01a2b1b01e1802b291b050402602602602601e2b019380193e0194b1b021d013013013013011f01301c0183a1b01a4d1b0291b021d0701491e),
([w88,w0,w1,w2,w91,w3,w4,w79],0x1051802940451802b053c01a026026026024a01e1b0528042a0193e021d013013013012c2d011f01301c0528042a01e021d0701491e),
([w88,w0,w1,w2,w91,w3,w4],0x101e4181b053c2b1b02902651801e461b024a2b5c01e5193801e42a01e193e01e2193801e1301e1301e12d1b01e11f01e1305281c2f01e42a01e021d1c2f071e1b01e11c1b),
([w88,w92,w0,w1,w2,w3,w4],0x101e1a2e0482601e48601e5193801e193e01e4820291e029130291e0291302952b1b04291e0292480291e2b02913029281c2f0291e1c0291d4807291e02911c1e01e),
([w88,w0,w1,w2,w3,w93,w4,w79],0x1029502b018041a041a042e026026024e1b02605b1b052801938042a021d013013011f013011f01301c052805a042a021d07011b),
([w88,w0,w1,w2,w3,w93,w4],0x102904e51a1b042e2b1b04e2604e22b1b04e2605b4e505b193805b4193e05b4e204e528011f2b2d01342a04e21d05b1193e04e52805a042a1c3b04e21d075b1b011c3b1b),
([w88,w94,w0,w1,w2,w3,w4],0x104e1a183c04e2604e260684e190684193e0684e20294e3029130294e1d06829105294e02942b1b0294e2068292b029130294e1c0292a1c3b0294e1d07682902911c3b0685a),
([w0,w1,w130,w2,w3,w4,w79],0x104c51803f42e03f4c1803f2603f2603f2603f04c56d04804a3f1b07191c2b04c52803f42a03f21d073e4b1b0131c2b04c52803f42a03f21d012c2d1b013719),
([w131,w0,w1,w2,w3,w4,w79],0x10295950293f1c03f591a0293f2f03f6185903f64a02971c2b05952803f191a2e03f6381b0291302959280293f30293f4a0291303f02959504293f048202974b1b02913),
([w0,w1,w5,w89,w3,w4,w79],0x103a51803f2f2e1b03f3a1803903a56d03f62e4803f22f2903f3a1803903f22907192f2b03a52803f192e69071961b03f21d0132f2b03a52803f32e5d01363903f21d013719),
([w0,w1,w5,w2,w91,w4,w79],0x104c51804d04c53c03f62f1b03f6184c03f62e1b03f41c2903f4c1804c4804d07191c1b04c528073e2e6903f6381b03f42a0131c1e04c528012e5d1b03f61f1e03f42a013719),
([w132,w0,w1,w89,w2,w3,w4,w79],0x10518041a041a0392f025180242e01c056d041a0607190528042a021d0719011f01528011f011f0392d011f039056d041a01b02c073e03),
([w0,w110,w1,w89,w2,w3,w4,w79],0x10518041a041a03d2f025180242e05c056d041a01b07380528042a021d07948058053a1b041a01b04b019013013013011f013013013),
([w133,w0,w1,w2,w3,w4,w79],0x104e48504842f2b04e51804e22f4804e251804e22e1b079482b0794e50794193e0794e204812f2b04e52801342a04e21d0791193e0795804e48280482a4d1b0792290779480481f2c2d),
([w90,w0,w1,w89,w3,w4,w79],0x10293a502942f2b03a51803903a485048464a02972f2b03a528042a719048761b029130293a2802913029481029130390293a5029241b03902921d02913),
([w0,w1,w130,w89,w2,w3,w4,w79],0x10518042e0451803f2f025180242e01c056d03f480603f056d01a01b04d07190528042a021d0719073e013013013011f01301391b013),
([w134,w0,w1,w2,w3,w4,w79],0x105948503f481c03f591a03f2603f2603f2604871c2b05952803f191a1aa03f21d04811c2b05952803f31a1aa03f21d01371903f059485043f4803f2604874b1b04812c2d),
([w0,w1,w89,w2,w91,w3,w4,w79],0x1051803f2f0451802b053c01a03f2f025180241b02391b01c056d044803f0607190528042a073e021d071901301301301391b011f013013),
([w90,w0,w135,w1,w2,w3,w4,w79],0x10518041a041a03d2f0518042e07290528042a0761b06a2b0518041a06a1b019013013013011f01301305c0518041a0206a2904b013),
([w0,w135,w1,w2,w3,w4,w79],0x103d518041a2f2b03d51803d2603d2603d2606a72b2906a3d506a471b06a3d206a5803d518041a4d1b06a23d0290132f2b03d52801342a03d24a06a17290132c2d),
([w90,w0,w1,w2,w136,w3,w4,w79],0x1051804290451803f053c01a03f2f05180464a064a07190528042a073e0738013013013013929011f01301c0518029404d01b0719013),
([w0,w1,w2,w136,w3,w4,w79],0x104c51803f41c2903f4c1803f04c53c02903f62f1b03f6184c03f464a03f64a07191c2b04c52803f42a073e4b1b03f6381b0131c2b04c52803f42a012c2d1b03f64a013719),
([w90,w0,w1,w2,w91,w3,w4,w79],0x1051802940451802b053c01a03f2f05180464a064a07190528042a073e0738013013013013929011f01301c0518042903f020719013),
([w0,w114,w1,w2,w8,w3,w4,w79],0x101c2f01c3b01e1801c2b05040260260260260191c2b019380193e01e1b021d01c6e01e05a04b021d07013013013013011f01301491e),
([w14,w0,w1,w2,w8,w3,w4,w79],0x101c2f01c3b01e1801c2b0504026026026026071c2b07181b071a1b01e1b021d013013013013011f01301c2b01e01a4d4f04b026019013),
([w14,w0,w1,w2,w3,w4,w79],0x1019951801e41a01e1991a01992601992601e199601e72b1b01e199501e41a01e199201e1301e199501e1301e199201e1301c2b291b01e01991e026391990191e1b01e13),
([w0,w1,w2,w137,w8,w3,w4,w79],0x101c2f01c3b05e1801c1b050402b01b01b029026026026026023f1b0719071907190719071e1b021d01301301301301491e011f013),
([w0,w1,w2,w137,w3,w4,w79],0x104c51805e41a05e4c1a02b1b03c4c1b02e5e1b04c2604c2605e4c604c21b07191c1b04c52805e42a074b1b04c21d0131c3b04c52805e42a012c2d1b04c21d013719),
([w0,w1,w2,w8,w3,w4,w79,w138],0x101c0184d3a0182b1b01a4d3a01a2b1b01a1818f01b02b291b03c02e023f1b026026026026071e1b0719071907190719021d01491e013013013013011f013),
([w0,w1,w2,w3,w4,w79,w138],0x10291c01ca18c0292b1ae18c01ca293a0292b1ab1ca01a2e183c02939481b02924804826048260294b1b02972b6e0719183c07191a2e04821d02912c2d029130291302913029481d02913),
([w139,w0,w1,w2,w8,w3,w4,w79],0x101c2f01c3b06c1801c291b03c02e0260260260260719071907190719021d013013013013011f01302b01b01b01b0260719013),
([w139,w0,w1,w2,w3,w4,w79],0x1029591c06c291c06c591a0295920592606c59602971c1b05919183c06c191a2e05921d0291302959306c293029591d029130292b052959046c2902959202974b1b02913),
([w140,w0,w1,w2,w8,w3,w4,w79],0x10182b1b01a2b1b01a1818f02b1b05040260260260260719071907190719021d013013013013011f01301c0184d3a01a4d4f0290260719013),
([w140,w0,w1,w2,w3,w4,w79],0x1019a518041a2b1cb019a518019a26019a26019a2607192b6e019a528042a719019a21d0132b7d019a52801342a019a21d01371901c1b019a518019a1a4d0263919a07194b1b0132c2d),
([w0,w1,w2,w8,w91,w4,w79],0x104c1c181b04d04c1a181b041c291ab1b04d04c1a2904c2604c2604c24a04c2607191c1b04c19181b073e1a1b042a71904c21d0131c1e04c3181e011a491b01342a04c21d013719),
([w0,w1,w2,w8,w3,w93,w79],0x103a05e1c1a1b05e1a181b051c291ae1b05e182903a03a2603a2181b05e3a603a2607191c1b0738181b05e191a1b052871903a21d0131c3b011f181e05e31a1b01352803a21d013719),
([w1,w2,w91,w3,w141,w4,w79],0x105181c2f04913049130491c290494181b04913049053c4f1b01e0290261c2f02651804911f049461b024a18b1b07191c1b05287190491304942a073e2d1b021d738),
([w1,w2,w3,w141,w4,w79],0x105184f1c291b02d1302d1304945d0494181b02d1302618b2f291b02618b184f7e02d11f04945d02d71902d571902d1302d49402d2738),
([w142,w1,w2,w91,w3,w4,w79],0x105181c2f01e1c1b01e4181b049053c7f1b01a1e1b0261c2f02651801e461b024a391b01e71901e571901e42a01e73e01e273801e1301e1301e1304901e11f01e13),
([w142,w1,w2,w3,w4,w79],0x105187f1c1b01e41a01e41a03926039260391e602c71902c571902c41e02c39202c1302c1302c1302c11f02c13),
([w0,w115,w1,w2,w91,w3,w4,w79],0x1051801e1c0451802b053c02e026026026024a07190528042a01e1b021d01e0518801b04b024a03e013013013011e1b011f01301491e),
([w143,w0,w1,w2,w91,w3,w4,w79],0x1051801e1c0451802b053c02e026026026024a01c3e1b0528042a01e1b021d013013013011e1b011f01301e0528042a04b021d07013),
([w143,w0,w1,w2,w3,w4,w79],0x105181c2f01e42e01e4181b0261c2f02651801e42e01e3e2b1b01e53e18901e42a01e23e1b01e1301e1301e1301e11f01e1301e05284f1b01e42a021d391b071e1b01e13),
([w0,w1,w130,w2,w91,w3,w4,w79],0x1051803f1c0451802b053c02e02602602603f1b03f056d04803904a07190528042a073e021d073e013013013011b011f01491e013),
([w144,w0,w1,w2,w91,w3,w4,w79],0x1051803f1c0451802b053c02e01c2f0518044a1b03f1b07190528042a073e0738013013013011b011f01303f051804c2903902073e011f),
([w144,w0,w1,w2,w3,w4,w79],0x104c51803f42e03f4c1803f4a2f1b03f4a184c03f42e07191c2b04c52803f42a03f4a381b0131c2b04c52803f42a03f4a1ce01371903f04c51804c48023f1b073e4b1b011f2c2d),
([w92,w0,w1,w2,w91,w4,w79],0x102951c2f04d053c1a2e0292480482604824a02971c1b0528719073e1a2e04821d029130291302911a1b029481d0291304d029451b04d02924802942a02913),
([w0,w1,w2,w137,w91,w3,w4,w79],0x1051805e1c0451803b04c1b01a01b03c01b04f026026026024a023f1b07190528042a073e071e1b021d013013013011b01491e011f013),
([w145,w0,w1,w2,w91,w3,w4,w79],0x101c2f06c1c043c1b03b04c1b01a026026026024a07190719042a073e021d013013013011b011f01306c2f0504c2904f0260719013),
([w145,w0,w1,w2,w3,w4,w79],0x104c1c3c1b06c41a06c4c1a04c2604c2606c4c607191c1b04c193c18806c42a04c21d0131c3b04c33c1c906c42a04c21d01371906c4c051b04c1a6c04c2607194b1b0132c2d),
([w0,w1,w2,w91,w3,w93,w4,w79],0x104c1c02f01805e1c0451b044d1b03b053a1b05e4f01a026026023f1b026024a071905280738042a073e021d013013011f013011b011f013),
([w94,w0,w1,w2,w91,w3,w4,w79],0x104c1c06c1c04183c03b0183c01a026026026024a07190719042a073e021d01301301301291b011f01302f05042901b0260719013),
([w92,w0,w146,w1,w2,w3,w4,w79],0x1051801e1c051802602602607290528071a2e021d01e051801a2e026019013013013011f01301302b051804026029704b013),
([w0,w146,w1,w2,w3,w4,w79],0x105181c2f01e41a01e41a0261c2f02651801e42e01e72b2901e571b01e41a01e271b01e05184f1b01e41a026391b02901e1301e1301e1301e11f01e1301e13),
([w0,w1,w147,w2,w3,w4,w79],0x105948503f481c03f591a03f22f2903f2185903f21a2e03f0594850592e3f02904871c2b05952803f191a2e03f21d04874b1b04811c2b05952803f31a5d03f21d04812c2d013719),
([w92,w0,w1,w2,w3,w148,w4,w79],0x1052905e2f01805e1c051a2e0591a026026023f1b0260719052807380719021d013013011f013011f01303b029504f01b0260719013),
([w0,w1,w2,w3,w148,w4,w79],0x105951c2905e5902905e1c1a1b05e591a0591a5e059260592605921b05e59607191c1b05952807384b1b05e191a2e05921d0131c3b059528011f2c2d05e31a5d05921d013719),
([w92,w0,w1,w2,w3,w93,w4,w79],0x1029502f01805e1c051a2e01a2e026026023f1b0260719052807380719021d013013011f013011f01303b052901b040260719013),
([w149,w0,w1,w2,w3,w93,w4,w79],0x10781c02b03c041a041a042e02602602391b026071905280738042a021d013013012c1b0130121d01304f02902d045d023a1b073801f),
([w0,w1,w2,w3,w93,w4,w150,w79],0x106b3b04f1c052802f02c018041a042a041a042e026021d026026b1b0260719071905280738042a021d01c3b01052801f2d1b042a021d0719),
([w151,w0,w1,w2,w3,w93,w4,w79],0x107c1c02b03c041a041a042e02602602391b026071905280738042a021d01c3b052801f2c1b042a021d071907c1c052802d042a021d071901),
([w152,w0,w1,w2,w3,w93,w4,w79],0x104f1c02f018041a041a042e026026025f1b026071905280738042a021d013013012d1b0130121d01301b01b02c042e023a1b075b1b01f),
([w0,w118,w1,w2,w3,w93,w4,w79],0x103d1c02b03c041a041a042e026026023d1b0260719052805b1b042a021d05a01b04b0469023a1b038013013011f013011f013011f),
([w153,w0,w1,w2,w3,w93,w4,w79],0x104e1c02b03c041a041a042e026026024e1b02601c381b052805b1b042a021d013013011f013011f01305b4f05b504b042a021d07013),
([w153,w0,w1,w2,w3,w4,w79],0x104e53c041a1c3b04e51a1b04e2604e2604e2605b382b1b05b4e505b43819c05b4e20131c3b04e52801342a04e21d05b1381b05b5a05b529042a4d1b04e21d071b0132c2d),
([w154,w0,w1,w3,w93,w4,w79],0x103a1c1b03a0183a1b041a1c3b03a51a1b042e7b1b07191c1b03a52807387a1b042a7190131c3b03a528011f1b01342a01371903a03a561b03a02642e021d738011f21d),
([w154,w0,w1,w3,w4,w79],0x103a518041a7b1c1b03a51807197a2b1b03a528042a7b197a1b0131c3b1b03a52801342a7b1b0137197a1b03a03a51802642e7b1b021d7387a1b011f21d1b),
([w0,w1,w2,w137,w3,w93,w4,w79],0x104c1c02f018041a041a05e1b01b01b04d02e026026024c1b026023a1b071905280738042a075b1b021d013013011f013011b011f013),
([w155,w0,w1,w2,w3,w93,w4,w79],0x10591c02f01801c3b052e1b05e1b02602602591b0260719052807380719021d013013011f013011f01305e1c05e2904d040260719013),
([w155,w0,w1,w2,w3,w4,w79],0x105951805e1c2e1b05e5918059260592605e59607191c1b05952805e192e6905921d0131c3b05952805e32e5d05921d01371905e5905e1829041b0592607194b1b0132c2d),
([w94,w0,w1,w2,w3,w93,w79],0x103a02941c3b042e183c0293a203a2181b03a2602971c1b0738183c042a71903a21d0291302911f029130293a1d0291303a03a029451b0293a202952802913),
([w94,w0,w156,w1,w2,w3,w4,w79],0x103d1c041a041a026026026072907183c042a021d0684f0683c041a026019013013013011f01301302b05041a0260682904b013),
([w0,w156,w1,w2,w3,w4,w79],0x103d518041a1c3b03d51803d2603d2603d2606872b290683d5068471b0683d20685a06853d041a4d1b03d260290131c3b03d53c01342a03d21d06817290132c2d),
([w94,w0,w1,w2,w157,w3,w4,w79],0x104c1c042904183c06c1c06c1801a026026026024a07190719042a073e021d01301301301291b011f01302f01b06c2904d0260719013),
([w0,w1,w2,w157,w3,w4,w79],0x104c1c181b06c41c2906c4c1806c4c06c184c02904c2604c2606c4c604c24a07191c1b04c19183c06c42a073e4b1b04c21d0131c3b04c3183c06c42a012c2d1b04c21d013719)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D6 : List StD := ([
([w153,w17,w0,w2,w3,w4,w79],0x1053c041a041a026026026011c3b015280142a0121d01c3b051bb0418d021ac0305b705b5042a021d0172d072d),
([w154,w17,w0,w1,w3,w4,w79],0x10518041a041a073e0528042a011c3b015280142a07a101c3b051bb0418d0190301bf026026021d0121d021ac),
([w20,w0,w87,w2,w3,w93,w4],0x1018041a042e026022b5c02605193805b38041a02601528012b7d0142a0121d01193b0528072b2c042a021d07193b03),
([w154,w20,w0,w1,w3,w4,w79],0x10518041a041a0191c2b0528042a011c3b015280142a07a101c3b0528042a070301cd026026021d0121d021d),
([w154,w25,w0,w1,w3,w4,w79],0x1051802a1a0518071905280719031c3b052807b3071901c198052804071b80101c8026026021d021d021d),
([w28,w0,w1,w2,w8,w93,w79],0x102f045d05e1802602183f026071907380428021d031c3b031f0428021d071901c3b01a1818f01a92a021d071901),
([w154,w28,w0,w1,w3,w4,w79],0x10518045d04518071905280418d031c3b052807b3071901c3b052802a07190101a9026026021d021d021d),
([w0,w158,w2,w3,w4,w79],0x102919e502942b19b019e51802919e2019e26019e2602d019e518042a719019e21d02d48102d19e302d1302d19e1d02d13),
([w159,w1,w2,w3,w4,w79],0x1029519f4f04929404941a0392920392603949602c29702c571902c49402c39202c0291304929403929202c291),
([w82,w1,w2,w3,w103,w4,w79],0x102829012c05041a041a0142a0260260121d02607190719012c042a021d01c028290129045d0260719),
([w154,w82,w0,w1,w3,w4,w79],0x10518041a041a07190528042a013b19f015280142a0171901c0518045d071903078026026021d0121d0786),
([w154,w0,w1,w3,w4,w79,w83],0x103b05280518042a041a041a071907190528042a01031c19f0528042a071906b1d06b048026021d021d),
([w160,w0,w1,w2,w3,w4,w79],0x10529041a041a02602602607190528042a021d031c2b0528042a021d071904f029042a021d07190131f),
([w0,w104,w2,w3,w93,w4,w79],0x1029502b018041a041a042e02602602391b026071905280738042a021d013013011f013011f013),
([w85,w1,w2,w3,w105,w4,w79],0x1052904f028041a041a0142a0260260121d0260719051bb012c042a021d03b0531f0131f041a024a073e),
([w84,w85,w1,w2,w3,w93,w4],0x1018041a042e02602391b02605280738042a021d0531f031f041a024a073e011c02f011c0121d011c019f),
([w84,w154,w0,w1,w3,w4,w79],0x10518041a041a07190528042a033b1b0528042a071907c048026021d021d01c0528042a077a1b0107c2),
([w106,w0,w1,w89,w3,w4,w79],0x10518041a041a01c056d041a07190528042a0719011f01528011f0148011f039025180241a039021d048),
([w107,w0,w1,w2,w3,w93,w79],0x102f041a042e026023c6d02607190738042a021d013013c2d0130121d01305f5029041a026052805f5),
([w154,w85,w0,w1,w3,w4,w79],0x10518041a041a07190528042a011c1b015280142a0171903b053c041a073e0305f026026021d0121d05f4a),
([w108,w1,w161,w2,w3,w4,w79],0x10518042e0451802602602601301301301e0191c2b0528046902601301c3b0528018d01ac02c01b8),
([w0,w162,w1,w2,w3,w4,w79],0x10518042e0451802602602607190528042a021d03b054f1b01a04a03e013013013011f013012c2d),
([w163,w0,w1,w2,w3,w4,w79],0x10518042e0451802602602607190528042a021d013013013011f01301c0518042e0260719013),
([w0,w108,w87,w2,w3,w4,w79],0x10518042e0451802602602601c051804690260729052802a01d0729013013013011f0130172d),
([w0,w164,w1,w2,w3,w4,w79],0x10518041a041a02602602607190528042a021d01c0518041a0260719013013013011f013013),
([w109,w0,w87,w2,w3,w4,w79],0x1051802a1a051802602602601c051802a1a026013013013011f013072905280401e07193e013),
([w122,w0,w29,w1,w3,w4,w79],0x10518041a041a0382f2b0528042a062f580528042a07013013013013013058025180241a03d203d2013),
([w165,w0,w29,w1,w2,w3,w79],0x1041a021c2f0242e01c2b042a03d3801c2f042a01d07013013011f01301303d5041a0251803d503d5013),
([w122,w0,w110,w1,w3,w4,w79],0x10518041a041a07380528042a0580563d041a04801301301301301303d2025180241a03d204b013),
([w166,w0,w1,w2,w3,w4,w79],0x1051801c2b0518026026026071905280719021d013013013011f01301c2b0518040260719013),
([w165,w0,w110,w1,w2,w3,w79],0x1041a022f5c0242e0738042a021d01c041a06019013013011f01301303d5041a0251803d504f013),
([w165,w0,w1,w2,w3,w79],0x1041a1c3b03d2603d2607191c2b042a71903d21d0131c3b01342a03d21d01371903d51c041a51803d2603d519013528),
([w0,w110,w1,w5,w3,w4,w79],0x1051802f2b0518022f5c0251804073805280738021d01c0563a064d0264d019013013013013013013),
([w90,w0,w110,w1,w3,w4,w79],0x10518041a041a07380528042a0580563a041a01901301301301301305c025180241a021d04b013),
([w0,w87,w2,w3,w4,w111],0x1029571bc029471b041a518029258058260582602f291b05181938041a193e05826029130291302913029584a02913),
([w0,w1,w2,w167,w3,w4,w79],0x1051804290451801c3b052802a026026026024a0191c1b0528045807193e026013013013012c2d011f013),
([w0,w110,w1,w2,w3,w4,w79],0x10518041a041a022f5c025180242e07380528042a021d01c054f1b041a06019013013013011f013013),
([w0,w29,w135,w2,w3,w4,w79],0x10518041a041a022f5c025180242e0580518041a06a207290528042a06048013013013011f013013),
([w0,w29,w1,w127,w3,w4,w79],0x10518041a041a058025280242a0382f2b0528042a04e201d290528042a04e2019013013013011f013013),
([w0,w1,w2,w168,w3,w4,w79],0x1051802a29051801c2b0528040260260260260191c2b052802a193e07193e026013013013013011f013),
([w0,w169,w1,w2,w3,w4,w79],0x1051801c3b0518026026026071905280719021d01c3b0518040260719013013013011f013013),
([w113,w0,w1,w5,w3,w4,w79],0x1051801c3b0518021c3b0251804073805280738021d01301301301301302f0518064d0264a018a19011f),
([w90,w113,w0,w1,w3,w4,w79],0x10518041a041a07380528042a01301301301302f0518042e048011f01c025180241a021d01301b),
([w90,w113,w0,w1,w3,w4],0x1018a51805818a50584738018a52801342a058173805818a605864a018a4805864a018a518021c41a058273801321d05c581b),
([w122,w0,w29,w87,w3,w4,w79],0x10518041a041a02f0518041a0760528042a03d601301301301301306a5c025180241a03906a2013),
([w0,w29,w87,w5,w3,w4,w79],0x1051802e2b1b0518022b5c025180401c05180381e02383f076052807601e03d19013013013013013013),
([w90,w0,w29,w87,w3,w4,w79],0x10518041a041a02f0518041a0760528042a04801301301301301305c025180241a05806a2013),
([w0,w29,w87,w2,w91,w3,w4],0x104518053c01a025180241b022b5c0518041c1e01e021c380528042a072b5801d07191c013013012b7d011f013013),
([w92,w0,w29,w87,w2,w3,w4],0x1051802518021a2e051801c1e021c380528071a2e01d048013013011f013013051804022b5c03b0729013),
([w131,w0,w29,w1,w3,w4,w79],0x1051801c2b051801c2b052801a2e061c2f0528064a0701301301301301303b0251804024b024b013),
([w0,w29,w1,w5,w91,w4,w79],0x1051803b053c021c1ab0251804c1a01c381b05280382e69022a061c2f0528062e5801e07013013012e5d013013013),
([w90,w0,w29,w135,w3,w4,w79],0x10518041a041a06a380518041a0760528042a04801301301301301305c025180241a04b06a2013),
([w0,w29,w1,w136,w3,w4,w79],0x10518041c2b0451803f0253c01a01c2b0528042a024b061c2f0528042a0258070130130130122c013013),
([w170,w0,w1,w2,w3,w4,w79],0x10518042e04518024a024a0242e01c2b0528042a024a013013013011f01301c2f0528042a01d07013),
([w143,w0,w29,w2,w3,w4,w79],0x10518042e04518021c2f025180242e01c2f0528042a01d013013013011f01301e0528042a02383901897013),
([w144,w0,w29,w1,w3,w4,w79],0x10518042e0451801c2b0528042a01c2f0528042a0701301301301301303f0251804c1a024b024b011f),
([w0,w171,w1,w2,w3,w4,w79],0x10518041a041a021c2f025180242e07380528041a021d01c2f054f1b041a06019013013013011f013013),
([w0,w29,w146,w2,w3,w4,w79],0x10518041a041a021c2f025180242e01e0518041a02383907290528041a01d048013013013011f013013),
([w87,w60,w2,w3,w4,w79],0x102952b1b019b294019b4181b02922b5c026518019b42e02d1302d1302d1302d11f02c05181938019b4191b026193802d13),
([w1,w60,w89,w2,w3,w4,w79],0x10518042e045180292025180242e01c056d041aa06013013013011f0130192f2b05280418d021d01938013),
([w1,w60,w2,w8,w4,w79],0x104f1c181b042e1c2b04901a82604f61a801a826049130491a83049130491a81f01e192b1b04f1e1901e4191b01e1a8204913),
([w1,w60,w2,w3,w93,w4,w79],0x104f1c02f018042e0451b042e026026021a81b026013013011f013011f0191c1b0528019380418d021d013),
([w61,w1,w2,w3,w93,w4,w79],0x101bd1c02f018041a041a042e02602602391b026071905280738042a021d013013011f013011f013),
([w94,w61,w1,w2,w3,w4,w79],0x101bd1c041a041a02602602607190719042a021d013013013011f01302f05041a0260719013),
([w114,w1,w172,w2,w3,w4,w79],0x10518041a041a02602602601301e013011f0191c2b0518041a021d01301c6e01bb018d021d02c01b),
([w14,w0,w114,w2,w3,w4,w79],0x10518041a041a026026026071c6e01e05a021d013013013011f0171b0191c2b01e041a02604b013),
([w0,w173,w1,w2,w3,w4,w79],0x10518041a041a02602602607190528042a021d06e018806902391b01b013013013011f013012c2d),
([w174,w0,w1,w2,w3,w4,w79],0x10518041a041a02602602607190528042a021d013013013011f01301c0518041a0260719013),
([w0,w114,w87,w2,w3,w4,w79],0x10518041a041a02602602601c0518041a026072902802a021d0729013013013011f0130172d),
([w115,w1,w175,w2,w3,w4,w79],0x10518042e0451802602602601e013013011f07190528042a021d01301980518801b024a02c01b8),
([w143,w0,w115,w2,w3,w4,w79],0x10518042e0451802602602601e0518801b024a013013013011f013e1b801e0528042a021d04b013),
([w176,w0,w1,w2,w3,w4,w79],0x10518042e0451801c2f0518042e07190528042a0738013013013011f01301c2f0518042e020738011f),
([w123,w0,w115,w1,w2,w4,w79],0x1051802602607190528021d01e05188024a01b013013011f013011a1b01e04518026042a04b013),
([w177,w0,w1,w2,w3,w4,w79],0x101c2f041a041a02602602607190719042a021d013013013011f01301c2f05041a0260719013),
([w0,w115,w1,w2,w8,w4,w79],0x101c2f042e0502602602607190719042a021d03b01a4f041a4f024a03e013013013011f013011a49),
([w0,w1,w2,w3,w178,w4,w79],0x10282901c2f05041a041a041a026026021d0260191c2b0281938071938041a021d013013013013011f013),
([w123,w0,w33,w87,w2,w4,w79],0x1051802602601c0518026071a0528021d071a013013011f0130171b01e0451802604d044b013),
([w0,w33,w87,w2,w8,w4,w79],0x10182b1b042e0502602602601c0193804191b026071a071a044b021d071a013013013011f0130171b),
([w0,w33,w87,w2,w3,w93,w4],0x10180451b042e026022b5c02605193805b3804193b0260528072b1e02a021d07193b013011f013011f0130171b),
([w94,w0,w33,w87,w2,w3,w4],0x104183c0260260193804193b026071818802a021d0729013013011f0130172905042e02602f0729013),
([w0,w179,w1,w2,w3,w4,w79],0x10518042e0451802602602607190528042a02601c6e0518801a024a03e013013013011f013012c2d),
([w0,w33,w135,w2,w3,w4,w79],0x10518042e0451802602602606a19051804194d06a20729052802a024a0729013013013011f01301729),
([w14,w0,w33,w2,w8,w4,w79],0x101c2f042e05026026026071a071a041e021d013013013011f0171b0191c2b01e04b026019919013),
([w0,w33,w1,w2,w8,w93,w79],0x102f042e05e1802602183f0260191c1b019380428021d01c3b01a1818f06f2a021d07013011f013011f013011a1b),
([w180,w0,w1,w2,w3,w4,w79],0x10518042e045180260260260191c2b05280469021d013013013011f01301c3b052802a021d07012c2d),
([w154,w0,w33,w1,w3,w4,w79],0x10518042e045180191c2b052807a401c3b052802a07013013013013011b06f026026021d021d011f),
([w0,w181,w1,w2,w3,w4,w79],0x10518042e0451802602602607190518042a021d01c3b0518801a024a03e013013013011f013012c2d),
([w0,w33,w156,w2,w3,w4,w79],0x10518042e0451802602602606819068504194d02607290518802a021d0729013013013011f01301729),
([w14,w0,w86,w2,w3,w4,w79],0x1053c041a041a026026026071c2f018045a021d013013013011f011f0191c2b01e05a02601e013),
([w0,w1,w182,w2,w3,w4,w79],0x1051804690451802602602601c0518046902607190528042a021d0719013013013011f013013),
([w117,w0,w87,w2,w3,w4,w79],0x1051802a69051802602602601c051802a69026013013013011f013072901e04021d07193e013),
([w153,w0,w86,w2,w3,w4,w79],0x1053c041a041a02602602601c5a028042a021d013013013011f011f05a05b5042a021d05b19013),
([w183,w0,w86,w1,w3,w4,w79],0x1053c041a041a0191c2b07a5042a01c2f028042a07013013013013011f03d202602603d203d2011f),
([w124,w0,w86,w1,w2,w3,w79],0x1041a0260260191c2b042a021d01c5a042a021d07013013011f013011f05a041a02603d503d5013),
([w153,w0,w118,w2,w3,w4,w79],0x1053c041a041a02602602605a01b046902381dd013013013011f011f05b705b5042a021d04b013),
([w183,w0,w118,w1,w3,w4,w79],0x1053c041a041a07190528042a02f0180469038013013013013011f03d202602603d2039011f),
([w183,w0,w1,w3,w4,w79],0x103d518041a1c3b03d51807a71907a3d507a47190131c3b03d52801342a07a171903d22f03d51802642e03d238011f21d),
([w184,w0,w1,w2,w3,w4,w79],0x1051801c3b0518026026026071905280719021d013013013011f01301c3b0518040260719013),
([w124,w0,w118,w1,w2,w3,w79],0x1041a0260260719042a021d05a046902183d01b013013011f013011f03d5041a02603d504b013),
([w0,w118,w1,w2,w8,w3,w79],0x101c3b053c04026026026071907190528021d02f01a1818f05184d02183f038013013013011f013011f),
([w0,w87,w2,w3,w4,w119],0x10291bc5029471b05a5180291bc205a48601bc2601c291b05a518041a193e01bc26029130295a3029130291bc1d02913),
([w0,w1,w2,w185,w3,w4,w79],0x1051804290451801c6e053c02a026026026021d0191c1b0518045a07193e021d013013013012c2d011f013),
([w0,w118,w1,w2,w3,w4,w79],0x1053c041a041a02602602607190528042a021d02f018046902391b038013013013011f013011f),
([w0,w86,w156,w2,w3,w4,w79],0x1053c041a041a02602602605a0685041a0260729018042a021d0687013013013011f013011f),
([w0,w86,w1,w2,w3,w129,w79],0x105a041a042a026021d0260191c2b04e5042a021d0282904e5042a021d038013013013011f013011f),
([w0,w1,w2,w186,w3,w4,w79],0x1051802a29051801c3b051804026026026021d0191c2b051802a193e07193e021d013013013013011f013),
([w0,w187,w1,w2,w3,w4,w79],0x1051801c6e0518026026026071905280719021d01c6e0518040260719013013013011f013013),
([w121,w0,w1,w2,w8,w3,w79],0x101a2f6e053c04026026026071907190528021d013013013011f01301c01a5a053c026018a19013),
([w124,w0,w86,w87,w2,w3,w79],0x1041a02602601c041a0260718042a021d03d19013013011f013011f0683c041a02604f0685013),
([w0,w86,w87,w2,w8,w3,w79],0x101a2b1b053c0402602602601c0193e05191b0260718071801e021d03d19013013013011f013011f),
([w0,w86,w87,w2,w91,w3,w4],0x10451b053c01a026026024a05192f04193e01e026028042a072b5a021d07192f013013012b7d011f013011f),
([w92,w0,w86,w87,w2,w3,w4],0x1051a2e02602605192f0193e026028071a69021d0729013013011f013011f053c0402603b0729013),
([w14,w0,w86,w2,w8,w3,w79],0x101c3b053c040260260260718071801e021d013013013011f011f0191c2b01993e04b02601e013),
([w0,w86,w1,w2,w8,w91,w79],0x103b043c04c1a026024a0260191c1b0193e042a021d01c2f01a5a01e021d07013011a18e013011f013011f),
([w188,w0,w1,w2,w3,w4,w79],0x1053c041a041a0260260260191c2b05188042a021d013013013011f01301c2f028042a021d07011f),
([w0,w189,w1,w2,w3,w4,w79],0x1053c041a041a02602602607190528041a021d01c2f018046902391b038013013013011f013011f),
([w0,w86,w146,w2,w3,w4,w79],0x1053c041a041a02602602601e05194f041a02607290280469021d0729013013013011f013011f),
([w125,w87,w2,w3,w4,w79],0x102952b1b019b294019b41a02924804826019b48602c05181938019b41a0482602d48102d1302d1302d484a02d13),
([w0,w87,w2,w128,w3,w4,w79],0x1051802a29051801e052804026026026021d01c051802a193e01e026013013013013011f013),
([w0,w87,w2,w3,w129,w4,w79],0x10282905b705041a041a042a026026021d02601c028193805b7041a026013013013013011f013),
([w88,w0,w87,w2,w91,w3,w4],0x104518053c01a026026024a051804193e01e026013013012b7d011f0130528042a01e021d01c01719b),
([w88,w0,w87,w2,w3,w93,w4],0x1018041a042e026022b5c02605193805b38041a026013011f013011f013052805a042a021d01c0171b),
([w165,w0,w87,w1,w2,w3,w79],0x1041a026026072b1da042a021d01c041a026019013013011f01301303d5041a02603d503d013),
([w190,w0,w1,w2,w3,w4,w79],0x1051801c2b0518061c2f0518064a0719052807190738013013013011f01301c5c051804020719013),
([w0,w1,w191,w2,w3,w4,w79],0x10518041aa04518061c2f05180464a01c2b053c01a0264a07190528042a0738073e4b013013013011f012c2d013),
([w122,w0,w1,w89,w3,w4,w79],0x10518041a041a05c056d041a07380528042a074801301301301301303d2025180241a06a2048013),
([w143,w0,w87,w2,w3,w4,w79],0x10518042e0451802602602601c0518043e1b026013013013011f01301e0528042a021d01e013),
([w123,w0,w87,w1,w2,w91,w4],0x1053c026024a0528071a2b021d051801e026019013011a7d011f0130130451801e026042a04d013),
([w0,w192,w1,w2,w3,w4,w79],0x1051801c2b0518021c2f02518021a2e071905280719021d01c2f054f1b041a2e060719013013013011f013013),
([w193,w0,w1,w2,w3,w4,w79],0x101c2f01c3b01a69026026026071907190719021d013013013011f01301c2b05040260719013),
([w0,w1,w194,w2,w3,w4,w79],0x1053c01c3b051a6902602602601c2f018041a6902391b071905280719021d0738013013013011f011f013),
([w123,w0,w1,w2,w91,w4,w79],0x1051802b053c026026024a07190528071a1b021d013013011a1de011f01301e0451801e026042a013),
([w153,w0,w87,w2,w3,w4,w79],0x1053c041a041a02602602601c05381b041a026013013013011f01305b705b5042a021d05b7013),
([w183,w0,w87,w1,w3,w4,w79],0x10518041a041a07a2b0528042a01c0518041a01901301301301301303d202602603d203d011f),
([w124,w0,w87,w1,w2,w3,w93],0x1042e02185c02607182b042a021d03d1c041a026019011f013011f0130130685041a02603d504f013),
([w0,w195,w1,w2,w3,w4,w79],0x101c2f042e041818802602602607190719042a021d01c3b051818801a024a073e013013013011f013012c2d),
([w124,w0,w1,w2,w3,w93,w79],0x102b041a042e02602183d026071907181b042a021d013011f013011f01303d50685041a02603d5013),
([w0,w87,w1,w5,w2,w91,w4],0x1053c0518062e5c04518041a5c020528072e690761b042a051801e061c2f041c3f019013012e5d011f013013013),
([w0,w1,w2,w3,w196,w4,w79],0x10182b1b01c2b4b05184d01a2b1ad01a69041a4f02602602391b026072b6e07181b071929071a1b021d013013012c2d013011f013),
([w197,w0,w1,w2,w3,w4,w79],0x10518041a041a026026026072b6e0528042a021d013013013011f01301c0518041a026019013),
([w0,w87,w1,w2,w137,w3,w4],0x1041a03c02e026026022b5c0528042a072b4b021d0518041a01c2b4b026019013013012b7d011f013013),
([w139,w0,w87,w1,w2,w3,w4],0x101a2e02602607183c071a2e021d01c2f01c3b026019013013011f0130130504026072906e013),
([w0,w87,w1,w2,w8,w91,w4],0x101a2b05041a2b026024a02607181b071a2b042a021d01c2f01e041c1ad026019013011a7d013011f013013),
([w0,w87,w1,w2,w8,w3,w93],0x101a182b05182b0402185c02602607182b071a1b0528021d03d1c01c3b051c1b026019011f013013011f013013),
([w92,w0,w87,w1,w2,w91,w4],0x1053c026024a0528071a2e021d051801e026019013011a5d011f0130130451802b026042a01ad013),
([w87,w1,w2,w91,w3,w141,w4],0x101304518013053c02b05d026011f026024a0528013042a077d2d021d051801e041c1ad01e026019),
([w143,w0,w87,w2,w91,w3,w4],0x104518053c02e026026024a0518041c3e01e026013013012b7d011f0130528042a04b021d01e013),
([w145,w0,w87,w1,w2,w3,w4],0x1041a026026073c188042a021d01c2f041a026019013013011f01301305041a026072b4b01c2f013),
([w0,w87,w1,w2,w3,w148,w4],0x1018051a2e041a2e026022b5c0260528072b4b071a2e021d051c2f01c2f01c3b026019013011f013011f013013),
([w154,w0,w87,w1,w3,w4,w79],0x10518041a041a07a2b0528042a01c0518041a01901301301301301303d026026021d03d6011f),
([w94,w0,w87,w1,w2,w3,w93],0x1042e02186d02607183c042a021d03d1c041a026019011f013011f01301302b041a026052805a013),
([w153,w0,w87,w2,w3,w93,w4],0x103c041a042e026022b5c026051c3805b38041a026013011f013011f01305b504b042a021d05b7013),
([w154,w0,w87,w1,w3,w93,w4],0x1018041a042e0528072b7a042a051c3a07a2f041a019013011f01301301302605c026021d03d6011f),
([w155,w0,w87,w1,w2,w3,w4],0x105180260260528072e69021d051801c3b026019013013011f013013051804026072b4b01c3b013),
([w0,w87,w1,w2,w157,w3,w4],0x104183c05183c01a026026024a07183c042a072b4b021d01c2f041c3b01c3b026019013013012b7d011f013013),
([w125,w1,w2,w128,w3,w4,w79],0x1051802a29051801e052804026026026021d0191c2b052802a193e0193e021d01e01301301e011f013),
([w125,w1,w2,w3,w129,w4,w79],0x10282901b91c05041a041a042a026026021d0260191c2b028193801b919042a021d01301301b93013011f013),
([w88,w125,w1,w2,w91,w3,w4],0x104518053c01a026026024a0528042a0193e021d01301301e011f0130528042a0198021d01b01e),
([w88,w125,w1,w2,w3,w93,w4],0x1018041a042e026022b5c026052801938042a021d013011f013011f013052802f042a021d01b03b),
([w125,w1,w2,w3,w93,w4,w79],0x104f1c02f018041a041a042e026026021b91b0260191c1b052801938042a021d013013011f013011f013),
([w126,w1,w2,w3,w129,w4,w79],0x10282901ba3b05041a041a042a026026021d0260193b2b028193801ba7042a021d01301301ba3013011f013),
([w88,w126,w1,w2,w3,w93,w4],0x1018041a042e026022b5c026052801938042a021d013011f013011f013052806e042a021d0701c),
([w126,w1,w2,w3,w93,w4,w79],0x1029502b018041a041a042e02602602391b026071905280738042a021d013013011f013011f013),
([w0,w1,w198,w2,w3,w4,w79],0x1051802a2e051801d6051801d601c5c052804020191c2b052802a2e01d193807193e013013013011f013013),
([w0,w1,w5,w127,w3,w4,w79],0x1051802f2b051804e60528064d01d29051804021d4d0192f2b05280193e04e701d193e013013013011f013013),
([w199,w0,w1,w2,w3,w4,w79],0x1051802a2e0518024a024a022a2e0191c2b052802a2e024a013013013011f01301c2f052804801d07193e013),
([w0,w1,w5,w2,w128,w4,w79],0x1051801e0528061c2f0518062e3902a290518048020191c2b052807193e0193802a193e013013013011f013013),
([w0,w1,w2,w200,w3,w4,w79],0x10281802a1a02a1a01c2b0504026026026021d0191c2b028193802a193e07191b021d013013013013011f013),
([w201,w0,w1,w2,w3,w4,w79],0x1053c02a1a052a1a0260260260191c2b0518802a193e021d013013013011f01301c2f028042a1a021d071938011f),
([w0,w1,w2,w8,w128,w4,w79],0x101c2f01e01a4f02a2905042a4f026026021d0260191c2b0193807193e02a191b021d013013013013011f013),
([w202,w0,w1,w2,w3,w4,w79],0x102818042e0428180260260260191c2b02819380469021d013013013011f01301c3b05281802a021d07193e012c2d),
([w0,w1,w2,w8,w3,w129,w79],0x104e1c01c3b01a1818f0282905284d04026021d0260260191c2b04e70193e028191b021d013013013013011f013),
([w88,w0,w1,w5,w2,w91,w4],0x1053c0518062e5c045180480205280193e01938042a013012e5d011f013013052803b061c2f042a07011c1e),
([w0,w1,w2,w203,w3,w4,w79],0x10281802a1a02a1a01c2b4b052818042a1a0260260260260719071907190719021d013013013013011f013),
([w88,w14,w0,w2,w3,w4,w79],0x10518041a041a026026026013013013011f0192b1b01e041a02601301c0571b0471b021d0171df07191b),
([w88,w0,w1,w2,w137,w3,w4],0x1041a03c02e026026022b5c0528042a0192b4b021d013013012b7d011f0130528042a06e021d07011c3b),
([w88,w0,w1,w2,w8,w91,w4],0x101a2b050429026024a026019380193e042a021d013011a7d013011f01301c2f03b042a021d07011c1e),
([w88,w0,w1,w2,w8,w3,w93],0x101a182b05290402185c026026019380193e0528021d011f013013011f01302f01c3b0528021d07011c3b),
([w88,w1,w2,w91,w3,w141,w4],0x101304518013053c02b05d026011f026024a0528013042a0193e021d052801e042a0198021d07),
([w88,w145,w0,w1,w2,w3,w4],0x1041a02602601938042a021d013013011f01305041a0260193801301c2f042a021d07011c3b01c2f),
([w88,w0,w1,w2,w3,w148,w4],0x1018051a2e041a2e026022b5c0260528019380193e021d013011f013011f013052801c2f01c3b021d07011c3b),
([w88,w154,w0,w1,w3,w4,w79],0x10518041a041a07a2b0528042a01301301301304e048026021d011f01c0528042a07011b04e1d),
([w88,w154,w0,w1,w3,w93,w4],0x1018041a042e052801938042a013011f01301302605c026021d011f052802f042a07011c3b04e1d),
([w88,w155,w0,w1,w2,w3,w4],0x1051802602605280193e021d013013011f0130518040260193e013052801c3b021d07011c3b01c3b),
([w88,w0,w1,w2,w157,w3,w4],0x104183c05183c01a026026024a01938042a0193e021d013013012b7d011f01301c2f042a01c3b021d07011c3b),
([w1,w130,w2,w204,w3,w4,w79],0x10518042e04518018b3013013026026026011f0198056d01aa02c01ce07190528042a013021d073e),
([w205,w1,w130,w2,w3,w4,w79],0x10518042e0451802602602603b056d01a04a07190528042a021d073e013013013011f02d013),
([w206,w0,w1,w2,w3,w4,w79],0x10518042e0451802602602601c2b0528042a021d013013013011f01301c2b0528042a021d07013),
([w144,w0,w1,w130,w3,w4,w79],0x10518042e0451803f056d04807190528042a073e013013013014a1ce01303f02604c604b021d011f),
([w0,w207,w1,w2,w3,w4,w79],0x10518041a041a02602602607290528041a02601c2b0518041a026019013013013011f013013),
([w133,w0,w1,w5,w3,w4,w79],0x1051802f2b0518024802518040192f2b05280193e021d01301301301301304e60528064d021d07011f),
([w0,w1,w5,w89,w91,w4,w79],0x1051802b053c01c056d03f022902518048022907190528073e0719021d013013012e5d013013013),
([w1,w5,w2,w91,w141,w4,w79],0x10518018b30130198053c02e061c2f0518011f065d18b04290451801307e5d0207190528013073e0738042a),
([w142,w1,w5,w2,w91,w4,w79],0x1051803b053c061c2f0518062e39041c1ab0451807f1a0207190528073e0738042a01301305d011f013013),
([w144,w0,w1,w5,w91,w4,w79],0x1051802b053c044a044a04c4a07190528073e042a013013012e5d01301303f051803904c6073e011f),
([w165,w0,w1,w89,w2,w3,w79],0x1041a03d2f0242e01c041a060719042a021d0719013013011f01301303d5041a0251801da6d03d5013),
([w0,w1,w2,w208,w3,w4,w79],0x1051802a69051801c2b052804026026026021d0191c2b052802a193e07193e021d013013013013011f013),
([w0,w1,w89,w136,w3,w4,w79],0x1051804290451803f0253c01a01c056d044803f07190528042a021d07190130130130121d013013),
([w1,w89,w2,w204,w3,w4,w79],0x10518042e04518018b30130130292025180242e011f01c056d041aa018b30607190528042a013021d0719),
([w144,w0,w1,w89,w3,w4,w79],0x10518042e0451801c056d044807190528042a071901301301301301303f0251804803f021d011f),
([w0,w209,w1,w2,w3,w4,w79],0x10518041a041a02602602607480528041a021d01c2b0518041a026019013013013011f013013),
([w1,w89,w2,w3,w141,w4,w79],0x10518018b3013045d04518013029202518011f0245d01c056d018b3041aa0607190528013042a021d0719),
([w210,w0,w1,w2,w3,w4,w79],0x1051801c2b0518026026026071905280719026013013013011f01301c2b0518040260719013),
([w1,w2,w136,w3,w211,w4,w79],0x10518018b3013042904518013018b053c02c05d061c2f0518011f0464a0264a07190528013042a073e0738),
([w212,w1,w2,w136,w3,w4,w79],0x10518041c2b0451807f3b053c01a061c2f05180464a01d64a07190528042a073e073801301301302d011f013),
([w213,w0,w1,w2,w3,w4,w79],0x10518042e0451802602602601c2b0528042a026013013013011f01301c2b0528042a02607013),
([w0,w1,w2,w3,w214,w4,w79],0x1051802b053c041a041a042e02602602391b026071c1b052807191b042a021d013013012c2d013011f013),
([w215,w0,w2,w8,w3,w4,w79],0x101c2f01c3b019c1801c2b0504026026026026013013013013011f0719071907190719021d013),
([w216,w0,w1,w8,w3,w4,w79],0x101c2f01c3b07b1801c2b0504071907190719071901301301301301304c202604c604c6021d011f),
([w155,w0,w1,w2,w8,w4,w79],0x101c2f01c2e1b05026026026071907190719021d013013013011f01305e1c05e1a05e1a0260719013),
([w145,w0,w1,w2,w8,w3,w79],0x101c3b01c3c1b04026026026071907190719021d013013013011f01304c1c04c1a04c180260719013),
([w0,w1,w2,w137,w3,w4,w138],0x1051e8041d901a1ab01b03c02e021c2f026026022b5c071c1b07190719072b6e021d011c3b013013012b7d011f013),
([w140,w0,w1,w2,w137,w3,w4],0x1041a01b01b026026022b5c0528042a072b6e021d013013012b7d011f0130518041a04b0260719013),
([w1,w2,w137,w3,w217,w4,w79],0x10518013013041a041a01307d01c902c05d026026011f026027e1b07190528013042a072d1b021d),
([w218,w1,w2,w137,w3,w4,w79],0x10518041a041a02b03c02e02602602602391b07190528042a072c1b021d01301301302d011f013),
([w0,w2,w137,w3,w219,w4,w79],0x1051807190528041a041a042a06e018801b069026026021d02602581b013013013013012c2d011f),
([w215,w0,w1,w2,w3,w4,w79],0x10518041a041a02602602601c2b0528042a021d013013013011f01301c2b0528042a021d07013),
([w215,w0,w2,w137,w3,w4,w79],0x10518041a041a02b03c02e026026026021891b013013013011b011f07190528042a04b021d013),
([w215,w0,w2,w3,w4,w79],0x10189518019c41a019c1891a018926018926019c18960131c3b0189528019c42a018921d07191c2b0189528019c42a018921d013719),
([w216,w0,w1,w137,w3,w4,w79],0x10518041a041a02b03c02e07190528042a071b013013013011b01304c202604c6039021d011f),
([w216,w0,w1,w3,w4,w79],0x104c51807b41a07b4c1a07191c2b04c52807b42a0131c3b04c52807b42a01371904c22f04c51804c62e021d738011f21d),
([w155,w0,w1,w2,w137,w4,w79],0x1051801b01b026026022e1aa07190528072e69021d013013012e5d011f01305e405e1a04b026042a013),
([w145,w0,w1,w2,w137,w3,w79],0x1041a01b01b026026023c6d0719042a073c188021d013013013c1c9011f01304c504c1a04b0260528013),
([w140,w0,w1,w2,w3,w4,w79],0x10518041a041a02602602607190528042a021d013013013011f01301c0518041a0260719013),
([w0,w220,w2,w8,w3,w4,w79],0x10182b1b01a2b1b01a1818f02b291b05040260260260260719071907190719021d013013013013011f013),
([w0,w1,w221,w8,w3,w4,w79],0x10182f1b01a2f2b018c1a02f2b03c02e018c6026018c2018c20719071907190719021d013013013013011f013),
([w0,w1,w2,w8,w91,w4,w138],0x101ca2f03b01a2b0403c01a2b021c2f026024a026071c1b0719073e0719021d011c1e013011a7d013011f013),
([w0,w1,w2,w8,w3,w93,w138],0x102f018c3b01a182b050182b02e021c1b02185c026026071c1b073807190719021d011c3b011f013013011f013),
([w0,w220,w1,w2,w3,w4,w79],0x10518041a041a02602602602b6e0518041a021d01c2b6e0518041a021d07013013013011f013013),
([w0,w220,w2,w3,w4,w79],0x102952b1ea02942b1e9041a518029248048260482602972b6e0518719041a71904821d029130291302913029481d02913),
([w0,w1,w221,w3,w4,w79],0x102918c1ae0292f2b018c1a183c018c29018c486018c22e02972f2b018c19183c07191a2e04821d0291302918c302913029481d02913),
([w0,w1,w2,w137,w3,w4,w79],0x10518041a041a02b03c02e02602602602391b07190528042a074b1b021d013013013012c2d011f013),
([w0,w1,w2,w8,w157,w4,w79],0x101c2f06c1c06c1a042903c06c4026026024a02607190719073e042a021d013013011a18e013011f013),
([w0,w1,w2,w8,w3,w148,w79],0x10591c01c3b0591a0529059502e02602183f0260260719073807190528021d013011f013013011f013),
([w139,w140,w0,w1,w2,w3,w4],0x101a1818f02602607190719021d013013011f01301c2f01c3b02607190130504026071901301b),
([w0,w222,w1,w2,w3,w4,w79],0x10518041a041a02602602607290518041a021d01c2b0518041a026019013013013011f013013),
([w140,w0,w1,w2,w8,w91,w4],0x101a2b05041a2b026024a0260719073e042a021d013011a7d013011f01301cb1801cb1c01ab0260719013),
([w140,w0,w1,w2,w8,w3,w93],0x101a182b05182b0402185c026026073807190528021d011f013013011f01301cb1c019a1a01ae0260719013),
([w0,w223,w1,w2,w3,w4,w79],0x10518041a041a0260260260192b6e0528042a021d01c2b6e0528042a021d07013013013011f013012c2d),
([w1,w2,w8,w91,w141,w4,w79],0x101c2f01301301980184f1b01a04290501307e5d026026011f024a02607190719013073e042a021d),
([w1,w2,w8,w141,w4,w79],0x104f1c181b018e13018e7e3045d1c7d049018e1307e2604f67e018e7e1d07e26018e719018e4f19018e13018e4719018e7e2),
([w142,w1,w2,w8,w91,w4,w79],0x101c2f03b01a7f041c1ab0507f1a026026024a02607190719073e042a021d013013018e013011f013),
([w143,w0,w1,w2,w8,w4,w79],0x101c2f042e0502602602601c2b03e189042a021d013013013011f01301e01a4f042a021d07013),
([w145,w0,w1,w2,w8,w91,w79],0x103b043c04c1a026024a0260719073e042a021d013011a1b013011f01306c18018f06c40260719013),
([w0,w1,w2,w8,w91,w93,w79],0x102f03b05e18042905e1804c1a02602183f024a02607190738073e042a021d013011f011a1b013011f013),
([w153,w0,w1,w2,w8,w3,w79],0x101c3b053c0402602602601c2b01a3819c0528021d013013013011f01304e1c01a1818f0528021d07013),
([w154,w0,w1,w8,w3,w93,w79],0x102f01c3b01a187b051c1ae07b18040719073807190528013011f01301301303a03f026026021d011f),
([w155,w0,w1,w2,w8,w93,w79],0x102f052e05e18026021859026071907380528021d013011f013011f01305e1c018f05e1a0260719013),
([w115,w1,w2,w3,w141,w4,w79],0x1051801e013045d04518013026026011f02607190528013042a021d01980518802c01b024a03e),
([w143,w1,w2,w3,w141,w4,w79],0x1051801e013045d04518013026026011f02601c7d0528013042a021d01e052801e042a021d07),
([w1,w130,w2,w3,w141,w4,w79],0x10518018b3013045d04518013026026011f0260198056d03901aa04a07190528013042a021d073e),
([w144,w1,w2,w3,w141,w4,w79],0x10518018b3013045d0451801301c2f0518011f045d07190528013042a0738018b0518018b1f07e5d02073e),
([w1,w2,w137,w3,w141,w4,w79],0x10518013013041c1980451801307d03c01b05d026026011f0260218b1b07190528013042a072d1b021d),
([w145,w1,w2,w3,w141,w4,w79],0x101c2f013013041c198043c1b013026026011f02607190719013042a021d07e1c0507e307e5d0260719),
([w1,w2,w3,w141,w93,w4,w79],0x104f1c02f018013013011f045d0451b045d0130260260218b1b011f026071905280738013042a021d),
([w142,w1,w130,w2,w3,w4,w79],0x10518042e0451802602602603b056d01a04a07190528042a021d073e013013013011f01b013),
([w142,w144,w1,w2,w3,w4,w79],0x10518042e0451801c2f0518042e07190528042a073807f3b051807f1a02073e013013013011f01307f1f),
([w92,w142,w1,w2,w91,w4,w79],0x10518049053c026026024a07190528073e021d01301305d011f01301ab0451802c026042a013),
([w142,w1,w2,w137,w3,w4,w79],0x10518041a041a02b03c02e02602602602391b07190528042a072c1b021d01301301304f011f013),
([w142,w145,w1,w2,w3,w4,w79],0x101c2f041a041a02602602607190719042a021d07f1c0507f1a0260719013013013011f01307f3),
([w142,w1,w2,w3,w93,w4,w79],0x107f1c02f018041a041a042e02602602391b026071905280738042a021d013013011f013011f013),
([w94,w142,w1,w2,w3,w4,w79],0x107f1c041a041a02602602607190719042a021d013013029011f01302f05041a0260719013),
([w0,w1,w224,w2,w3,w4,w79],0x10518042e0451801d60518042e01c5c0528042a0201c2b0528042a01d3e3801897013013013011f013013),
([w0,w1,w2,w3,w225,w4,w79],0x10281801c2b05041a041a042a026026021d0260191c2b0281918901897042a021d013013013013011f013),
([w0,w226,w1,w2,w3,w4,w79],0x10518042e04518024a024a0242e07190528042a024a01c2f05180469024a03e013013013011f013011f),
([w0,w1,w2,w91,w148,w4,w79],0x1052905e401803b051a2e05e40260260241b024a07190528042a073e021d013013011f011a5d011f013),
([w215,w0,w2,w91,w3,w4,w79],0x10518019c1c0451803b053c01a026026026024a013013013011b011f07190528042a01893e021d013),
([w216,w0,w1,w91,w3,w4,w79],0x1051807b1c0451803b053c01a07190528042a073e013013013011b01304c202604c604c021d011f),
([w155,w0,w1,w2,w91,w4,w79],0x1051803b052e1b026026024a07190528073e021d013013012e5d011f01305e405e1805e4026042a013),
([w140,w0,w1,w2,w91,w3,w4],0x104518052b1b01a026026024a0528042a073e021d013013012b7d011f0130518041c1ab04c3b0260719013),
([w0,w227,w1,w2,w3,w4,w79],0x1053c041a041a026026026073805188042a021d01c2f05188041a026019013013013011f013013),
([w145,w0,w1,w2,w3,w93,w79],0x102f041a043c1b026023c6d02607190738042a021d013011f013011f01304c506c504c1a0260528013),
([w154,w0,w1,w91,w3,w4,w79],0x1051807b1c0451803b053c01a07190528042a073e013013013011b01304c02602604c4a021d011f),
([w0,w1,w2,w3,w228,w4,w79],0x101c2b01c2b05183c042904183c029026026026026071907190719042a021d013013013013011f013),
([w229,w0,w1,w2,w3,w4,w79],0x10518041a041a061c2f0518042e07380528041a0738013013013011f01301c5c0518041a02048013),
([w230,w0,w1,w2,w3,w4,w79],0x101c2f041a041a02602602607190719041a021d013013013011f01301c2b05041a0260719013),
([w92,w231,w0,w1,w3,w4,w79],0x1051807b1c051807190528071901301301301305960480596021d011f03b051801b0719013059),
([w232,w0,w1,w2,w3,w4,w79],0x1053c041a041a02602602601c2b0528041a021d013013013011f01301c2f0528041a021d07013),
([w231,w0,w1,w3,w148,w4,w79],0x1051c2f07b2f01801c3b051a2e0591a0719052807380719013013011f01301305960260390596021d011f),
([w231,w0,w1,w3,w4,w79],0x105951807b1c1a1b07b591a07191c2b05952807b191a2e0131c3b05952807b31a5d01371905961c05951805961a021d738011f21d),
([w0,w1,w2,w3,w233,w4,w79],0x1052901c2b02901c2b051a2e041a2e0260260260260719052807190719021d013013013013011f013),
([w92,w154,w0,w1,w3,w4,w79],0x1051807b1c0518071905280719013013013013059048026021d011f03b05180407190130592),
([w234,w0,w1,w3,w93,w4,w79],0x10781c02f018041a041a042e071905280738042a013013011f01301307820260782026021d0781d),
([w149,w1,w2,w3,w4,w150,w79],0x10130529013041a013041a0260121d02602607190130528042a021d02f01b018045d021f6b0738),
([w154,w149,w0,w1,w3,w4,w79],0x1053c041a041a07190528042a01301301301302f018045d073801f078026026021d0121d01b),
([w154,w0,w1,w3,w4,w150,w79],0x106b3b05180528041a042a041a071907190528042a01c3b010528042a071906b06b1d026026021d021d),
([w151,w152,w1,w2,w3,w4,w79],0x10529041a041a02602602607190528042a021d02b03c042e021f39071f1b04f0290130121d01301b),
([w151,w154,w0,w1,w3,w4,w79],0x1053c041a041a07190528042a01c3b0528042a071907c026026021d021d07c1c0528042a07190107c2),
([w235,w0,w2,w3,w93,w4,w79],0x104f1c02f018041a041a042e026026021cc1b026013013012d1b0130121d071905280738042a021d013),
([w236,w0,w1,w3,w93,w4,w79],0x104f1c02f018041a041a042e071905280738042a013013011f01301305f202605f2026021d05f2),
([w0,w100,w1,w2,w3,w93,w4],0x1018041a042e026022b5c02605280738042a021d052904f041a0260719013012b2d0130121d013013),
([w154,w152,w0,w1,w3,w4,w79],0x10518041a041a07190528042a01301301301302b03c042e077a1b01f05f026026021d0121d039),
([w183,w0,w1,w3,w93,w4,w79],0x103d1c02f018041a041a042e071905280738042a013013011f01301303d202607a3902603d2011f),
([w154,w0,w118,w1,w3,w4,w79],0x1053c041a041a07190528042a02f0180469038013013013013011f03d026026021d058011f),
([w153,w154,w0,w1,w3,w4,w79],0x1053c041a041a01c2b0528042a01301301301304e026026021d011f07a2f07a5042a0701307a2),
([w0,w1,w2,w237,w3,w4,w79],0x1051802a1a051801c2b052804026026026021d0191c2b052802a1919c019c7021d013013013013011f013),
([w238,w154,w0,w1,w3,w93,w79],0x102f041a042e07190738042a013011f01301303a06d042e0738011f01ae03a041a052801302),
([w154,w0,w1,w137,w3,w4,w79],0x10518041a041a02b03c02e07190528042a077a1b013013013011b01304c02602603f021d011f),
([w154,w155,w0,w1,w3,w4,w79],0x1051801c3b051807190528071901301301301307b1c07b18040719013059026026021d011f07b6),
([w94,w154,w0,w1,w3,w93,w79],0x103a041a042e07190738042a013011f01301303a06d026021d011f01ae07a041a052801303a),
([w239,w154,w0,w1,w3,w4,w79],0x10518041a041a07190528042a01c3b0528042a071907c0518042e073801d1f1be07c1c0528042a07190102),
([w154,w0,w240,w1,w3,w4,w79],0x10518041a041a07190528042a05f2b053c042e077a1b01301301301301f05f026026021ac01d0121be),
([w241,w154,w0,w1,w3,w4,w79],0x10518041a041a07190528042a01c3b0528042a071906b026026021ac021f1b06b3b0528042a07190101d),
([w154,w242,w0,w1,w3,w4,w79],0x10518041a041a07190528042a0130130130130782f0518045d073801f0780518042e0738011d1b02),
([w243,w154,w0,w1,w3,w4,w79],0x10518041a041a01c2b0528042a01301301301304e025180242e07a2011f04e1c0528042a0701301d),
([w154,w0,w244,w1,w3,w4,w79],0x10518041a041a07190528042a03d2f05180469038013013013013011f03d025180242e07a201d011f),
([w245,w154,w0,w1,w3,w4,w79],0x1051801c3b0518071905280719013013013013059051807b60738011f0593b051804071901302),
([w154,w0,w1,w246,w3,w4,w79],0x10518041a041a04c2b053c02e07190528042a077a1b013013013011b01304c051807b6020738011f),
([w1,w2,w3,w217,w93,w4,w79],0x104f1c02f018013013011f041a041a045d013026026027e1b011f026071905280738013042a021d),
([w218,w1,w2,w3,w93,w4,w79],0x107f1c02f018041a041a042e02602602391b026071905280738042a021d013013011f013011f013),
([w215,w0,w2,w3,w93,w4,w79],0x101891c02f018041a041a042e026026021891b026013013011f013011f07190528019c38042a021d013),
([w216,w0,w1,w3,w93,w4,w79],0x104c1c02f018041a041a042e071905280738042a013013011f01301304c202607b3904c6021d011f),
([w140,w0,w1,w2,w3,w93,w4],0x1018041a042b1b026022b5c02605280738042a021d013011f013011f013051c1ae05e2f041a0260719013),
([w0,w247,w1,w2,w3,w4,w79],0x10518042e04518026026026073e05280469021d01c3b05180469026019013013013011f013013),
([w0,w1,w2,w157,w3,w93,w79],0x102f042904183c04c505e3c01a02602186d026024a07190738042a0528021d013011f01301528011f013),
([w248,w0,w1,w2,w3,w4,w79],0x1051801c3b0518026026026071905180719021d013013013011f01301c2b0518040260719013),
([w94,w249,w1,w2,w3,w4,w79],0x107f1c041a041a02602602607190719042a021d013013029011f01302f028041a0260719013),
([w1,w2,w157,w3,w250,w4,w79],0x101c2f013013042904183c01307e3b05183c02c05d026026011f026024a07190719013042a073e021d),
([w249,w1,w2,w157,w3,w4,w79],0x101c2f041c3b04183c07f3b028183c01a026026026024a07190719042a073e021d01301301302d011f013),
([w251,w0,w1,w2,w3,w4,w79],0x10518042e0451802602602601c2b0518042a021d013013013011f01301c3b0518042a021d07013)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D5 : List StD := ([
([w154,w0,w104,w3,w4,w79],0x10518041a041a07190528042a013013013013019e048026021d011f),
([w84,w154,w85,w1,w3,w4],0x1041a0528042a053c041a073e048026021d024a011c011c011c019f012f),
([w252,w0,w1,w2,w3,w79],0x1041a0260260719042a021d013013011f0130518041a0260528013),
([w253,w0,w87,w2,w3,w4],0x1041a0260260518041a026013013011f0130528042a0271d0190177d),
([w0,w87,w2,w167,w3,w4],0x104518052802a026026024a051804193e07193e0260130130177d011f013),
([w165,w0,w1,w2,w3,w79],0x1041a0260260719042a021d013013011f0130518041a0260528013),
([w254,w0,w1,w3,w4,w79],0x10518041a041a07380528042a013013013013058026026048013),
([w90,w254,w0,w1,w3,w4],0x1041a0528042a0130130130562f041a0480130518041a073801302),
([w0,w29,w87,w5,w91,w4],0x1053c02518021a5c051801e021c1ad0528072e5801e076013012e5d013013013),
([w255,w0,w1,w2,w3,w79],0x1041a0260260719041a021d013013011f0130518041a0260528013),
([w123,w87,w60,w2,w4,w79],0x10518026026013013011f01c051802601301e0451802601301b8),
([w87,w60,w2,w8,w4,w79],0x10182b1b042e05026026026013013013011f01c0193804191b026013),
([w87,w60,w2,w3,w93,w4],0x10180451b042e026022b5c026013011f013011f0519380193804193b026013),
([w14,w60,w2,w8,w4,w79],0x101c2f042e05026026026013013013011f0191c2b01e018d026013),
([w1,w60,w2,w8,w93,w79],0x102f042e042e02602181a8026013011f013011f0191c1b019380428021d013),
([w154,w1,w60,w3,w4,w79],0x10518042e045180130130130191c2b05280418d01301a8026026011f021d),
([w154,w61,w1,w3,w4,w79],0x10518041a041a07190528042a01301301301301bd026026021d011f),
([w14,w172,w2,w3,w4,w79],0x10518041a041a02602602601301e013011f0191c2b01e018e402601e),
([w215,w0,w2,w3,w4,w79],0x10518041a041a026026026013013013011f07190528042a021d013),
([w256,w0,w1,w3,w4,w79],0x10518041a041a07190528042a013013013013026026026021d011f),
([w123,w1,w175,w2,w4,w79],0x1051802602601e013011f07190528021d01301e0451802601e019b4),
([w143,w123,w0,w2,w4,w79],0x10518026026013013011f01e043e02601301e0528021d01301e),
([w0,w33,w2,w196,w4,w79],0x10182b1b0419041902602602438071a071a041e021d0130130142e011f0171b),
([w0,w33,w87,w2,w8,w93],0x1042e02185c0260193804191b026071818f0428021d071a011f013011f0130171b),
([w153,w124,w0,w2,w3,w79],0x1041a026026013013011f0538041a0260130719042a021d01305b5),
([w257,w0,w87,w2,w3,w4],0x1041a0260260518041a026013013011f013053c042a021d019011d8),
([w0,w87,w2,w185,w3,w4],0x104518053c02a026026021d051804193e07193e026013013011d8011f013),
([w183,w0,w1,w3,w4,w79],0x10518041a041a07190528042a013013013013026026026021d011f),
([w0,w86,w2,w3,w196,w79],0x1051901a2b1ad041db0260253c0260718055a0718021d0130153e013011f011f),
([w0,w86,w87,w2,w8,w91],0x1043c024a02601e04191ad026071a18f01e021d0718011a7d013011f013011f),
([w258,w0,w1,w3,w4,w79],0x10518041a041a07190528041a013013013013026026026021d011f),
([w125,w87,w2,w3,w93,w4],0x1018041a042e026022b5c02605193801938041a026013011f013011f013),
([w259,w0,w1,w2,w3,w79],0x101c3b02602607190719021d013013011f0130518041dc0260528013),
([w260,w0,w1,w3,w4,w79],0x1051801c3b0518071905280719013013013013026026026021d011f),
([w0,w1,w261,w3,w4,w79],0x10182f1b01a2f2b01a2e026026026073807183c0738021d013013013011f013),
([w0,w1,w2,w3,w196,w93],0x105182f01a69041d902185c0251b02607182b0528071a1b021d011f01528013011f013),
([w125,w87,w2,w91,w3,w4],0x104518053c01a026026024a051804193e01e02601301301e011f01e),
([w154,w125,w1,w3,w4,w79],0x10518041a041a0191c2b0528042a01301301301301b9048026021d011f),
([w154,w126,w1,w3,w4,w79],0x10518041a041a07190528042a01301301301301ba048026021d011f),
([w14,w0,w2,w128,w4,w79],0x1051801e041a026026021d013013013011f02a1901e041a026013),
([w14,w0,w2,w3,w129,w79],0x10518041a041a026021d026013013013011f028190518041a026013),
([w88,w0,w2,w3,w214,w4],0x1053c041a042e02602193802601301193e013011f052806e042a021d0171c),
([w262,w0,w1,w3,w4,w79],0x10518041a041a07380528042a013013013013026026026021d011f),
([w155,w140,w0,w1,w2,w4],0x10260528021d013011f01305180260719013041a026042a01305e4),
([w145,w140,w0,w1,w2,w3],0x1026042a021d013011f013041a0260719013041a026052801304c5),
([w0,w220,w2,w137,w3,w4],0x1041a03c02e026026022b5c0518041a072b6e021d013013012b7d011f013),
([w263,w0,w1,w2,w3,w4],0x101a1ab02602607190719021d013013011f013053c042e021c2f071c2b011c3b),
([w215,w2,w3,w217,w4,w79],0x10518013013041a041a013026026011f02607190528013042a021d),
([w216,w1,w3,w217,w4,w79],0x10518013013041a041a01307190528013042a07e202607e1d07e6021d),
([w218,w215,w2,w3,w4,w79],0x10518041a041a02602602607190528042a021d013013013011f013),
([w218,w216,w1,w3,w4,w79],0x10518041a041a07190528042a07f202607f6021d01301301301307f2),
([w216,w0,w3,w219,w4,w79],0x1051807190528041a041a042a013013013013026026021d026011f),
([w215,w216,w0,w3,w4,w79],0x10518041a041a0130130130189202601896011f07190528042a01301891d),
([w155,w145,w0,w1,w2,w79],0x10260719021d013011f01305180260528013041a026042a01305e1a),
([w0,w220,w2,w8,w91,w4],0x101a2b050429026024a0260719073e041ad021d013011a7d013011f013),
([w0,w220,w2,w8,w3,w93],0x101a182b05290402185c0260260738071905728021d011f013013011f013),
([w0,w1,w221,w8,w3,w93],0x101a182b0182b02e018c18018c2018c2073807190719021d011f013013011f013),
([w216,w0,w1,w3,w4,w79],0x10518041a041a07190528042a013013013013026026026021d011f),
([w145,w1,w2,w8,w141,w79],0x1013043c013026011f0260719013042a021d07e1c07e307e180260719),
([w1,w2,w8,w141,w93,w79],0x102f013011f045d045d013026021818b011f02607190738013042a021d),
([w123,w1,w2,w141,w4,w79],0x1051801e013026026011f07190528013021d01e0451801e026019b4),
([w215,w2,w3,w141,w4,w79],0x10518013013045d04518013026026011f02607190528013042a021d),
([w216,w1,w3,w141,w4,w79],0x10518013013045d0451801307190528013042a07e202607e1d07e6021d),
([w264,w1,w2,w3,w4,w79],0x10518042e0451802602602607190528042a021d013013013011f013),
([w154,w1,w3,w141,w4,w79],0x10518013013045d0451801307190528013042a07e026011f026021d),
([w1,w265,w2,w3,w4,w79],0x10518042e04518026026026013013013011f07190528042a021d013),
([w142,w215,w2,w3,w4,w79],0x10518041a041a02602602607190528042a021d013013013011f013),
([w142,w216,w1,w3,w4,w79],0x10518041a041a07190528042a07f202607f6021d01301301301307f2),
([w154,w142,w1,w3,w4,w79],0x10518041a041a07190528042a01301301301307f026026021d011f),
([w231,w0,w1,w91,w4,w79],0x1051803b053c07190528073e013013011a5d01302604804c4a021d011f),
([w266,w1,w2,w3,w4,w79],0x10529041a041a02602602607190528042a021d04f029013011f013),
([w0,w267,w1,w3,w4,w79],0x1053c041a041a07190528042a026026026021d0130130130130121d),
([w151,w235,w2,w3,w4,w79],0x1053c041a041a02602602607190528042a021d04f0290130121d013),
([w154,w235,w0,w3,w4,w79],0x10518041a041a01301301307190528042a01301cc0260260121d021d),
([w154,w1,w3,w217,w4,w79],0x10518013013041a041a01307190528013042a07e026011f026021d),
([w154,w218,w1,w3,w4,w79],0x10518041a041a07190528042a01301301301307f026026021d011f),
([w154,w215,w0,w3,w4,w79],0x10518041a041a01301301307190528042a0130189026026011f021d),
([w154,w268,w0,w3,w4,w79],0x10518041a041a01301301307190528042a01301cc0260260121be021ac),
([w241,w242,w1,w3,w4,w79],0x10518041a041a07190528042a026026026021ac013013013011d01be),
([w154,w1,w3,w269,w4,w79],0x10518013013041a041a01307190528013042a07e026011f026021ac),
([w154,w270,w1,w3,w4,w79],0x10518041a041a07190528042a01301301301307f0518042e0738011f),
([w154,w271,w0,w3,w4,w79],0x10518041a041a01301301307190528042a0130189026026011f026)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D4 : List StD := ([
([w60,w2,w196,w4,w79],0x10182b1b04190419026026024380130130142e011f),
([w87,w60,w2,w8,w93],0x1042e02185c026011f013011f0193804191b026013),
([w0,w33,w2,w196,w93],0x10438021cf0243807690428021d011f01428011f0171b),
([w0,w1,w261,w3,w93],0x101a2e02185c02607380738021d011f013011f013)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
noncomputable def b8_D3 : List StD := ([
([w60,w2,w196,w93],0x10438021cf02438011f0142e011f)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P 900 p.2 [])
def b8_D2 : List StD := []
theorem b8_I2 : LevelN true b8_T 2 b8_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C3x0 : levelOK true b8_T b8_t 2 (b8_D2.map Prod.fst) ((b8_D3.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I3 : LevelN true b8_T 3 b8_D3 := levelStep b8_B b8_W b8_I2 (chunks 16 b8_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C3x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C4x0 : levelOK true b8_T b8_t 3 (b8_D3.map Prod.fst) ((b8_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I4 : LevelN true b8_T 4 b8_D4 := levelStep b8_B b8_W b8_I3 (chunks 16 b8_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x0 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x1 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x2 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x3 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x4 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C5x5 : levelOK true b8_T b8_t 4 (b8_D4.map Prod.fst) ((b8_D5.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I5 : LevelN true b8_T 5 b8_D5 := levelStep b8_B b8_W b8_I4 (chunks 16 b8_D5 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C5x0
  · exact b8_C5x1
  · exact b8_C5x2
  · exact b8_C5x3
  · exact b8_C5x4
  · exact b8_C5x5
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x0 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x1 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x2 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x3 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x4 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x5 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x6 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x7 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x8 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x9 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x10 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x11 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x12 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x13 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x14 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x15 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (15*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x16 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (16*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x17 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (17*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x18 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (18*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C6x19 : levelOK true b8_T b8_t 5 (b8_D5.map Prod.fst) ((b8_D6.drop (19*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I6 : LevelN true b8_T 6 b8_D6 := levelStep b8_B b8_W b8_I5 (chunks 16 b8_D6 20 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C6x0
  · exact b8_C6x1
  · exact b8_C6x2
  · exact b8_C6x3
  · exact b8_C6x4
  · exact b8_C6x5
  · exact b8_C6x6
  · exact b8_C6x7
  · exact b8_C6x8
  · exact b8_C6x9
  · exact b8_C6x10
  · exact b8_C6x11
  · exact b8_C6x12
  · exact b8_C6x13
  · exact b8_C6x14
  · exact b8_C6x15
  · exact b8_C6x16
  · exact b8_C6x17
  · exact b8_C6x18
  · exact b8_C6x19
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x0 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x1 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x2 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x3 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x4 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x5 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x6 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x7 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x8 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x9 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x10 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C7x11 : levelOK true b8_T b8_t 6 (b8_D6.map Prod.fst) ((b8_D7.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I7 : LevelN true b8_T 7 b8_D7 := levelStep b8_B b8_W b8_I6 (chunks 16 b8_D7 12 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C7x0
  · exact b8_C7x1
  · exact b8_C7x2
  · exact b8_C7x3
  · exact b8_C7x4
  · exact b8_C7x5
  · exact b8_C7x6
  · exact b8_C7x7
  · exact b8_C7x8
  · exact b8_C7x9
  · exact b8_C7x10
  · exact b8_C7x11
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C8x0 : levelOK true b8_T b8_t 7 (b8_D7.map Prod.fst) ((b8_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C8x1 : levelOK true b8_T b8_t 7 (b8_D7.map Prod.fst) ((b8_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I8 : LevelN true b8_T 8 b8_D8 := levelStep b8_B b8_W b8_I7 (chunks 16 b8_D8 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C8x0
  · exact b8_C8x1
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b8_C9x0 : levelOK true b8_T b8_t 8 (b8_D8.map Prod.fst) ((b8_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b8_I9 : LevelN true b8_T 9 b8_D9 := levelStep b8_B b8_W b8_I8 (chunks 16 b8_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C9x0
  ))
theorem b8_L : LowN true b8_R b8_T 10 := lowSearch b8_B b8_I9 (by decide +kernel)
def b9_T : Nat := 0xfaa8eaa8f8a8c888faa8c888a8a88888
def b9_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,38,46),(4,5,21),(5,14,46),(6,14,78)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0x33333333333333333333333333333333,10,[6, 5, 3, 4, 2, 0]) := mkSlice (w:=0) b9_B b8_B b8_L (by decide +kernel)
def b9_Z : List SliceD := [(0x33333333333333333333333333333333,10,[6, 5, 3, 4, 2, 0])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[],[],[[]])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_P : List Nat := [0]
noncomputable def b9_D10 : List StD := ([
([w0,w1,w2,w3,w4,w79,w272],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P 900 p.2 [])
def b9_D9 : List StD := []
theorem b9_I9 : LevelN true b9_T 9 b9_D9 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_C10x0 : levelOK true b9_T b9_t 9 (b9_D9.map Prod.fst) ((b9_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b9_I10 : LevelN true b9_T 10 b9_D10 := levelStep b9_B b9_W b9_I9 (chunks 16 b9_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C10x0
  ))
theorem b9_L : LowN true b9_R b9_T 11 := lowSearch b9_B b9_I10 (by decide +kernel)
def b10_T : Nat := 0xffecffe0fac80000ffecffe0fac80000
def b10_R : List Nat := [0, 1, 2, 3, 4, 5]
def b10_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,18,22),(3,17,25),(4,3,19),(5,5,37)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN false b10_R b10_T (0x4444444444444444,5,[3, 2, 4, 5]) := mkSlice (w:=2) b10_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b10_S1 : SliceN false b10_R b10_T (0xa0a0a0a0a0a0a0a,4,[1, 5, 3, 4]) := mkSlice (w:=1) b10_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b10_S2 : SliceN false b10_R b10_T (0x55005500550055,5,[2, 4, 5, 1]) := mkSlice (w:=0) b10_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b10_S3 : SliceN false b10_R b10_T (0xc0c0c0c0c0c0c0c,4,[0, 3, 5, 4]) := mkSlice (w:=2) b10_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b10_S4 : SliceN false b10_R b10_T (0x3333000033330000,6,[0, 2, 5, 3]) := mkSlice (w:=16) b10_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b10_S5 : SliceN false b10_R b10_T (0xff000000ff0000,6,[0, 2, 5, 1]) := mkSlice (w:=16) b10_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b10_S6 : SliceN false b10_R b10_T (0xff00ff00000000,4,[0, 4, 1, 2]) := mkSlice (w:=32) b10_B b1_B (lower_down b1_L) (by decide +kernel)
def b10_Z : List SliceD := [(0x4444444444444444,5,[3, 2, 4, 5]),(0xa0a0a0a0a0a0a0a,4,[1, 5, 3, 4]),(0x55005500550055,5,[2, 4, 5, 1]),(0xc0c0c0c0c0c0c0c,4,[0, 3, 5, 4]),(0x3333000033330000,6,[0, 2, 5, 3]),(0xff000000ff0000,6,[0, 2, 5, 1]),(0xff00ff00000000,4,[0, 4, 1, 2])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN false b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,b10_S2,b10_S3,b10_S4,b10_S5,b10_S6,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(2,[]),(5,[]),(1,[]),(4,[(1,0,1)]),(4,[(1,0,2)]),(3,[]),(5,[(0,1,2)]),(6,[]),(4,[(1,1,2)])]
def b10_t : Tabs := (b10_C.map (mkCut false b10_Z),[(19,21),(38,35),(19,26),(37,52),(25,21),(22,15),(38,15),(40,35),(25,15),(19,49),(40,15),(22,26),(22,21),(50,49),(38,52),(37,49),(50,35),(25,49),(40,49),(19,35),(37,21),(25,26),(28,26),(28,52),(37,35)],[(19,52,26,37,21,22)],[[]])
theorem b10_W : TabsP false b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_P : List Nat := [1,203,4,0,205,201,208,206,200,2,198,202,9,204,213,210,207,209,212,215,199,217,8,5,216,259,3,218,219,211,214,250,6,220,7,221,222,10]
noncomputable def b10_D8 : List StD := ([
([w0,w1,w2,w3,w4,w79],0x104203b5042072d2a3a041803b1c042904180453b041b01e19613a04201911c1a02d19613a041b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
noncomputable def b10_D7 : List StD := ([
([w0,w1,w2,w22,w3,w4,w79],0x1038201e2c023807348033f38051a071f30181f01c1a002970182b051a013e01b101e61026051a0010128),
([w0,w1,w2,w3,w4,w79,w83],0x100234902e3c031a02c1e0239032a1f072a1f0181f02a1c028102970182b051a01b1001026051a02d30281),
([w0,w1,w89,w2,w3,w4,w79],0x102e2f02c2f0239071d0182f02a1c0034034c2f002970182b051b4b01b4a03107196026019503196031960283d),
([w0,w1,w2,w3,w4,w79,w273],0x1002e44e02e3c01c1d02c1e02390071d0181f01c1d01b1402970182b051d01b4d01d101e1d026019502d1960283d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P 900 p.2 [])
def b10_D6 : List StD := []
theorem b10_I6 : LevelN false b10_T 6 b10_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C7x0 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I7 : LevelN false b10_T 7 b10_D7 := levelStep b10_B b10_W b10_I6 (chunks 16 b10_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C7x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_C8x0 : levelOK false b10_T b10_t 7 (b10_D7.map Prod.fst) ((b10_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b10_I8 : LevelN false b10_T 8 b10_D8 := levelStep b10_B b10_W b10_I7 (chunks 16 b10_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C8x0
  ))
theorem b10_L : LowN false b10_R b10_T 9 := lowSearch b10_B b10_I8 (by decide +kernel)
def b11_T : Nat := 0xffff8880e0000000ffff8880e0000000
def b11_R : List Nat := [0, 1, 2, 3, 4, 5]
def b11_E : List (Nat × Nat × Nat) := [(0,28,29),(1,28,30),(2,25,29),(3,21,29),(4,13,29),(5,7,39)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN false b11_R b11_T (0x8888888888888888,6,[2, 3, 4, 5]) := mkSlice (w:=3) b11_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b11_S1 : SliceN false b11_R b11_T (0xf000f000f000f000,6,[0, 1, 5, 4]) := mkSlice (w:=12) b11_B b7_B (lower_down b7_L) (by decide +kernel)
def b11_Z : List SliceD := [(0x8888888888888888,6,[2, 3, 4, 5]),(0xf000f000f000f000,6,[0, 1, 5, 4])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN false b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,b11_S1,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,2,3)]),(1,[(0,2,3)]),(0,[(1,2,3)])]
def b11_t : Tabs := (b11_C.map (mkCut false b11_Z),[(29,28),(39,45),(43,46),(39,46),(43,45),(30,28),(29,23),(39,35),(29,27),(43,35),(29,45),(39,23),(30,27),(30,23),(48,35),(48,23),(48,45),(48,27)],[(39,28,46,29,45,30)],[[]])
theorem b11_W : TabsP false b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_P : List Nat := [204,206,199,201,205,207,198,203,213,0,214,4,212,200,202,208,209,210,211,2,1,3,215,259,250]
noncomputable def b11_D8 : List StD := ([
([w0,w1,w2,w3,w4,w79],0x1028293802d102d602d202d502d1501a1801a301a301a1f01a701a401a401a1e01a73)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
noncomputable def b11_D7 : List StD := ([
([w0,w1,w2,w3,w93,w4,w79],0x1028290002e102e602e102e202e5022d2e0152602c1802c302c18013021f02c702c4071a2c042b01e2a073184),
([w0,w1,w2,w3,w4,w79,w274],0x1000282903913802f1601b160392380192501b250152601c393801918301d183013021f071a1c39380197401d7402b402a1e073184)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
noncomputable def b11_D6 : List StD := ([
([w275,w1,w2,w3,w4,w79],0x10282902f1601b160192501b250152601918301d183013021f01c01c02b402a1e01c18),
([w0,w276,w2,w3,w4,w79],0x10282902f1601b160192501b250152601c01c013021f0197401d7402b402a1e01c7),
([w0,w1,w277,w3,w4,w79],0x10282902f1601b160192501b250152601918301d183013021f0197401d7402b402a1e073184),
([w0,w1,w2,w278,w4,w79],0x10282902f1601b160192501b250152601918301d183013021f0197401d7402b402a1e073184)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P 900 p.2 [])
def b11_D5 : List StD := []
theorem b11_I5 : LevelN false b11_T 5 b11_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C6x0 : levelOK false b11_T b11_t 5 (b11_D5.map Prod.fst) ((b11_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN false b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 16 b11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C7x0 : levelOK false b11_T b11_t 6 (b11_D6.map Prod.fst) ((b11_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I7 : LevelN false b11_T 7 b11_D7 := levelStep b11_B b11_W b11_I6 (chunks 16 b11_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C7x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_C8x0 : levelOK false b11_T b11_t 7 (b11_D7.map Prod.fst) ((b11_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b11_I8 : LevelN false b11_T 8 b11_D8 := levelStep b11_B b11_W b11_I7 (chunks 16 b11_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C8x0
  ))
theorem b11_L : LowN false b11_R b11_T 9 := lowSearch b11_B b11_I8 (by decide +kernel)
def b12_T : Nat := 0xffeeffa0f0c00000ffeeffa0f0c00000
def b12_R : List Nat := [0, 1, 2, 3, 4, 5]
def b12_E : List (Nat × Nat × Nat) := [(0,36,37),(1,20,22),(2,18,22),(3,20,28),(4,6,22),(5,5,37)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
theorem b12_S0 : SliceN false b12_R b12_T (0x2222222222222222,6,[2, 3, 4, 5]) := mkSlice (w:=1) b12_B b7_B (lower_down b7_L) (by decide +kernel)
theorem b12_S1 : SliceN false b12_R b12_T (0x8888888888888888,5,[3, 2, 4, 5]) := mkSlice (w:=3) b12_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b12_S2 : SliceN false b12_R b12_T (0x5050505050505050,4,[1, 5, 3, 4]) := mkSlice (w:=4) b12_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b12_S3 : SliceN false b12_R b12_T (0xaa00aa00aa00aa,5,[1, 2, 4, 5]) := mkSlice (w:=1) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S4 : SliceN false b12_R b12_T (0x3030303030303030,4,[0, 4, 3, 5]) := mkSlice (w:=4) b12_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b12_S5 : SliceN false b12_R b12_T (0xcc00cc00cc00cc,5,[0, 2, 5, 4]) := mkSlice (w:=2) b12_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b12_S6 : SliceN false b12_R b12_T (0xff000000ff0000,4,[0, 2, 1, 5]) := mkSlice (w:=16) b12_B b1_B (lower_down b1_L) (by decide +kernel)
theorem b12_S7 : SliceN false b12_R b12_T (0xff00ff00000000,4,[1, 2, 0, 4]) := mkSlice (w:=32) b12_B b1_B (lower_down b1_L) (by decide +kernel)
def b12_Z : List SliceD := [(0x2222222222222222,6,[2, 3, 4, 5]),(0x8888888888888888,5,[3, 2, 4, 5]),(0x5050505050505050,4,[1, 5, 3, 4]),(0xaa00aa00aa00aa,5,[1, 2, 4, 5]),(0x3030303030303030,4,[0, 4, 3, 5]),(0xcc00cc00cc00cc,5,[0, 2, 5, 4]),(0xff000000ff0000,4,[0, 2, 1, 5]),(0xff00ff00000000,4,[1, 2, 0, 4])]
theorem b12_Y : ∀ s ∈ b12_Z, SliceN false b12_R b12_T s := by
  unfold b12_Z
  simp only [List.forall_mem_cons]
  exact ⟨b12_S0,b12_S1,b12_S2,b12_S3,b12_S4,b12_S5,b12_S6,b12_S7,by simp⟩
def b12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(2,[]),(7,[]),(1,[]),(6,[]),(4,[]),(0,[(0,0,2)]),(0,[(0,0,3)]),(5,[]),(0,[(1,1,3)]),(0,[(0,2,3)]),(5,[(0,0,2)]),(0,[(0,1,2)]),(0,[(0,2,3),(1,0,4)])]
def b12_t : Tabs := (b12_C.map (mkCut false b12_Z),[(22,21),(49,52),(37,38),(40,15),(40,35),(22,52),(22,27),(40,38),(50,38),(37,35),(22,15),(40,52),(28,52),(22,38),(37,21),(37,52),(49,35),(40,27),(50,52),(28,21),(28,27),(49,21),(37,15),(49,27),(28,15),(50,35),(50,27)],[(22,35,27,37,15,49),(28,35,27,37,21,40),(49,38,52,37,35,50),(37,27,35,22,15,40),(28,38,21,40,15,22),(40,21,35,28,15,37)],[[]])
theorem b12_W : TabsP false b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_P : List Nat := [204,201,207,208,198,200,5,259,2,213,203,220,3,202,199,0,209,1,205,210,216,211,252,212,206,218,215,217,222,214,9,253,4,251,10,221,223,6,7,12,250,11,219,8,13,14,224,254,255]
noncomputable def b12_D8 : List StD := ([
([w0,w1,w2,w3,w4,w79],0x102e381802c2a21804292a180213180391318012b2a180281b02850281e18028502821802860281f0281f0285)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D7 : List StD := ([
([w82,w1,w2,w3,w4,w79],0x102e4a3b02c2a21d04292a18022f1303913192f012b192a0281b02850281e180285001a193e4a01e2a591801f1319028618),
([w0,w2,w3,w34,w4,w79],0x102e3874804950493e1802a1e02a4180021d12f039132f703492d02a2b0282180286028602860281f),
([w0,w1,w2,w3,w37,w4,w79],0x102e380192f5b039194a02c2a042900211903912f002a01b203e54e02d284902b2a02d3a02619041a01f190192a3c011f056),
([w0,w1,w6,w2,w3,w4,w79],0x10382f02c1c0292f022f039702b2f0381d59002959001b203e54f01e2f032d02d4f022f01a4f03c64f01f34f01a2819056),
([w0,w1,w2,w3,w4,w279,w79],0x102196802e38002c1c02b704290211900397012b01b1c0192804e501e703a2d02619019618041a03c7011f056),
([w0,w1,w89,w2,w3,w4,w79],0x102e3b02c4c0429021d03912f012b002e75902c2f001b203e55c01e2f03a2d01b5c022f041a03c65c011f01f2819056),
([w0,w1,w2,w3,w4,w79,w273],0x10019691802e380192a02c1c04290021d03931902b1d0192801b1c03e54e01e1d032d019618021d041a03c1d01f19056),
([w0,w1,w2,w3,w4,w12,w79],0x101c71803847002c1c002a02130732f0732f012901b1c03f28703f73d02a3f1803a2d0261801a2a041a03c2a011f056),
([w0,w1,w2,w3,w4,w79,w280],0x10044802e3b002a0429012f021d03913012b01b4b01b1c03d54b01e2a03a2d02a1d18021d041a01e2a011f056),
([w0,w1,w2,w3,w93,w4,w79],0x102e380002c1c042902c48021304312f04a11918012b01b1c03d55a01b5a01e4803a2d024a041a01a5a03c65a011f056),
([w0,w1,w2,w3,w4,w79,w274],0x10002e38073c2a02c4c0297072f1805b1d0397012b072801b3b03e701e703a2d07191803b1d01a4d03c7011f056)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D6 : List StD := ([
([w82,w281,w2,w3,w4,w79],0x102e3b02c580429021303913012b02803d4a01e5803a2d004d4a01e658019130),
([w1,w2,w3,w282,w4,w79],0x102e3b04b041a01c1d04480021d03913011f011e1901b1c03d54b0655801e2a03a2d),
([w82,w2,w3,w34,w4,w79],0x102e3b01b4903e51802a1e041e180021d03913032d012b001a4d0654901e2a01f13),
([w82,w1,w2,w3,w4,w12,w79],0x1021803b002c004020130430101b052803d051803a001a01a04801f06),
([w0,w2,w34,w4,w12,w79],0x101c1e1803847001b1c03f2870293f021302b70732f03290261801a1e041a056011f),
([w0,w2,w3,w283,w4,w79],0x10383e4801b3b001c1e3f0293f03f285d0213073e02d13012b0261801a490564901e3f011f),
([w284,w1,w2,w3,w4,w79],0x102e3802c1c0429021190397012b01b1c03d701e703a2d02619041a03c7011f056),
([w285,w1,w2,w3,w4,w79],0x102e3802c1c0429021d03913012b01b1c03d54e01e1d03a2d021d041a03c1d01f19056),
([w0,w1,w2,w3,w286,w79],0x102e3802c1c0429021d03931902b1d01b1c03d54e01e1d032d021d041a03c1d01f19056),
([w0,w1,w2,w3,w4,w287,w79],0x1002e01d02c02c04011c01190430101b01b03d051803a01c1801a0403c0105),
([w288,w1,w2,w3,w4,w79],0x102e3b02c1c0429021d03913012b01b1c03d54b01e2a03a2d04b041a04b011f0619),
([w0,w1,w3,w4,w289,w79],0x1021302e38019302c1c012b042901b1c03a1903d55e01e48026190119041a03c65e056),
([w275,w1,w2,w3,w4,w79],0x102e3802c4c0429021d0397012b01b203d701e703a2d03b1d01a4d03c7011f056),
([w0,w1,w277,w3,w4,w79],0x102e3802c4c029705b1d0397012b01b203e701e703a2d021d01a4d03c7011f056)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D5 : List StD := ([
([w82,w2,w34,w4,w12,w79],0x1021803b001b05280290202b04303001a01a0601f),
([w82,w2,w3,w283,w4,w79],0x103b01b005f02905d0201302d01001a051801e01f),
([w82,w1,w2,w3,w4,w287],0x103b02c04020430101b03d051803a01a03801c01f01c),
([w0,w2,w34,w4,w287,w79],0x1002e01d01b01b029011c02b0430301c1801a040501)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
noncomputable def b12_D4 : List StD := ([
([w82,w2,w34,w4,w287],0x103b01b029020430301a03801c01f),
([w2,w3,w290,w4,w79],0x103b01b01a04c02901e0201301f01)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P 900 p.2 [])
def b12_D3 : List StD := []
theorem b12_I3 : LevelN false b12_T 3 b12_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C4x0 : levelOK false b12_T b12_t 3 (b12_D3.map Prod.fst) ((b12_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I4 : LevelN false b12_T 4 b12_D4 := levelStep b12_B b12_W b12_I3 (chunks 16 b12_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C4x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C5x0 : levelOK false b12_T b12_t 4 (b12_D4.map Prod.fst) ((b12_D5.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I5 : LevelN false b12_T 5 b12_D5 := levelStep b12_B b12_W b12_I4 (chunks 16 b12_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C5x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C6x0 : levelOK false b12_T b12_t 5 (b12_D5.map Prod.fst) ((b12_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN false b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 16 b12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C7x0 : levelOK false b12_T b12_t 6 (b12_D6.map Prod.fst) ((b12_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I7 : LevelN false b12_T 7 b12_D7 := levelStep b12_B b12_W b12_I6 (chunks 16 b12_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C7x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_C8x0 : levelOK false b12_T b12_t 7 (b12_D7.map Prod.fst) ((b12_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b12_I8 : LevelN false b12_T 8 b12_D8 := levelStep b12_B b12_W b12_I7 (chunks 16 b12_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C8x0
  ))
theorem b12_L : LowN false b12_R b12_T 9 := lowSearch b12_B b12_I8 (by decide +kernel)
def b13_T : Nat := 0xffa0c080ffa0c080ffa0c080ffa0c080
def b13_R : List Nat := [0, 1, 2, 3, 4]
def b13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,5,21)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
def b13_Z : List SliceD := []
theorem b13_Y : ∀ s ∈ b13_Z, SliceN false b13_R b13_T s := by
  intro s h; cases h
def b13_C : List (Nat × List (Nat × Nat × Nat)) := []
def b13_t : Tabs := (b13_C.map (mkCut false b13_Z),[(14,13),(14,11),(24,19),(7,22),(21,19),(24,11),(7,11),(7,19),(14,22)],[],[[]])
theorem b13_W : TabsP false b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_P : List Nat := [200,198,199,201,202,203,204,205,206]
noncomputable def b13_D4 : List StD := ([
([w0,w1,w2,w3,w4],0x10190180706010504010302)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P 900 p.2 [])
def b13_D3 : List StD := []
theorem b13_I3 : LevelN false b13_T 3 b13_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_C4x0 : levelOK false b13_T b13_t 3 (b13_D3.map Prod.fst) ((b13_D4.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN false b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 16 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
theorem b13_L : LowN false b13_R b13_T 5 := lowSearch b13_B b13_I4 (by decide +kernel)
def b14_T : Nat := 0xffa8c000ffa8c000ffa8c000ffa8c000
def b14_R : List Nat := [0, 1, 2, 3, 4]
def b14_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,10,14),(3,6,14),(4,3,19)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xaaaaaaaa,6,[1, 2, 3, 4]) := mkSlice (w:=1) b14_B b7_B b7_L (by decide +kernel)
def b14_Z : List SliceD := [(0xaaaaaaaa,6,[1, 2, 3, 4])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],[[]])
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_P : List Nat := [0]
noncomputable def b14_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P 900 p.2 [])
def b14_D5 : List StD := []
theorem b14_I5 : LevelN true b14_T 5 b14_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b14_C6x0 : levelOK true b14_T b14_t 5 (b14_D5.map Prod.fst) ((b14_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b14_I6 : LevelN true b14_T 6 b14_D6 := levelStep b14_B b14_W b14_I5 (chunks 16 b14_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C6x0
  ))
theorem b14_L : LowN true b14_R b14_T 7 := lowSearch b14_B b14_I6 (by decide +kernel)
def b15_T : Nat := 0xfefefe80fefefe80fefefe80fefefe80
def b15_R : List Nat := [0, 1, 2, 3, 4]
def b15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,1,17)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0xff00ff,6,[0, 1, 2, 4]) := mkSlice (w:=0) b15_B b7_B b7_L (by decide +kernel)
def b15_Z : List SliceD := [(0xff00ff,6,[0, 1, 2, 4])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],[[]])
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_P : List Nat := [0]
noncomputable def b15_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P 900 p.2 [])
def b15_D5 : List StD := []
theorem b15_I5 : LevelN true b15_T 5 b15_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b15_C6x0 : levelOK true b15_T b15_t 5 (b15_D5.map Prod.fst) ((b15_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b15_I6 : LevelN true b15_T 6 b15_D6 := levelStep b15_B b15_W b15_I5 (chunks 16 b15_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C6x0
  ))
theorem b15_L : LowN true b15_R b15_T 7 := lowSearch b15_B b15_I6 (by decide +kernel)
def b16_T : Nat := 0xfffce000fffce000fffce000fffce000
def b16_R : List Nat := [0, 1, 2, 3, 4]
def b16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,2,18)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN true b16_R b16_T (0x55555555,6,[1, 2, 3, 4]) := mkSlice (w:=0) b16_B b7_B b7_L (by decide +kernel)
def b16_Z : List SliceD := [(0x55555555,6,[1, 2, 3, 4])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN true b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b16_t : Tabs := (b16_C.map (mkCut true b16_Z),[],[],[[]])
theorem b16_W : TabsP true b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_P : List Nat := [0]
noncomputable def b16_D6 : List StD := ([
([w0,w1,w2,w3,w4],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P 900 p.2 [])
def b16_D5 : List StD := []
theorem b16_I5 : LevelN true b16_T 5 b16_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b16_C6x0 : levelOK true b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b16_I6 : LevelN true b16_T 6 b16_D6 := levelStep b16_B b16_W b16_I5 (chunks 16 b16_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C6x0
  ))
theorem b16_L : LowN true b16_R b16_T 7 := lowSearch b16_B b16_I6 (by decide +kernel)
def b17_T : Nat := 0xfaa8eaa8f8a8c888faa8c888a8a88888
def b17_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,38,46),(4,5,21),(5,14,46),(6,14,78)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN false b17_R b17_T (0x33333333333333333333333333333333,10,[6, 5, 3, 4, 2, 0]) := mkSlice (w:=0) b17_B b8_B (lower_down b8_L) (by decide +kernel)
theorem b17_S1 : SliceN false b17_R b17_T (0xff00ff00ff00ff00ff00ff00ff00ff00,9,[6, 4, 5, 1, 2, 0]) := mkSlice (w:=8) b17_B b10_B b10_L (by decide +kernel)
theorem b17_S2 : SliceN false b17_R b17_T (0xffff0000ffff0000ffff0000ffff,9,[2, 3, 5, 6, 0, 1]) := mkSlice (w:=0) b17_B b11_B b11_L (by decide +kernel)
theorem b17_S3 : SliceN false b17_R b17_T (0xffffffffffffffff0000000000000000,9,[5, 4, 3, 1, 2, 0]) := mkSlice (w:=64) b17_B b12_B b12_L (by decide +kernel)
theorem b17_S4 : SliceN false b17_R b17_T (0x22222222222222222222222222222222,5,[3, 6, 5, 2, 4]) := mkSlice (w:=1) b17_B b13_B b13_L (by decide +kernel)
theorem b17_S5 : SliceN false b17_R b17_T (0x30303030303030303030303030303030,7,[3, 5, 6, 0, 4]) := mkSlice (w:=4) b17_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b17_S6 : SliceN false b17_R b17_T (0x33330000333300003333000033330000,7,[6, 5, 3, 0, 2]) := mkSlice (w:=16) b17_B b4_B (lower_down b4_L) (by decide +kernel)
theorem b17_S7 : SliceN false b17_R b17_T (0x33333333000000003333333300000000,7,[6, 4, 2, 3, 0]) := mkSlice (w:=32) b17_B b2_B (lower_down b2_L) (by decide +kernel)
theorem b17_S8 : SliceN false b17_R b17_T (0xf000f000f000f000f000f000f000f000,7,[0, 5, 6, 1, 4]) := mkSlice (w:=12) b17_B b15_B (lower_down b15_L) (by decide +kernel)
theorem b17_S9 : SliceN false b17_R b17_T (0xf0f00000f0f00000f0f00000f0f0,7,[3, 5, 6, 0, 1]) := mkSlice (w:=4) b17_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b17_S10 : SliceN false b17_R b17_T (0xff000000ff000000ff000000ff00,7,[2, 5, 6, 0, 1]) := mkSlice (w:=8) b17_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b17_S11 : SliceN false b17_R b17_T (0xff00ff0000000000ff00ff00,5,[4, 6, 2, 1, 0]) := mkSlice (w:=8) b17_B b13_B b13_L (by decide +kernel)
theorem b17_S12 : SliceN false b17_R b17_T (0xffff000000000000ffff00000000,7,[6, 2, 3, 1, 0]) := mkSlice (w:=32) b17_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b17_S13 : SliceN false b17_R b17_T (0xffff000000000000,5,[1, 2, 3, 0]) := mkSlice (w:=48) b17_B b6_B (lower_down b6_L) (by decide +kernel)
theorem b17_S14 : SliceN false b17_R b17_T (0xffff0000ffff0000000000000000,7,[5, 2, 3, 1, 0]) := mkSlice (w:=64) b17_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b17_S15 : SliceN false b17_R b17_T (0xffffffff0000000000000000,5,[3, 4, 2, 0, 1]) := mkSlice (w:=64) b17_B b13_B b13_L (by decide +kernel)
theorem b17_S16 : SliceN false b17_R b17_T (0xffffffff000000000000000000000000,7,[4, 1, 2, 3, 0]) := mkSlice (w:=96) b17_B b16_B (lower_down b16_L) (by decide +kernel)
def b17_Z : List SliceD := [(0x33333333333333333333333333333333,10,[6, 5, 3, 4, 2, 0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[6, 4, 5, 1, 2, 0]),(0xffff0000ffff0000ffff0000ffff,9,[2, 3, 5, 6, 0, 1]),(0xffffffffffffffff0000000000000000,9,[5, 4, 3, 1, 2, 0]),(0x22222222222222222222222222222222,5,[3, 6, 5, 2, 4]),(0x30303030303030303030303030303030,7,[3, 5, 6, 0, 4]),(0x33330000333300003333000033330000,7,[6, 5, 3, 0, 2]),(0x33333333000000003333333300000000,7,[6, 4, 2, 3, 0]),(0xf000f000f000f000f000f000f000f000,7,[0, 5, 6, 1, 4]),(0xf0f00000f0f00000f0f00000f0f0,7,[3, 5, 6, 0, 1]),(0xff000000ff000000ff000000ff00,7,[2, 5, 6, 0, 1]),(0xff00ff0000000000ff00ff00,5,[4, 6, 2, 1, 0]),(0xffff000000000000ffff00000000,7,[6, 2, 3, 1, 0]),(0xffff000000000000,5,[1, 2, 3, 0]),(0xffff0000ffff0000000000000000,7,[5, 2, 3, 1, 0]),(0xffffffff0000000000000000,5,[3, 4, 2, 0, 1]),(0xffffffff000000000000000000000000,7,[4, 1, 2, 3, 0])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN false b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,b17_S1,b17_S2,b17_S3,b17_S4,b17_S5,b17_S6,b17_S7,b17_S8,b17_S9,b17_S10,b17_S11,b17_S12,b17_S13,b17_S14,b17_S15,b17_S16,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,4,5)]),(8,[]),(6,[]),(9,[]),(7,[]),(3,[(0,4,5)]),(5,[]),(3,[(1,4,5)]),(0,[(0,2,5)]),(10,[]),(3,[(0,2,5)]),(12,[]),(13,[]),(14,[]),(0,[(0,1,5)]),(1,[(0,2,5)]),(16,[]),(3,[(0,0,5)]),(1,[(1,2,5)]),(0,[(0,0,5)]),(1,[(0,0,5)]),(0,[(0,2,4)]),(3,[(0,2,4)]),(0,[(0,1,4)]),(0,[(0,0,4)]),(0,[(0,1,2)]),(0,[(0,0,2)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(0,[(0,4,5),(0,2,6)]),(6,[(0,3,4)]),(9,[(0,0,3)]),(3,[(0,4,5),(0,2,6)]),(0,[(0,4,5),(1,2,6)]),(3,[(0,4,5),(1,2,6)]),(9,[(1,0,3)]),(14,[(0,1,4)]),(0,[(0,4,5),(0,1,6)]),(7,[(0,2,4)]),(11,[]),(15,[]),(5,[(0,1,3)]),(9,[(0,1,3)]),(8,[(0,0,1)]),(16,[(0,2,4)]),(0,[(0,4,5),(0,0,6)]),(5,[(0,2,3)]),(8,[(0,0,2)]),(0,[(0,4,5),(0,2,5)]),(6,[(0,2,3)]),(7,[(0,3,4)]),(0,[(0,4,5),(0,1,5)]),(3,[(0,4,5),(0,0,5)]),(0,[(0,4,5),(0,0,5)]),(0,[(0,4,5),(0,2,4)]),(3,[(0,4,5),(0,2,4)]),(0,[(0,4,5),(0,1,2)]),(0,[(0,4,5),(0,0,2)]),(0,[(0,4,5),(0,0,1)]),(4,[]),(3,[(1,4,5),(0,0,5)]),(5,[(1,1,3)]),(8,[(1,0,1)]),(7,[(1,2,4)]),(16,[(1,2,4)]),(6,[(1,3,4)]),(3,[(1,4,5),(0,2,6)]),(3,[(1,4,5),(0,0,6)]),(5,[(0,1,2)]),(8,[(0,1,2)]),(0,[(0,2,5),(0,4,6)]),(14,[(0,2,4)]),(0,[(0,2,5),(0,1,6)]),(10,[(0,1,3)]),(16,[(0,3,4)]),(0,[(0,2,5),(0,0,6)]),(0,[(0,2,5),(0,1,5)]),(3,[(0,2,5),(0,0,5)]),(0,[(0,2,5),(0,0,5)]),(0,[(0,2,5),(0,2,4)]),(3,[(0,2,5),(0,2,4)]),(0,[(0,2,5),(0,1,4)]),(0,[(0,2,5),(0,0,4)]),(0,[(0,2,5),(0,0,1)]),(6,[(0,1,3)]),(6,[(0,2,4)]),(8,[(1,0,4)]),(6,[(0,1,4)]),(6,[(0,1,2)]),(9,[(0,2,3)]),(0,[(0,1,5),(0,4,6)]),(3,[(0,0,5),(1,4,6)]),(0,[(0,1,5),(0,2,6)]),(0,[(0,1,5),(0,0,6)]),(0,[(0,1,5),(0,0,5)]),(0,[(0,1,5),(0,2,4)]),(3,[(0,0,5),(0,2,4)]),(0,[(0,1,5),(0,1,4)]),(0,[(0,1,5),(0,0,4)]),(0,[(0,1,5),(0,1,2)]),(0,[(0,1,5),(0,0,2)]),(7,[(0,2,3)]),(16,[(0,2,3)]),(0,[(0,0,5),(0,2,4)]),(0,[(0,0,5),(0,1,4)]),(0,[(0,0,5),(0,0,4)]),(0,[(0,0,5),(0,1,2)]),(0,[(0,0,5),(0,0,2)]),(0,[(0,2,4),(0,1,6)]),(9,[(0,0,1)]),(0,[(0,2,4),(0,0,6)]),(0,[(0,2,4),(0,1,2)]),(8,[(1,1,4)]),(0,[(0,2,4),(0,0,1)]),(0,[(0,1,4),(0,5,6)]),(0,[(0,1,4),(1,5,6)]),(9,[(1,1,3)]),(0,[(0,1,4),(0,2,6)]),(0,[(0,1,4),(0,0,6)]),(0,[(0,1,4),(0,1,2)]),(0,[(0,1,4),(0,0,2)]),(0,[(0,0,4),(1,5,6)]),(8,[(1,0,2)]),(9,[(1,2,3)]),(0,[(0,0,4),(0,1,2)]),(0,[(0,0,4),(0,0,2)]),(0,[(0,0,4),(0,0,1)]),(0,[(0,1,2),(0,5,6)]),(0,[(0,1,2),(1,5,6)]),(10,[(1,1,3)]),(7,[(1,3,4)]),(16,[(1,3,4)]),(0,[(0,1,2),(0,4,6)]),(0,[(0,1,2),(0,0,6)]),(0,[(0,1,2),(0,0,2)]),(0,[(0,1,2),(0,0,1)]),(0,[(0,0,2),(1,5,6)]),(3,[(1,2,5)]),(1,[(1,0,5)]),(10,[(1,2,3)]),(0,[(0,0,2),(0,0,1)]),(0,[(0,4,5),(0,2,6),(0,1,7)]),(6,[(0,3,4),(1,2,5)]),(0,[(0,4,5),(1,2,6),(0,1,6)]),(7,[(0,2,4),(1,3,5)]),(16,[(0,2,4),(1,3,5)]),(0,[(0,4,5),(1,2,6),(0,0,6)]),(0,[(0,4,5),(0,1,6),(1,2,7)]),(0,[(0,4,5),(0,1,6),(0,1,2)]),(0,[(0,4,5),(0,2,5),(0,2,4)]),(0,[(0,4,5),(0,2,4),(0,1,2)]),(0,[(0,4,5),(0,1,2),(1,6,7)]),(0,[(0,4,5),(0,0,2),(1,6,7)]),(3,[(1,4,5),(0,0,5),(0,2,6)]),(16,[(1,2,4),(0,3,5)]),(9,[(0,1,2)]),(0,[(0,2,5),(0,1,6),(1,4,7)]),(0,[(0,2,5),(0,1,6),(0,2,4)]),(0,[(0,2,5),(0,1,6),(0,1,4)]),(0,[(0,2,5),(0,1,4),(1,6,7)]),(0,[(0,2,5),(0,0,4),(1,6,7)]),(3,[(0,2,5),(1,4,6)]),(3,[(0,0,5),(1,4,6),(0,2,7)]),(16,[(1,0,4)]),(3,[(0,0,5),(1,1,6)]),(0,[(0,1,5),(0,0,6),(0,1,2)]),(1,[(0,2,5),(1,2,5)]),(0,[(0,1,5),(0,2,4),(0,1,7)]),(0,[(0,1,5),(0,2,4),(0,1,2)]),(6,[(0,2,4),(0,1,2)]),(0,[(0,1,5),(0,0,4),(1,6,7)]),(0,[(0,1,5),(0,1,2),(0,0,2)]),(0,[(0,1,5),(0,0,2),(1,6,7)]),(0,[(0,0,5),(0,1,4),(1,6,7)]),(0,[(0,0,5),(0,1,2),(1,6,7)]),(1,[(0,0,5),(1,2,6)]),(0,[(0,2,4),(0,1,2),(0,0,1)]),(0,[(0,1,4),(1,5,6),(0,2,7)]),(0,[(0,1,4),(0,0,6),(0,1,2)]),(0,[(0,1,4),(0,1,2),(0,0,2)]),(0,[(0,1,4),(0,0,2),(1,6,7)]),(16,[(1,2,3)]),(0,[(0,0,4),(1,5,6),(0,2,7)]),(0,[(0,0,4),(1,5,6),(0,1,7)]),(8,[(1,1,2)]),(0,[(0,0,4),(0,1,2),(1,6,7)]),(0,[(0,1,2),(1,5,6),(0,4,7)]),(0,[(0,1,2),(0,0,2),(0,0,1)]),(0,[(0,0,2),(1,5,6),(0,4,7)]),(3,[(1,2,5),(0,4,6)]),(0,[(0,0,2),(1,5,6),(0,1,7)]),(1,[(1,0,5),(0,0,2)]),(0,[(0,4,5),(0,2,4),(0,1,2),(1,6,8)]),(8,[(1,1,2),(0,1,2)])]
def b17_t : Tabs := (b17_C.map (mkCut false b17_Z),[(3,45),(3,30),(92,89),(46,118),(57,113),(60,45),(3,118),(46,30),(57,89),(78,30),(101,45),(3,89),(21,89),(46,122),(57,45),(21,113),(105,77),(105,45),(21,45),(78,118),(101,77),(78,122),(101,113),(21,77),(46,45),(3,122),(78,77),(105,113),(105,89),(21,30),(60,122),(3,113),(21,118),(101,108),(92,77),(46,108),(60,108),(57,122),(105,108),(60,118),(92,118),(92,122),(60,30),(92,30)],[(3,108,30,105,45,46),(21,122,30,3,89,46),(3,108,118,101,45,46),(57,118,122,3,113,46),(46,89,45,3,122,92),(57,77,89,105,45,21),(46,113,45,3,118,57),(78,45,77,3,30,101),(57,30,122,3,89,46)],[[]])
theorem b17_W : TabsP false b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_P : List Nat := [198,216,201,16,207,199,208,209,210,204,205,259,217,206,202,5,10,221,203,212,215,211,218,63,222,250,213,200,43,8,6,214,219,7,227,45,251,20,223,254,255,15,47,228,252,66,44,89,237,92,13,105,50,2,19,72,226,73,34,3,53,1,126,11,46,32,220,42,116,22,91,54,24,224,256,90,51,9,238,253,88,234,0,21,106,240,257,225,14,229,77,231,41,49,235,232,230,68,33,119,241,239,35,76,79,26,122,17,29,97,125,132,137,140,135,48,71,65,120,78,18,113,173,67,141,233,12,23,31,27,236,4,30,37,148,28,25,146,127,258,52,55,57,60,61,62,39,93,70,142,58,74,80,82,83,85,86,87,99,101,103,107,108,109,111,112,114,115,118,121,123,124,129,130,136,138,139,144,153,191,133,40,94,96,98,102,104,110,128,131,145,38,152,154,161,162,170,172,185,195,147,150,151,155,156,160,163,164,169,171,174,95,176,177,178,181,184,188,189,134,75,117,196,197,175,180,182,183,186,187,190,192,143,149,158,167,194,69,36,157,159,165,166,168,179,193,56,59,64,81,84,100]
noncomputable def b17_D11 : List StD := ([
([w0,w1,w2,w3,w4,w79,w272],0x101e577c1c057c26e021b6e1c0377e1c01d7e2f1c037e6e20192d7c1c03b481c02e2c6e1c01931f7e1c01ab1801ab101ab1801ab101ab101a577c1c01a1b1e1c062b6e1c0631f7e1c063c1c01ab1)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
noncomputable def b17_D10 : List StD := ([
([w21,w0,w1,w2,w3,w4,w79,w272],0x101e5719e1c0519e24a021b4a1c03719e1c01d2f281c023284a02e2d19e1c04849281c02e2c4a031f282e1c028c18028c1028c18028c1028c101a5719e1c01a1b1e1c062b4a1c0631f281c063c28028c102d7c19e1c0483e1c02c6e3f4a1c037e281c00128c0),
([w0,w1,w2,w22,w3,w4,w79,w272],0x101e571881c04a2a04a202830281d02830291c0291c0296e029281c029190291902918b02919002918029102918029102911ab029101a571881c01a1b1e1c04a202830063c290291),
([w25,w0,w1,w2,w3,w4,w79,w272],0x101e571b91c02a51b96b021b6b1c07e307e1d07e30192d1b91c03b48281c02e2c286b07e191c01ff1801ff101ff1801ff101ff101a571b91c01a1b1e1c062b6b1c07e063c281c01ff1077c1b91c02f3e1c026e3f6b1c0019281c011ff0),
([w0,w1,w2,w3,w4,w291,w79,w272],0x101e5a5403f51c03f1b1c06e2a06e200376b401d2f6b1c03f31c06e20192d4a403b484a1c03f2e1c06e20194a1f1c03f1803f103f3906e183f03f103f101a5741dc01a1b1e5a1c006e0631f6b1c063c4a1c03f1),
([w82,w0,w1,w2,w3,w4,w79,w272],0x101b74e51ac02a55a4e021b5a0376f1c01d6f1c0236f5a0192d4e1c03b1b3e1c02e2c5a1c01931f6f1c01f91801f9101f91801f9101f9101a574e1c01a3e1c062b5a1c0631f6f1c063c1c01f910577c4e1c0025a3f1c031f7e6f1c03b291c013e1f90),
([w0,w1,w2,w3,w4,w79,w83,w272],0x103e54e03e1e005a2a03e6e03e2f04e703e1d1c03e2f05a204e2d03e491c03e1e05a201931f18e1c03e1803e19a03e103e1803e103e104e5001a3e1c05a204f31f18e1c01a3c1c03e1),
([w292,w0,w1,w2,w3,w4,w79,w272],0x107c507c5021b407c31c01d2f1991c0231991dc07c191c03b4841c02e2c41dc01931f1991c02881802881028818028810288107c01a1b1e41c062b41dc0631f1991c063c1c02881001e43e1c02a46e3f01f7e41991c0192941c0182880),
([w0,w1,w5,w2,w3,w4,w79,w272],0x101e571da1c02a51da4a021b4a1c07e1f07e2f1c07e1b8028190281902818b07e02871c0281e1c0286e000299180299102991802991029910299101a571da1c01a1b1e1c062b4a1c07e61c02861c02861c039296299),
([w0,w1,w2,w3,w4,w279,w79,w272],0x101e5a540292d1c029481c06e2a06e2002830281d0291b82806e20291902919006e02919029180291029106e18290291029101a5741dc01a1b1e5a1c02961c06e202830292e0291),
([w0,w1,w89,w2,w3,w4,w79,w272],0x101e3e54e02a54a4e024a1e3e037281c01d281c023284a0192d291c03b2902c494a019291f2802d4e1c0024a3f1c01d281c0028a18028a1028a18028a1028a1028a101a574e1c01a1e3e1c062b4a1c0631f281c063c291c01a1c03929628a),
([w0,w1,w2,w3,w4,w79,w273,w272],0x10294e1c03e1b004a2a0296e03e1b0283029281c03e2f02830293b003b290292e0293b0291802910291029180291029104e502961c03e1b04a202830292e0291),
([w0,w1,w293,w2,w3,w4,w79,w272],0x107c1b1c07c2d021b407c31c01d2f281c023284a07c03b48291c02e2c4a019291f28004843e1c02a4a3f4032841c0029818029810298180298102981029819a07c61c01a1b1e41c062b4a40631f281c06192e291c01a41c039296298),
([w0,w1,w2,w91,w3,w4,w79,w272],0x10574e2f1c02a56b4e026b3e1c07e71c07e07e1d074e1c0026b3f1c00192d281c03b281c02e2c286b07e191c049281c01dd1801dd101dd1801dd101dd101dd101a574e1c01a2f3e1c062b6b1c07e1d04f1c063c281c0393e61dd),
([w0,w1,w2,w294,w3,w4,w79,w272],0x107c1b1c07c7021b407e07e2f1c07e3001e43e1c02a6b3f4007c191c03b48281c02e2c286b07e1f0192841c028d18028d1028d18028d1028d18028d107c61c01a1b1e41c062b6b407e304f41c063c281c03928d),
([w0,w1,w2,w3,w4,w79,w274,w272],0x103f54e03e1b006e3f006e04e703f1d1c03e1d1c06e204e2d03f491c03e1e06e20194a1f1c03f1803f103f106e183f03f103f104e503f61c03e1b06e20631f6b1c063c4a1c03f1),
([w0,w1,w2,w3,w4,w295,w79,w272],0x107c0007c504e1b04e6e07c31c04e1d1c04e31c02318a5a07c191c04e1e04e191c02e2c5a401931f18a1c0289180289102894e028918028910289107c504e1b04e61c062b5a40631f18a1c063c1c0393e6289)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
noncomputable def b17_D9 : List StD := ([
([w296,w21,w0,w1,w2,w3,w4,w79,w272],0x101e5702a5021b03701d2f02302e2d0494802e2c02831f0181cb011cb0181cb011cb011cb01a5701a1b1e062b0631f0280391cb02d3a0483a02c3a0280011cb0073a02f3a024a7b000128c1cb00),
([w296,w0,w1,w2,w3,w4,w79,w272],0x101e3a5702a53df1cf021b3a02830281d028302819028190282e0281901cb1801cb101cb1801cb101cb101a574d3df01a1b1e4d5d062b1cf4d02830282e01cb1073a7c402f3a3e1c023a6e3f0001cb10),
([w21,w0,w1,w2,w297,w4,w79,w272],0x101e3a5702a53882ab021b3a02830281d02830282e028490282e02831f028e18028e1028e18028e1028e101a1a85701a1b1e1a858062b2ab1a80283028028e102d3a3881c0483a1c02c3a6b1c000128e0),
([w21,w0,w1,w2,w3,w4,w298,w79,w272],0x101e57053a01b3a02a5021b003701d2f033a02302e2d0494802e4a02e2c04a1f3a0187b017b017b0187b017b017b01a5701a1b1e04a062b0631f04a0397b02d42ee0483a004a03a31c0017b0),
([w299,w21,w0,w1,w2,w3,w4,w79,w272],0x101e5702a5021b03701d3a02302e2d0494802e2c03a31f0181bd011bd0181bd011bd011bd01a5701a1b1e062b0631f063c0391bd02d3a04818c02c3a03a31c0011bd002d3a0027b4a03a32800128c1bd00),
([w299,w0,w1,w2,w3,w4,w79,w272],0x101e18c3d02a51895f021b18c1890373a01d5b3d1c0235b1890192d3a03b484c3d02e2c1890194c1f5b01bd1801bd101bd1801bd101bd101a575f4d01a1b1e18c3d062b4d189064d31f063c1bd4c01bd102d7c3d45f0023a6e3f037e3d1c001bd10),
([w21,w0,w1,w2,w3,w4,w79,w95,w272],0x1018c51ec018c51ec002a5018c4a022f18c03701d3a01d2f02302e2d0493a0494802e2c03a31f01818c0118c0118c01818c0118c0118c01a5701a2918c01a58062b0631f063c03918c02d44e004818c02c5a403a31c00118c0),
([w300,w21,w0,w1,w2,w3,w4,w79,w272],0x101e52d02a5021b033a01d2f02302e2d0494802e2c03a31f0181be011be0181be011be011be01a52d01a1b1e062b0631f063c0391be019e0483a02c42ee03a31c0011be000483a02a7b4a03a3280019a28c1be00),
([w300,w0,w1,w2,w3,w4,w79,w272],0x1019e5019e5042019e4042f042019e2d041e042c0196d1f19d01be1801be101be1801be101be1019e5041b042b064d31f063c1be6d01be100448042a047e001be19a0),
([w21,w25,w0,w1,w2,w3,w4,w79,w272],0x101e5702a5021b03701d2f02302e2d0494802e2c02831c01829d0129d01829d0129d0129d01a5701a1b1e062b02802803929d071a802f58027b4a003c280129d002d1b94d0484d19802c1cf7d02830011ff29d0028),
([w21,w0,w1,w2,w3,w4,w291,w79,w272],0x101e57051a801b1a802a5021b003701d2f035802302e2d0494802e4a02e2c04a1f580187b017b0397b0187b017b017b01a5701a1b1e004a0631f04a0397b02d41dc0485a4d002c7b01a86b30017b0),
([w21,w82,w0,w1,w2,w3,w4,w79,w272],0x101b753ef02a5021b03701d5802302e2d0491b5902e2c0581f301829e0129e01829e0129e0129e01a5701a58062b0631f063c03929e0571a80027b4a05831f058292e0129e002d1ac40581b3e02c189405836f0011f929e00293e3d3a1c),
([w21,w0,w1,w2,w3,w4,w79,w83,w272],0x1018c51ec01e18c002a5018c4a027903701d3a01d2f02302e2d0493a0494802e2c0581f301818c019a18c0118c01818c0118c0118c01a57001a5801a2b04f31f01a3c03918c02d1ec004818c02c5a401a818e300118c0),
([w21,w292,w0,w1,w2,w3,w4,w79,w272],0x101e519e02a5021b031a801d2f02302e1a80494802e2c0581f301829f0129f01829f0129f0129f019e01a1b1e062b0631f063c03929f001e1a802a7b4a01f281a803c19e2901829f0019e504844d02c41dc01a8199300128829f0019e),
([w21,w0,w1,w5,w3,w4,w79,w272],0x101e3a5702a54a3f8021b3a0281f0282f1c0281b80282e028490282e002af1802af102af1802af102af101a585701a581b1e062b5802861c0282e02af10192d3a03b483a02c18b3a0281f0282e01292af0),
([w21,w0,w1,w89,w2,w3,w4,w79,w272],0x101e5702a5027903701d2802302d3a02902c490291f2802d3a0024a01d2800182901290182901290129012901a5701a59062b0631f02901a590392902d45f0483e3d02c4a0283003a3e1c01290),
([w21,w0,w1,w293,w2,w3,w4,w79,w272],0x101e3a02a4a021b032801d2f023019e0483a02e2c0291f2800483a02a4a03280018290129018290129012902919a01a1a801a1b1e062b0631f02901a580392902d19e0483a02c4a02830019e01290),
([w21,w0,w1,w2,w91,w3,w4,w79,w272],0x103a5702a5023a073a028021d073a0027b4a002e2d0492802e2c0282e1c049280182a8012a80182a8012a8012a8012a801a5701a58062b061d2804f580280392a802d45f03a2f1c02c6b40281d03a1c0011dd2a80),
([w21,w0,w1,w2,w294,w3,w4,w79,w272],0x101e3a02a719e021b019e02f3a023001e3a02a7b4a002e280494802e2c02831f02e280182a9012a90182a9012a90182a9012a901a1a801a1b1e062b0631f04f580280392a9019e43a0483a02c6b4028303a41c00128d2a90),
([w21,w0,w1,w2,w3,w4,w79,w274,w272],0x1051ec01e18c0051ec004a03701d3a01d3a02302e2d0494a0494a02e2c04a1f3a0187b017b017b0187b017b017b01a57065801a1b1e062b0631f04a0397b02d1ec07b3a1c018c1b02c7b03a36b0017b0),
([w21,w0,w1,w2,w3,w4,w295,w79,w272],0x1019e0002a5021b01ec4a033a01d3a033a02302e3a0491b1e02e3a02e2c03a31f0182aa012aa02aa1ec0182aa012aa012aa01a519e01a1b1e01a1a8062b0631f063c0392aa019e501ec1b01ec43a02c5a403a318a0012892aa0),
([w82,w0,w1,w2,w22,w3,w4,w79,w272],0x101b753f902a5021b03701d5b02304c41c04c3d1c04c5a04c5b1c0192d03b4c02c18b0194c00184c014c0184c014c04c11f9014c01a5701a38062b0631f0063c0394c05718819b00218905b3003b4c014c0),
([w0,w1,w2,w22,w3,w4,w79,w83,w272],0x103851ca01e1fc002a50384a027903701d5e01d2f0230384038291c0381fc1c0385a0385e1c0192d03c381ee03b4802c18b01931f001838019a38013801838013803813e013801a38001a3801a2b0381a001a3c03938),
([w292,w0,w1,w2,w22,w3,w4,w79,w272],0x101e518802a5021b0319d01d2f02301886d406d19b1c06d1dc06d19d1c0196d03b4802c18b0196d00186d016d0186d016d06d1288016d018801a1b1e062b0631f0063c0396d001e19b02a4a3de01f19d00196d0186d0),
([w0,w1,w2,w301,w4,w79,w272],0x101e572ad1c04a2a04a202830281d0283029190291902918b02919029180291029180291029101a572ad1c01a1b1e1c04a202830293c0291),
([w0,w1,w2,w302,w3,w4,w79,w272],0x10575f1ed1c04a2a04a202830281d02830575f7c4004a20281d02919029190294902919029190291802910291802910291029101a19b5701a1fc3d1c04a2028301a3e3d5d1c029490291),
([w0,w1,w2,w302,w3,w4,w272],0x104a2a0283028301e571ed1c04a20281d02919029490291902919029180291802910291029101a571ed1c04a2028301a1b1e1c029490291),
([w0,w1,w2,w303,w3,w4,w79,w272],0x101881b401884a04a2018840281d02830041e04a2a028301884029190292e029190188018829029102918029102918029101884041b04a2028301880292e0291),
([w0,w1,w2,w303,w3,w4,w79],0x104a20281d028301e45704a2a0283029190292e0291902919029102918029102918029101a1b1e41c04a2028301a5741c0292e0291),
([w0,w1,w2,w22,w3,w4,w295,w79,w272],0x101880002a5021b01ca4a037a01d7a037a02301887840783d1c07840785a0787a1c0197803b7803b7802c18b0197800187801780781ca018780178078128901197801a518801a1b1e01a19b062b0631f0063c0394b),
([w296,w25,w0,w1,w2,w3,w4,w79,w272],0x101e5702a5021b03701d2f0230192d03b4802e2c019280182b8012b80182b8012b8012b801a5701a1b1e062b028063c04b39074d02f4d024d0028012b80074d02f4d027d1cf00011ff2b800),
([w25,w0,w1,w2,w3,w4,w304,w79,w272],0x101e57054d01b4d02a5021b003701d2f036b0230192d03b4802e5d02e2c0195d0187d017d017d0187d017d017d01a5701a1b1e06b062b06b063c04b390743bd02f4d006b00191cf4d017d0),
([w305,w25,w0,w1,w2,w3,w4,w79,w272],0x101b752f02a5021b03701d2f0230192d03b5d02e2c0195d0181d8011d80181d8011d8011d801a5701a1b2f062b06f063c04b39074d02f198024d00195b4d011d80074d0027d1cf004d2819011ff1d800),
([w305,w0,w1,w2,w3,w4,w79,w272],0x101b73d2f19802a51bb5f021b1981bb06f306f1d06f30192d4d03b5b3d1c02e2c5b1bb06f191c01d81801d8101d81801d8101d8101a575f4d01a6f2f198062b4d1bb06f3063c5b5801d81075f7c40024d6e3f0019295b3d1c01d810),
([w25,w0,w1,w2,w3,w4,w79,w306,w272],0x1019851f801e198002a5027d1cf027903701d18e01d2f0230192d0195d03b4802e2c0195d0181980119801198018198011980119801a57018e01a1e4d062b018e063c04b390744e002f198025a400193a011980),
([w307,w25,w0,w1,w2,w3,w4,w79,w272],0x101e5702a5021b03701d2f0230194d03b4802e2c0195d0181d9011d90181d9011d9011d901a5701a1b1e062b0199063c04b3901b902f4d0243bd001919d4d011d90001e4d02a7d1cf0019284d0181ff1d900),
([w307,w0,w1,w2,w3,w4,w79,w272],0x101b9501b950420199301991d0199301b94041e042c01991f01d91801d9101d91801d9101d9101b95041b042b01993063c19d1a801d910041e042a0042901d9180),
([w25,w0,w1,w2,w3,w4,w291,w79,w272],0x101e57054d01b4d02a5021b003701d2f036b0230192d03b4802e5902e2c019590187d017d0397d0187d017d017d01a5701a1b1e006b06b063c04b390741dc02f4d0027d00194a4d017d0),
([w25,w82,w0,w1,w2,w3,w4,w79,w272],0x101b753fa02a5021b03701d6f0230192d03b1b5902e2c01931af0182b9012b90182b9012b9012b901a5701a58062b06f063c04b3904d570027d1cf06f303b284d012b90071ac404d1b3e02189400194c4d011f92b9006f),
([w25,w0,w1,w2,w3,w4,w79,w83,w272],0x1019851f801e198002a501986b027903701d18e01d2f0230192d0495d03b4802e2c0195d018198019a19801198018198011980119801a57001a5801a2b018e01a3c039198071f8002f198025a400195d011980),
([w25,w292,w0,w1,w2,w3,w4,w79,w272],0x101e51b902a5021b0319901d2f0230194d03b4802e2c019590182ba012ba0182ba012ba012ba01b901a1b1e062b0199063c04b39001e4d02a7d1cf01993019284d0182ba001b9502f4d0241dc00196d4d012882ba00199),
([w25,w0,w1,w5,w2,w4,w79,w272],0x101e5d5702a51cf3fb021b5d028190281902818b02830281d0283002bb1802bb102bb1802bb102bb101a595701a1af1b1e062b1cf5902861c028302bb101f75d02f5d1f1c021b85d028190283012bb0),
([w25,w0,w1,w89,w2,w3,w4,w79,w272],0x101e5702a5027903701d280230192d02802c490192802d4d0027d1cf01d2800182bc012bc0182bc012bc012bc012bc01a5701a59062b028063c01a4d5d04b390745f05d1e1c024a400192805d1c0128a2bc0),
([w25,w0,w1,w293,w2,w3,w4,w79,w272],0x101e4d02a2d1b9021b032801d2f02301b903b4802e2c0192800484d02a7d1cf032800182bd012bd0182bd012bd012bd02bd19a01a2d4d01a1b1e062b02806192e01a4d5d04b3901b944d02f4d024a400192804d41c012982bd0),
([w25,w0,w1,w2,w3,w4,w79,w274,w272],0x1051f801e1980051f8006b03701d6b01d6b0230192d0495d03b1b1e02e2c0195d0187d017d017d0187d017d017d01a57065801a1b1e062b06b063c04b39071f807d4d1c01981b027d00193a017d0),
([w25,w0,w1,w2,w3,w4,w295,w79,w272],0x101b90002a5021b01f86b0318a01d18a0318a0230194d03b1b1e03b284d02e2c0195d0182be012be02be1f80182be012be012be01a51b901a1b1e01a1f84d062b018a063c04b3901b9501f81b01f844d025a400193a012892be0),
([w82,w0,w1,w2,w3,w4,w291,w79,w272],0x105a1b05401b5a02a5021b003701d4d034d0230192d03b1b5902e19b02e2c01931f0181a9011a90391a90181a9011a9011a901a5705a005a0631f063c04b3904700021a904d31f03b4a4d01381a90),
([w0,w1,w5,w2,w3,w4,w291,w79,w272],0x101e57055901b1af02a5021b001f702f1af06819c1c021b80192d03b4806819c1c02c18b04a0719c402f19c5906819c1c02680001868016803968018680168016801386801a5701a1b1e004a065906195806384d04b39),
([w0,w1,w308,w2,w3,w4,w79,w272],0x101e45703f203f203719c401d2f3a03f204a2e04a4903f2c04a1f1c0542ee01b43a1c03f2c0319c3a1c003f1803f103f1803f103f103f101a5742ee01a19b1b1e03f2b065931f04a2e04a03f1),
([w0,w1,w89,w2,w3,w4,w291,w79,w272],0x101e5a054018f3d1c02a50279003701d59035d0230192d04a0494a02c490194a02d40018f3d1c0218f01d59001818f0118f03918f01818f0118f0118f013818f01a5701a59004a0631f063c01a384d04b39),
([w0,w1,w2,w309,w3,w4,w79,w272],0x101e45703f203f206b306b1d03f20543bd01b44d1c03f200192d19c403b485d03f2c06b191c01919c4d1c03f1803f103f1803f103f103f101a5743bd01a1b1e44d03f2b06b306b063c19c5803f1),
([w0,w1,w2,w91,w3,w4,w291,w79,w272],0x105a5405406a3d1c02a5026a007406b01d6b021d074006a3d1c026a00192d03b2f5902e3a02e2c0191af04919c590186a016a0396a0186a016a01386a015c01a5701a2f4d006b061d6b04f384d063c04b39),
([w0,w1,w2,w3,w4,w310,w79,w272],0x105a1b0457003f203f203f204505a1d1c0431c03f204505a191c04191c03f2c0191891f1af03f1803f103f103f1803f103f104705a1b05a03f2b064d31f063c1891a803f1),
([w0,w1,w2,w3,w4,w311,w79,w272],0x1041e0041e03f203f203f2045042f047e03f2045041e042903f2c0192ac1f5903f1803f103f1803f1803f103f1041dc041b01dc03f2b064d31f063c1a82ac03f1),
([w299,w82,w0,w1,w2,w3,w4,w79,w272],0x103d75f02a5021b03701d3d0230192d03b1b3d02e2c01931f0182ef012ef0182ef012ef015c01a5701a58062b0631f063c04b3903d75f0024d03d31f03b4c012ef002d5f0021a918903d36f0011f92ef00),
([w82,w0,w1,w2,w312,w3,w4,w79,w272],0x101b753ac02a5021b03701d5b02304c41c04c3d1c04c5a04c5b1c03b2d03b4c02c18b04c3b00184c014c0184c014c014c014c01a5701a19b062b0631f064c3e063b5804b39019b5700218905b3003b4c014c0),
([w305,w82,w0,w1,w2,w3,w4,w79,w272],0x103d75f02a5021b03701d6f0230192d03b1b3d02e2c0191af0182f8012f80182f8012f8015c01a5701a58062b0636f063c04b3903d75f0024d06f03b5b3d012f80075f0021a9189003d4c1c011f92f800),
([w82,w0,w1,w2,w3,w4,w313,w79,w272],0x105a1b05401b5a054021b003701d4d034d0230192d03b19b02e19b02e2c01931f0181a9011a9011a90181a9011a9015c01a5705a05a062b0631f063c04b390470005a04d31f03b1894d011a90),
([w314,w82,w0,w1,w2,w3,w4,w79,w272],0x101ac502a5021b033d01d3d0230195403b1b3d02e2c01931f0181de011de0181de011de015c01a51ac04062b0631f063c04b3901ac002403d31f03b19b011de00003d1a91c01f3d03b4c3d03d1ba1de00),
([w314,w0,w1,w2,w3,w4,w79,w272],0x101ac501ac504201ac4041d1c04201ac4041e042c01931f3d29c01de1801de101de1801de101de101ac5041b042b064d31f063c19b01de1000423f047e042901de1ba0),
([w82,w0,w1,w2,w3,w4,w83,w272],0x103e1b05a2a03e1b04e703e1d1c05a204e2d03e491c05a20195931f03e1803e19a03e1803e103e104e5005a204f3835801a3c385803e104e5005a202f5831f03b4819b03e10),
([w82,w292,w0,w1,w2,w3,w4,w79,w272],0x101ac502a5021b035401d4d0230195403b1b5902e2c01931f0182f9012f90182f9012f9015c01ac04062b0631f063c04b390041b3e02a401f6f40194c40182f9001ac5002404d31f03b6d4d012882f9001ac),
([w82,w0,w1,w5,w2,w3,w4,w79,w272],0x101b753fc02a5021b01f706f1af1c021b80192d03b5b02c18b06f071ac405b3d1c021a9189000182bf012bf0182bf012bf012bf012bf01a5701a59062b061af061958065b4d04b3905729c002684a06f1af1c03b5b05b3d1c012992bf0),
([w82,w0,w1,w2,w3,w4,w279,w79,w272],0x105a1b02d404c3d1c02a5021b003701d5b01b85b0230192d03b4c005a0194c0184c014c014c0184c014c015c01a5705a0658062b0631f063c04b39047004c3d1c021a905b303b4c014c0),
([w82,w0,w1,w89,w2,w3,w4,w79,w272],0x103e3d02a5025a03701d3d0230192d03e02c4901931f02d5f0025a01d3d00183e013e0183e013e013e013e01a5703e062b0631f063c01a19b04b3903d4e0025a03d31f03b293d03d291c013e0),
([w82,w0,w1,w89,w2,w3,w4,w272],0x102a51895f037590235b1890192d5902c491890194c1f5b02d5f1b1ac021b19b01d5b3d1c002c81802c81802c8102c8102c8101a5957062b18959065931f063c5901a591b1c02c8101e3d75f027919b031e3d1f1c03b484c3d01b293d1e1c014c2c80),
([w82,w0,w1,w293,w2,w3,w4,w79,w272],0x101ac1b402a4021b032d401d4d02301ac03b1b5902e2c01931f0041b3e02a4036f400182fa012fa0182fa012fa015c02fa19a01a2d404062b0631f06192e01a5804b3901ac4002404d31f03b3a044d1c012982fa0),
([w82,w0,w1,w2,w91,w3,w4,w79,w272],0x103e3d02a5025a075f06f021d075f0025a00192d03b3e3d02e2c0191af0494c3d0183e013e0183e013e013e015c01a5703e062b061d6f04f58063c04b3903d4e0025a06f1d06f03b283d013e0),
([w82,w0,w1,w2,w91,w3,w4,w272],0x102a51bb5f06f71c06f1d075f1b1ac021b4d00192d4d02e2c5b1bb06f191c0495b3d1c02c91802c91802c9102c9102c9101a575f4d062b1bb4d06f1d04f6f581c063c5b5802c910575f2f1c021bb6a4d06f1d06f03b5b3d1c013e2c90),
([w82,w0,w1,w2,w294,w3,w4,w79,w272],0x101ac1b3d02a4021b06f06f41c0230041b3e02a400197403b1b5902e2c01931f0194c40182fb012fb0182fb012fb0182fb015c01a7404062b0631f04f58063c04b3901ac4002406f3044d1c03b3a0128d2fb0),
([w0,w1,w5,w2,w3,w4,w79,w83,w272],0x106c51ad01e6c002a506c4a027901f7018e6c1c02f6c021b80192d06c5e1c03b4802c18b018e075e406c5e1c02f6c025e5a000186c019a6c016c01826c011f18e01195e01385e01a57001a5901a2b04f1f5d01a195805e1a5d0391c9),
([w0,w1,w102,w2,w3,w4,w79,w272],0x103e1e05a2a03e2f04e703e2f05a204e2d03e1e05a2031f5e491c04e503e1e05a201d5e3a1c003e1803e103e1803e103e103e104e503e61c05a20631f5e5d063c3a01a293a5d1c03e1),
([w0,w1,w2,w315,w3,w4,w79,w272],0x103e1e05a2a03e2f018e74018e1d018e1d04e5018e05a2004e2d03e1e05a2018e191c0195e3a1c03e1803e103e18018e3e03e103e104e503e61c05a2018e1d018e063c3a03e1),
([w292,w0,w1,w2,w316,w3,w4,w79,w272],0x101e402a5021b0319d01d2f0230188401e402c2ac01f19d0196d03b4802c18b0196d00186d016d0186d016d016d016d018801a1b1e062b0631f0188063c04b39001e402a2ac01f19d0040186d0),
([w292,w0,w1,w5,w2,w3,w4,w79,w272],0x101e51da02a5021b01f19902f1f1c021b801919d03b4802c18b019901da19d402f19d590219d2ac000182ca012ca0182ca012ca012ca012ca01da01a1b1e062b06590619580619d4d04b39001e6c29c02a684a01f19901919d019d40182992ca0),
([w292,w0,w1,w89,w2,w3,w4,w79,w272],0x101e402a50279035401d59023019540402c4901931f044e002401d5900182cb012cb0182cb012cb012cb012cb04e01a59062b0631f063c01a5904b39001e402a401f284019294043a1c01828a2cb0),
([w292,w0,w1,w293,w2,w3,w4,w79],0x1042042f042041e042c0196d1f19d0448042a045002cc102cc1802cc102cc102cc19a041b042b064d31f06192e6d1a8041a1c02cc1041e042a042d042d0452904182cc0),
([w292,w0,w1,w2,w91,w3,w4,w79,w272],0x10452f02a5024019940199021d044e002400195403b2f5902e2c0191d1c0496d590182fc012fc0182fc012fc012fc015c04e01a2f4d062b061d19904f58063c04b390042f1c02a401991d043a1c0192840181dd2fc0),
([w292,w0,w1,w2,w294,w3,w4,w79],0x104201992f401993041e042a0041e042c01991f04502cd102cd1802cd102cd1802cd1041b042b01993044f1c063c19d1a802cd1041e042a01993019904704182cd0),
([w0,w1,w130,w2,w3,w4,w79,w272],0x101e6c3d02a51fa5f02796c1fa0281f0281d0281d02819028190284902819075f7c40021fa3f3a0002ce1802ce102ce1802ce102ce102ce101a595701a1e6c3d1c062b591fa0281d0284901bc591c04b396c2ce),
([w0,w1,w317,w2,w3,w4,w79,w272],0x101da1b401da704201da70282f4028301da2d028190282e028190042f042a0002cf1802cf102cf1802cf102cf102cf19a01da4041b042b02830282e041bc1c04b392cf),
([w0,w1,w5,w2,w91,w4,w79,w272],0x10571ad2f1c02a51fa1ad021fa6c1c01f73a0021b83a028190281902818b02819028740281d0281d0281d002d81802d8102d81802d8102d8102d8101a571ad1c01a1af2f1c062b1af04f1af1f1c02861c0281d04b396c2d8),
([w0,w1,w5,w2,w3,w4,w79,w274,w272],0x1051ad01e6c0051ad004a01f706818d1c06c18d1c021b80192d06818d1c03b18d02c18b04a071ad06818d1c06c1e02680001868016801680186801680168016801a57061af01a1b1e062b061f5d063a063a04b39),
([w0,w1,w5,w2,w3,w4,w295,w79,w272],0x101da0002a5021b01ad4a01f18a018a1ad1c01f18a021b80197a03b7a03b7a02c18b018a01da7a407a1e3d07a4027a5a000183be013be01ba3be01823be011f18a01197a012897a01a51da01a1b1e01a1ad29c062b061f5d063a063a04b39),
([w284,w0,w1,w2,w3,w4,w79,w272],0x101e45703f203f202830281d03f202919029190292e02919029180291029180291029101a5742ee01a581b1e03f2b02830292e029102d42ee04843a1c03f2b02830292e02910),
([w0,w1,w2,w3,w4,w318,w79,w272],0x105a54042d003f203f203f202830281d0281d03f2029190291905a0292e029190291802910291029180291029104705a61c0461c03f2b02830292e0291),
([w0,w1,w2,w3,w4,w319,w79,w272],0x1041e0041e03f203f203f202830281d028303f2029190291901dc0292e02919029180291029180291802910291042d041b041a1c03f2b02830292e0291),
([w299,w0,w1,w89,w2,w3,w4,w79,w272],0x101e3d02a5027903701d3d0230192d03b4802c4901931f02d5f0023a01d3d00182d9012d90182d9012d9012d9012d901a5701a1e3d062b0631f063c01a5904b3902d5f00218f4a03d328000128a2d90),
([w0,w1,w89,w2,w320,w3,w4,w79,w272],0x101e5702a5027903701d5d02305745f05d1e2901c818f4a01d3a0192d03b4802c4901931f03c293e02d5d0025d01d5d000181cc011cc0181cc011cc019a1cc011cc01381cc01a5701a5901a2b01bc31f001a3c01a5901c939),
([w0,w1,w2,w320,w3,w4,w79,w272],0x101e1fc51ca02a51ef1ca02791fc1ef0375d01d2f5d0235e1ef0571ca45d01e291fc5d1c01c81ef383f01d5e5d1c0192d5d03b481cc1ee02c491ef0191ee1f5e03c1ee3e5d01cc1801cc101cc1801cc101cc101cc101a3855901a3819b1c01a2b381ef01bc3835d001a3c5901cc1),
([w0,w1,w130,w89,w2,w3,w4,w79,w272],0x101e3d02a5027901f701d28021d0192d02802c490192802d5f0023a0280075f00218f4a0000182da012da0182da012da012da012da0128a2da01a5701a1e3d062b061f1d063c01a3d5d01bc5904b39),
([w0,w1,w89,w2,w3,w4,w321,w79,w272],0x101e5a05404a0540279003701d3a01d3a0230192d04a05a02c490194a02d40004a01d3a001818f0118f0118f01818f0118f0118f0118f01a5701a19b063a062b0631f063c01a3a5d04b39),
([w0,w1,w322,w89,w2,w3,w4,w79,w272],0x101e3d02a50279033d01d3d0230192d0402c4901931f04e002401d3d00003d18f1aa033d000181db011db0181db011db011db011db03d1fe1db01a52d01a1e3d062b0631f063c01a3d5d01a3d5d04b39),
([w0,w1,w322,w2,w3,w4,w79,w272],0x1041e042a042045041d1c042045041e042c019781f7a00041aa047e001db1801db101db1801db101db101db1fe042d041b042b064d31f063c3a041a1c01db1),
([w0,w1,w89,w293,w2,w3,w4,w79,w272],0x101e402a4a0279032801d2802302902902c4a019290048402a4a0328002d40024a01d28004e018290129018290129012901fe29012901a2d401a59062b0631f063a01a45d01a3a5d04b39),
([w0,w1,w89,w2,w91,w3,w4,w79,w272],0x103e3d02a5025a075f03e021d075f0025a00192d03e02c49019280492802d5f0025a01d2802800183e013e0183e013e013e013e013e01a5701a3e3d062b061d2804f3d59063c01a3d5d04b39),
([w0,w1,w89,w2,w91,w3,w4,w272],0x102a51fa5f02871c0281d01e75f02793a00281902849028190281902d5f2f1c021fa6a3a0281d028002db1802db1802db102db102db102db101a5957062b1fa590281d04f1e3d591c0284901a2f3d5d1c04b393e2db),
([w0,w1,w89,w2,w294,w3,w4,w79,w272],0x101e402a4027902802841c023001e402a400192802802c49019280192804700240281f043a1c00182dc012dc0182dc012dc0182dc012dc0128d2dc01a7401a59062b0631f04f59063c01a3a5d04b39),
([w285,w0,w1,w2,w3,w4,w79,w272],0x103e1b04a2a03e1b028303e2f02830293b0293b0292e0293b029180291029180291029104e503e1b04a202830292e029104e503e1b04a202830292e02910),
([w0,w1,w2,w323,w4,w79,w272],0x103e1b04a2a03e1b028303e2f028302919029190292e02919029180291029180291029104e503e1b04a202830292e0291),
([w0,w1,w2,w3,w4,w79,w324],0x103e1b04a2a03e1b028303e2f028302919029190292e029190291ba0291029180291029104e503e1b04a202830292e0291),
([w0,w1,w293,w2,w325,w3,w4,w79,w272],0x101e402a4021b032d401d2f02301884041b02b4033a018803b4802e2c01931f01880048402a40347f000181df011df0181df011df0391df015c01fe381df01a2d401a1b1e01a2b01bc31f001a192e0401c939),
([w0,w1,w2,w325,w3,w4,w79,w272],0x101881b1c01887021b40188701d2f5d0237f29b0188291c01b1e45d1c02b29b4037f5d1c01882d03b485d02e2c29b0197f31f018801df1801df101df1801df101df101df101881a1c01a381b5801a2b3829b01bc3835d001a3c1885801df1),
([w0,w1,w293,w2,w91,w3,w4,w79,w272],0x1042f1c02a40240284028021d042d0024002803b2802e2c01928028190042f1c02a40284043a1c00182fd012fd0182fd012fd012fd015c01fe1dd2fd01a2d401a2f4d062b061d2804f4d5906192e01a45d04b39),
([w0,w1,w293,w2,w294,w3,w4,w79],0x10420282f40283041e042a0028190282e02819028190448042a0283028002dd102dd1802dd102dd1802dd102dd1fe041b042b0283042d0282e04704b392dd),
([w0,w1,w293,w2,w3,w4,w295,w79],0x10042041aa041d1c042d042041e042d042c019781f7a041b3e04529042a045002de102de1ba02de1802de102de102de1fe041b042d042b064d31f063a192e041a1c04b39782de),
([w305,w0,w1,w2,w91,w3,w4,w79,w272],0x103d2f02a5024d075f06f021d075f0024d00192d03b2f3d02e2c0195d0495b3d0182fe012fe0182fe012fe012fe015c01a5701a2f6f062b061d6f04f58063c04b39075f0026a1fa0003d28011dd2fe0),
([w0,w1,w2,w91,w3,w141,w4,w79,w272],0x10585702a5025805745f018e01c86a1fa0758018e021d018e1d075800258000192d03b2f5902e2c0493a0191af0495e590181e8011e80181e8019a1e8011e801381e8015c04f5704f5804f2b004f1d18e04f5803c28b0391bf),
([w0,w1,w2,w3,w141,w4,w79,w272],0x101e3bc51eb02a52ed1eb02792ed3bc057587c4018e01c82ed383f018e1f018e1d018e1d018e1d0192d5903b485e5902e2c5e2ed0495e591c018e1f01e81801e8101e81801e8101e8101e8104f3855804f18e581c04f2b382ed0018e1d03c28b385801e81),
([w0,w1,w130,w2,w91,w3,w4,w79,w272],0x103d2f02a5023a075f028021d075f0023a00192d03b2802c4901928028075f0026a1fa0000182df012df0182df012df012df012df011dd2df01a5701a2f3d062b061d2804f3d59063c01bc1af04b39),
([w0,w1,w2,w91,w3,w4,w326,w79,w272],0x105a5405406b01aa5026a007406b05a021d0740006b00192d03b3a0493a02e2c0193a0493a0186a016a016a0186a016a016a015c01a5701a2f4d065d062b061d6b04f58063c04b39),
([w0,w1,w2,w327,w91,w3,w4,w79,w272],0x103d2f02a5024074018a021d04e002400001aa4000195403b2f3d02e2c0193a0497a3d02e283d0181e9011e90181e9011e9011e901fe1dd1e9015c01a5701a2f3d062b061d18a04f5804f58063c04b39),
([w0,w1,w2,w327,w3,w4,w79,w272],0x1041e042a042018a3018a1d018a300041aa0045041e042c018a1f042901e91801e9101e91801e9101e91fe01e91047041b042b018a3044f1c063c3a01e91),
([w0,w1,w2,w91,w294,w4,w79,w272],0x10471c042a0420041d042a047004204e04704191c042c041d049281f5f02e81802e8102e81802e81802e8102e810470461c042b044f1c04f5831f063c3a04b392e8),
([w0,w1,w2,w91,w3,w4,w274,w272],0x106a54e06a2006b7406a2f06a204e5006a2004e2d06a491c06a2c06b191c04918d1e3a06a1806a106a1806a106a106a104e506a61c06a2b06b1d04f581b1e063c3a06a1),
([w0,w1,w2,w91,w3,w4,w295,w272],0x1004e504e2f018a41c018a1d018a1d04e5018a021b3d4004e191c04e191c02e2c7a5a018a191c0497a1e3d02e91802e91ba02e91802e9102e9102e9104e504e61c062b5a4018a1d04f581b1e063c3a04b393e2e9),
([w0,w1,w2,w294,w3,w328,w4,w79,w272],0x101e402a4021b01fd4041b02b401fd02f402301fd001e402a4000197403b4802e2c02e3a01931f0197f40181ea011ea0181ea0391ea011ea018381ea015c04f7404f1b1e04f2b004f31f0403c28b0391bf),
([w0,w1,w2,w3,w328,w4,w79,w272],0x101fd1b1c01fd7021b402ae01b1e4581c02b3d9402ae302ae2f1c02ae301fd01fd2d03b487f5902e2c7f3d902e7f591c02ae1f01ea1801ea101ea1801ea101ea101ea101fd4f1c04f381b5804f2b383d9004f1fd32ae03c28b385801ea1),
([w0,w1,w2,w294,w3,w4,w295,w79],0x10042041aa018a41c018a3018a3041e018a042a0041e047042c018a1f04502ea102ea1ba02ea1802ea102ea1802ea1041b047042b018a3044f1c063c3a04b392ea),
([w275,w0,w1,w2,w3,w4,w79,w272],0x103e1b03f203f204e703e1d1c03f204e2d03e1e03f2c0191891f1af03f1803f103f1803f103f104e503e1b03f2b065831f063c1895803f104e503e1b03f2b031f1bb581c03c189581c03f10),
([w0,w1,w277,w2,w3,w4,w79,w272],0x103e1b03f203f204e703e1d1c03f204a2d403e1e03f2c04a1f1c04e504a03f2c01d18d3a1c003f1803f103f1803f103f103f104e503e1b03f2b0631f18d5d04a49063a1c03f1),
([w0,w1,w2,w278,w3,w4,w79,w272],0x103e1b03f203f206b7403e2f03f204e506b03f2004e2d03e1e03f2c06b191c01918d3a1c03f1803f103f1803f103f103f104e503e1b03f2b06b1d064d1c063c3a03f1)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
noncomputable def b17_D8 : List StD := ([
([w329,w0,w1,w2,w3,w4,w79,w272],0x101e3d02a5021b03701d2f0230192d03b4802e2c0195b0182ff012ff0182ff012ff015c01a5701a1b1e062b0631f063c04b39075f0026e3f00011ab2ff0),
([w0,w1,w2,w297,w4,w298,w79,w272],0x101e57053a01b29a3d02a5021b00319c01d19c02ab0319c0192d0494802e19c02e2c019c191f01829a0129a0129a018229a0169015c01a5701a1b1e019c062b02ab063c04b39),
([w299,w0,w1,w2,w297,w4,w79,w272],0x101e3d02a5021b035b01d5b035b0192d0494802e2c05b191f018399013990183990169015c01a5701a1b1e062b0631f063c04b3902d3883d00229a2ab000128e3990),
([w0,w1,w2,w297,w4,w79,w95,w272],0x1028f53da028f53da002a501c829a2ab022f28f035e01d5e01d5e035e02e2d0495e0494802e2c05e31f01828f0128f0128f018228f0169015c01a5705e01a58062b0631f063c0391bf),
([w300,w0,w1,w2,w297,w4,w79,w272],0x101e52d02a5021b0319d01d19d0319d0192d0494802e2c019d191f01839a0139a01839a0169015c01a52d01a1b1e062b0631f063c04b39004828f3d02a29a2ab00019a28e39a0),
([w299,w0,w1,w2,w330,w4,w79,w272],0x101e3d02a5021b035b01d5b0230192d03b4802e2c0195b01839b0139b01839b0169015c01a5701a1b1e062b0631f063c04b3902d5f0023a000128f39b0),
([w299,w0,w1,w2,w91,w3,w4,w272],0x102a5075f021d01e7021b00192d02e2c0195b049480183890183890138901389015c01a57062b061d5b04f1b1e063c04b3902d5f022f6a02f3d05b0012f3890),
([w21,w25,w0,w1,w5,w4,w79,w272],0x101e5702a5021b03701d2f0230182eb012eb0182eb016901a5701a1b1e062b063c0392eb01f702f58021b803c28012eb00192d03b4802c18b028301192eb0028),
([w299,w0,w1,w2,w3,w4,w79,w272],0x101e18c02a5021b03701d5b0230192d03b4802e2c0194c0184c014c0184c0169015c01a5701a1b1e062b0631f063c04b3902d5f00218905b30014c0),
([w21,w0,w1,w5,w91,w4,w79,w272],0x103a5702a5023a01f70021b802e701d2f022e0492801838a0138a01838a0138a015c01a5701a58062b04f58063c0391bf0192d03b3a02c18b03a191c0282e011938a0),
([w0,w1,w2,w3,w331,w4,w79,w272],0x103a5702a5023a0577c405e01c86e3f073a01d2f021d05e1d02e2d0494802e2c0495e05e2e1c01839c0139c01839c011ab39c0119f015c01a5701a58062b05e061d5e063c0391bf),
([w0,w1,w2,w3,w332,w4,w79,w272],0x101e3a02a7388021b07f01e3e3d02c6e3f03702f3a02303880192d0494802e2c02e7f0197f01839d0139d01839d011ab39d0169015c01a1a801a1b1e062b07f0631f063c0391bf),
([w333,w0,w1,w2,w3,w4,w79,w272],0x101e18c01aa5021b03701d3a02302e2d0494802e2c01891f3a0187b017b0187b0169015c01a5701a1b1e062b0631f063c0391bf02d1ec018902c7b03a37e0017b0),
([w82,w0,w1,w2,w301,w4,w79,w272],0x101b753e802a5021b03701d5b0230192d03b4c02c18b0194c0184c014c0184c0169014c01a5701a38062b0631f063c04b39019b5700218905b303b4c014c0),
([w82,w0,w1,w2,w302,w3,w4,w272],0x102a503702303d1ac021b01d5b0192d02c490194c03b4c0184c0184c0169014c014c01a57062b0631f01a38063c04b3903d1ed0218905b3003b4c014c0),
([w82,w0,w1,w2,w303,w3,w4,w79],0x1021b01d5b023041b702a503703b4c02e2c0194c0192d014c0184c01690184c015c04062b0631f01a57063c04b3900218905b304703b4c014c0),
([w0,w1,w2,w301,w4,w79,w83,w272],0x103853db01e57002a501c81ef027903701d5e01d2f0230192d03c1ee03b4802c18b0191ee01838019a380138018380169013801a38001a3801a2b01bc3801a3c01c939),
([w0,w1,w2,w302,w3,w4,w83,w272],0x103851ca02a501c81ef03701d5e02301e570027901d2f0192d0491ee02c490191ee01fc01838019a380183801690138013801a38001a2b04f3801fc01a3c01c939),
([w0,w1,w2,w320,w3,w4,w79,w272],0x101e1fc02a5027903701d2f023038401ee01c81ef01d5e0192d03b4802c490191ee01fc018380138018380169019a38013801a3801a3801a2b01bc38001a3c01c939),
([w292,w0,w1,w2,w301,w4,w79,w272],0x101e52ad02a5021b0319d01d2f0230196d03b4802c18b0196d0186d016d0186d0169016d02ad01a1b1e062b0631f063c04b39001e19b02a2ac01f19d0196d0186d0),
([w292,w0,w1,w2,w302,w3,w4,w272],0x102a50319d02301e51ed021b01d2f0196d02c490196d03b480186d0186d0169016d016d01ed062b0631f01a1b1e063c04b39002a2ac01f19d01e3d3a0196d0186d0),
([w0,w1,w2,w301,w4,w295,w79,w272],0x102ad0002a5021b01aa4a3db037a01d7a037a0230197803b7803b7802c18b0197801878017801ba78018780169017801a52ad01a1b1e01a19b062b0631f063c04b39),
([w0,w1,w2,w302,w3,w4,w295,w272],0x1002a501aa4a1ca037a037a02301e3d01ed021b01d7a0197803b7802c490197801ca0187801ba780187801690178017801a51ed01a383d062b0631f01ca063c04b39),
([w0,w1,w2,w302,w320,w3,w4,w272],0x102a503702303853a01c81ef01d5e01e57027901d2f00192d02c490191ee03c1ee03b4801838018380169019a380138013801a3801a2b01bc38001a3801a3c01c939),
([w0,w1,w2,w334,w302,w3,w4,w272],0x102a5037a02301ed021b01d7a001aa4a3e9037a00197802c490197803b7803b7801878018780169017801ba78017801a51ed062b0631f01a1b1e01a383d063c04b39),
([w0,w1,w2,w303,w325,w3,w4,w79],0x1021b01d2f0230381b402b29b037f01e402a29b037003b4802e2c0197f0188018801380183801690393801838015c01a3801a2b01bc380018801a3c01c939),
([w305,w0,w1,w335,w3,w4,w79,w272],0x103d2f02a5021b03701d2f0230195b03b5b02e5b0195b01839e0139e01839e0169015c01a5701a1b2f062b0635b063c04b39075f0024d00012939e0),
([w305,w0,w1,w5,w2,w4,w79,w272],0x101b752f02a5021b0192d03b5b02c18b03701d2f023001838b0138b01838b0138b016901a5701a1b2f062b0619580635b04b3901f70021b805b1905b3011f38b0),
([w305,w0,w1,w89,w2,w3,w4,w272],0x102a50370230192d02c490195b02d5f021b01d2f001838c01838c01690138c0138c01a57062b0635b063c01a1b2f04b3901e7027900483d05b011e38c0),
([w0,w1,w2,w336,w3,w4,w79,w272],0x101e5702a5027903701d2f0230577c405e026e3f01d5e0192d03b4802c490195e0195e01839f0139f01839f0169011ab39f011ce01a5701a59062b0635e05e063c04b39),
([w0,w1,w2,w337,w3,w4,w79,w272],0x101e3a02a73ea021b03701d2f02307f01b1e3e3d026e3f037f0192d03b4802e2c0197f0197f0183a8013a80183a80169011ab3a8015c01a74d01a1b1e062b0637f07f063c04b39),
([w338,w0,w1,w2,w3,w4,w79,w272],0x101e19802a5021b03701d2f0230192d03b1b1e02e2c0195d0187d017d0187d0169015c01a5701a1b1e062b0631bb063c04b39071f801bb027d00193a017d0),
([w0,w1,w339,w2,w3,w4,w79,w272],0x101e5702a5021b03701d2f0230192d03b4802e2c01919c057c401b3e3d019c000186801680186801680168016801a5701a1b1e062b0631f06192e019c04b39),
([w0,w1,w5,w308,w3,w4,w79,w272],0x101e5702a5021b01f702f3a021b8019503b1b019c0191f19c02e70492f022e00680186801680186801680168016801a5701a1b1e062b0659019c062e3804b39),
([w0,w1,w5,w2,w309,w4,w79,w272],0x101e5702a5021b01f501b5d019c0192d03b4802c18b01919c03701d2f02306800186801680186801680168016801a5701a1b1e062b019c0619580633804b39),
([w0,w1,w340,w2,w3,w4,w79,w272],0x101e3d02a5021b03701d3d0230192d03b4802e2c01918902d400218f033d001818f0118f01818f0169011ce0118f01a5701a1b1e062b0631f063c018904b39),
([w0,w1,w89,w2,w3,w4,w310,w272],0x101e3d02a50279037033d0230192d03b4802c4901918902d4018f021b01d3d001818f0118f01818f0169011ce0118f01a570189062b0631f063c01a1b3804b39),
([w0,w1,w2,w341,w3,w4,w79,w272],0x103d2f02a5021b03701d2f0230740026a00192d03b1b3d02e2c0195d02e293d0186a016a0186a0119f016a015c01a5701a1b2f062b0631bb01bb063c04b39),
([w0,w1,w2,w91,w3,w4,w310,w272],0x103d2f02a5026a07401d2f021d07406a021b00192d03b2f3d02e2c0191af0491b3d0186a016a0186a0119f016a015c01a5701bb062b061d1bb04f1b38063c04b39),
([w82,w0,w1,w2,w342,w4,w79,w272],0x101b753eb02a5021b03701d5b0230192d03b4c02c18b04c190184c014c0184c0169014c01a5701a19b062b0631f06195804b39019b5700218905b303b4c014c0),
([w82,w0,w1,w2,w343,w3,w4,w79],0x1021b01d5b023041b702a503703b4c02e2c0194c03b2d014c0184c016901ba4c015c04062b0631f01a5706192e04b3900218905b304703b4c014c0),
([w82,w0,w1,w335,w3,w4,w79,w272],0x103d75f02a5021b03701d5b0230194c03b4c02e4c0194c0184c014c0184c0169015c01a5701a58062b0635b063c04b3903d75f00218905b303b4c014c0),
([w82,w0,w1,w2,w3,w344,w79,w272],0x103d43ec02a5021b033d01d3d0230195403b1b3d02e2c01931f0181a9011a90181a90169015c01a55f0403dc0631f063c04b3903d43dc0021a903d31f03b19b011a90),
([w314,w0,w1,w2,w91,w3,w4,w272],0x102a503d4021d01e3d021b00195402e2c01929c0491b1e0183a90183a90119f013a9015c01a55f062b061d3d04f1b1e063c04b39003d6a02f3d03d1b7e03b2f3d01ba2f3a90),
([w82,w0,w1,w102,w2,w3,w4,w272],0x102a503702302d4e02c4905931f02d4e01b2c01d5900183e0183e0169011ce013e01a57062b0631f063c01a1b3801c93901e57027902f31f04819b04819b013e0),
([w82,w0,w1,w2,w315,w3,w4,w272],0x102a5074e021d074e021b00192d02e2c01959019590183e0183e0119f013e015c01a57062b061d38d038d063c04b3901e57027902f1d38d02f1b38d03b48013e0),
([w82,w0,w1,w130,w2,w3,w4,w272],0x102a501f7021d0192d02c490195b075f021b000183aa0183aa0119f011ce013aa01a57062b061f1d063c03d381c04b3901e3d027902f3d03b4805b011e3aa0),
([w82,w0,w1,w5,w2,w91,w4,w272],0x102a501f7021b0192d02c18b05b19071d4021d05b1d001838e01838e0138e0138e0119f01a57062b04f1b1f061958061d5b04b3905729c022f1fb06f03b5b02f1d5b012f38e0),
([w345,w0,w1,w2,w3,w4,w79,w272],0x103d4802a5021b03701d5b0230192d03b4802e2c0194c0184c014c0184c0169015c01a5701a1b48062b0631f063c04b3902d40021a901b85b03b4c014c0),
([w82,w0,w1,w2,w3,w4,w318,w272],0x102d402a5021b03701d5b0230192d05a02e2c0194c0184c014c0184c0169015c01a5701a1b38062b0631f063c04b3903d4804c027905b303b48014c0),
([w82,w0,w1,w2,w320,w3,w4,w272],0x102a50370230381b01b1c801d590192d02c4901931f03c1b3e01838018380169019a38011ce01a3801a2b0381a001a3c01c93901e57027902f31f003b4801380),
([w0,w1,w2,w346,w3,w4,w79,w272],0x103ac1b402a4021b03701d2f02303ac4041b024033a0192d03b4802e2c01931f03ac0183ab013ab0183ab0169011ab3ab015c01a7401a1b2f062b0631f0406192e04b39),
([w82,w0,w1,w2,w3,w141,w4,w272],0x102a50381b01b1c801f7021d038d1d0192d02e2c049590191f1d0183801838019a380119f015c04f3804f2b004f3803c4f380393801e570279002f1f1d03b4801380),
([w82,w0,w1,w2,w91,w294,w4,w272],0x102a4002a1d037021b04e0197402e2c0191d40491b1f0183c90183c901819f0169015c01a74062b04f5804f1b1f063c04b3904702402f5f06f03b2f5f012f3c90),
([w0,w1,w2,w3,w347,w4,w79,w272],0x101e402a4021b047041b02403702f402301eb0192d03b4802e2c0193a01931f0183ad013ad0183ad011ab3ad0169015c01a7401a1b1e062b040631f063c04b39),
([w0,w1,w348,w2,w3,w4,w79,w272],0x101e6c02a5027901f701d2f021d0192d03b4802c490195e071ad05e026e3f000186c016c0186c0119f011ce016c01a5701a59062b061f1d063c05e04b39),
([w0,w1,w5,w102,w3,w4,w79,w272],0x101e6c02a5027901f702f6c021b80192d05e02c18b0191f5e071ad0492f0249006c0186c016c0186c016c016c011ce01a5701a59062b061f5d05e063c01c939),
([w0,w1,w5,w2,w315,w4,w79,w272],0x101e6c02a5027901f7018e021b80192d03b4802c18b0195e071ad01d2f021d06c00186c016c0186c016c016c0119f01a5701a59062b018e063a061d3804b39),
([w292,w0,w1,w5,w2,w91,w4,w79,w272],0x1052f02a0201f00201903b02c0196d05401d0201ad00180101801010101a01a0604f060604b002f29c02a01f01901d280180),
([w0,w1,w2,w349,w3,w4,w79,w272],0x101e402a5027903701d2f02304701e402401f3a0192d03b4802c4901931f040183ae013ae0183ae0169011ab3ae011ce01a5701a59062b0631f01ca063c04b39),
([w292,w0,w1,w2,w325,w3,w4,w79],0x1021b01d2f023038502b5034d03b4802e2c01931f0188013801838016903938015c01a3801a2b0381a001a3c01c93901e402a401f700192d018380),
([w0,w1,w2,w3,w350,w4,w79,w272],0x101e402a50279047047e3ed02401f701d2f021d040192d03b4802e2c0193a0191f1d0183af013af0183af011ab3af0119f015c01a5701a1e4d062b01eb061f1d063c04b39),
([w292,w0,w1,w2,w3,w328,w4,w79],0x1021b038502b502f402301fd03b4802e2c02e1a801931f013801838039380169015c04f3804f2b004f3803c4f380391bf01e402a4001f70192d018380),
([w0,w1,w2,w204,w3,w4,w79,w272],0x101e5702a5027901f701d2f021d038405e01c86e380381d5e0192d03b4802c490195e03c5e018380138018380119f019a38011ce0385590383d1c02b1bc3801bc38003c28b03938),
([w0,w1,w2,w351,w3,w4,w79,w272],0x101e402a4021b03702f402307f0381b3d02b403837f0192d03b4802e2c0197f0382e7f01838013801838016903938015c03840381b402b401bc38003c28b03938),
([w0,w1,w5,w2,w91,w4,w274,w272],0x1051ad01aa5001e70021b0192d01fb18d1c02c18b018d19071ad01d2f021d06c00181fb011fb0181fb011fb011fb0119f01a57061af062b04f1b1e063a061d18d04b39),
([w0,w1,w5,w2,w91,w4,w295,w272],0x1002a501aa2f1fb01e51ad018a021b0197a03b7a02c18b07a1907a401d2f021d01ad00183ca01ba3ca01823ca011ae01197a0119f01a51ad01a2f29c062b04f1b1e063a061d7a04b39),
([w0,w1,w352,w2,w3,w4,w79,w272],0x101e6c02a5021b01f701d2f021d0192d03b4802c4901918d051ad018d018d0001868011ae0186801680168016801a5701a1b1e062b061f1d061949063a04b39),
([w0,w1,w5,w277,w3,w4,w79,w272],0x101e6c01aa5021b01f706c18d1c021b80195018d018d0191f18d071ad049480249006801868011ae0186801680168016801a5701a1b1e062b061f5d063a064918d04b39),
([w0,w1,w5,w2,w278,w4,w79,w272],0x101e6c02a5021b01f5018d018d0192d03b18d02c18b01918d071ad01d2f021d068001868011ae0186801680168016801a5701a1b1e062b061f5d063a061d18d04b39),
([w0,w1,w2,w3,w4,w353,w79,w272],0x101e407f0381b3d02a29b021b02b29b03701d2f037f0230192d03b4802e7f02e2c0197f01838011ae03938018380169015c01a3801a38001a2b04f3801a3c01c939),
([w0,w1,w2,w354,w3,w4,w79,w272],0x101e5702a50279073a01d2f021d077c405e026e3f00192d03b4802c490195e0195e0183b8013b80183b80119f011ab3b8011ce01a5701a59062b061d3805e063c04b39),
([w0,w1,w2,w355,w3,w4,w79,w272],0x101e402a5021b03701d2f02303840381b3d02b4033a0192d03b4802e2c01931f01ca01838011ae01838016903938015c01a3801a3801a2b01bc38001a3c01c939),
([w0,w1,w322,w2,w91,w3,w4,w272],0x102a507a4021d01e3d021b00192d02e2c0197a04948001aa401d2f07a00183cb0183cb0119f011ae015c01fe2f3cb01a52d062b061d7a04f1b1e063c01a2f3d04b39),
([w0,w1,w89,w2,w91,w294,w4,w272],0x102a4002a1d03702304e0192802c49019280494804702401d2f02800183cc0183cc01819f0169011ce012f3cc01a74062b04f5904f31e063c01a2f5f04b39),
([w0,w1,w2,w3,w356,w4,w79,w272],0x101e402a4027904701e402403701d2f023038f0192d03b4802e2c0401931f0183b9013b90183b9011ab3b90169015c01a7401a1e4d062b01a384d0631f063c04b39),
([w0,w1,w2,w357,w3,w4,w79,w272],0x101e3a02a72ad021b03702f3a02307f02f3e3d026e3f00192d03b4802e2c0197f0197f0183cd011ae0183cd0169011ab3cd015c01a74d01a1b1e062b0633807f063c04b39),
([w0,w1,w2,w358,w3,w4,w79,w272],0x101ed502a5021b03701d3d02301ed50024033d0192d03b1b3d02e2c01931f01ca0183ce011ae0183ce0169011ab3ce015c01a5701a1b38062b0631f04063c04b39),
([w0,w1,w2,w325,w3,w4,w295,w79],0x10021b01aa401d5d037023041b04702b5033a03b1b1e03b2d02e2c01931f0188011ae01ba71ca0182401690391cd015c01a1b1e01a7401a2b01bc31f001a3c01c939),
([w0,w1,w2,w3,w359,w4,w79,w272],0x10471c02a402403ba03ba02403701d2f023040192d03b4802e2c038f0193ba0183bb013bb0183bb011ab3bb0169015c01a7401a2f4d062b01a384d0633ba06192e04b39),
([w0,w1,w293,w2,w91,w3,w4,w295],0x101aa401d2f021d07a021b003b2d02e2c0197a07a1907a02a507a4043a1c001ba2f4e018240119f011ae015c01fe1cd01a2f4062b061d7a04f1b1e06192e01a55d04b39),
([w0,w1,w360,w2,w3,w4,w79,w272],0x101e5702a5027901f701d2f021d02d3a0494802c4905e1f1d02d7c405e02c6e3f05e1f00181cd013cf0183cf0119f011ce011ab3cf01a5701a59062b061f1d063c05e0391bf),
([w0,w1,w2,w3,w361,w4,w79,w272],0x101e402a5021b03840381b3d02b403701d2f02301eb0192d03b4802e2c02e3a01931f0181cd011ae01838039380169015c04f3804f3804f2b004f3803c28b0391bf),
([w0,w1,w2,w91,w328,w4,w79,w272],0x10471c02a402402ae01d5802b1d037002301eb0192d03b2f5902e2c02e3a04931f01871eb012f40182403919f0169015c04f7404f5804f2b004f31f03c28b0391bf),
([w0,w1,w2,w91,w294,w4,w295],0x1041aa018a042a018a04204e047042c0450497a1e3d02ec1ba02ec1802ec1802ec102ec1047042b044f1c04f581b1e063c3a04b392ec),
([w275,w0,w1,w2,w91,w3,w4,w272],0x101aa5074e021d01e7021b00192d02e2c0191af0491b1e0181cd0186a0119f011ae015c01a57062b061d1bb04f1b1e063c0396a04e502b6a02f1d1bb01bb03c3a016a0),
([w0,w1,w277,w2,w91,w3,w4,w272],0x101aa5074e021d01e7021b002d4e02c49018d1d1c04948054e018d01d2f018d00181cd0186a0119f011ae016a016a01a57062b061d18d04f1b1e064918d063a04b39),
([w0,w1,w362,w2,w3,w4,w79,w272],0x101e3a02a73ee021b03702f3a02302e2d0483a02e2c07f31f07f0483e3d02c6e3f07f300183d8011ae0183d80169015c011ab3d801a1a801a1b1e062b0631f062e3807f0391bf),
([w0,w1,w2,w3,w363,w4,w79,w272],0x103d7402a5021b03d7c002403701d3d02301eb0192d03b1b3d02e2c03b293d01931f0181cd011ae0183dd011ab3dd0169015c01a5701a1b38062b040631f063c04b39),
([w0,w1,w2,w3,w328,w4,w295,w79],0x10021b01aa4041b039802b5043981c03702301fd03b1b1e03b2d02e2c02e3a01931f011ae01ba71eb018240391cd0169015c04f1b1e04f7404f2b004f31f03c28b0391bf),
([w0,w1,w2,w364,w3,w4,w79,w272],0x101e1fc02a5021b03701d2f023051ca01ef0386e01d3a0192d03b4802c490191ef03de0181cd011ae018380169019a38013801a3801a38062b06380063c04b39),
([w0,w1,w2,w3,w365,w4,w79,w272],0x101e3bc02a5021b051eb02ed0387e01f701d2f021d03bc0192d03b4802e2c0493a0191f1d0181cd011ae01838019a380138015c04f3804f38062b00638063c04b39)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
noncomputable def b17_D7 : List StD := ([
([w0,w1,w5,w331,w4,w79,w272],0x103a5702a5023a0195705e01c818b02e701d2f022e0495e0181cd013bf0183bf01193bf015c01a5701a58062b05e063c0391bf),
([w82,w1,w2,w204,w3,w4,w272],0x102a501f7021d01a38061c806380192d02c490191f1d063c0181cd018380119f04b19a011ce01e3d027902f3d003b480138),
([w0,w1,w5,w277,w91,w4,w272],0x101aa501e7021b0195018d018d071ad021d06c01fb0181cd0181fb011ae011fb0119f01a57062b04f1b1e063a061d18d04b39),
([w0,w1,w2,w3,w359,w4,w295],0x101aa403c8021b0370230403b2d02e2c038f0193c801ba738f01824011ae0169015c01a74062b01a1b1e0633c806192e04b39),
([w0,w1,w2,w91,w328,w4,w295],0x101aa4039802b50398021b01eb03b2d02e2c02e3a0491b1e01ba71eb018240391cd011ae015c04f7404f2b004f1b1e03c28b0391bf)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P 900 p.2 [])
def b17_D6 : List StD := []
theorem b17_I6 : LevelN false b17_T 6 b17_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C7x0 : levelOK false b17_T b17_t 6 (b17_D6.map Prod.fst) ((b17_D7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I7 : LevelN false b17_T 7 b17_D7 := levelStep b17_B b17_W b17_I6 (chunks 16 b17_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C7x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C8x0 : levelOK false b17_T b17_t 7 (b17_D7.map Prod.fst) ((b17_D8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C8x1 : levelOK false b17_T b17_t 7 (b17_D7.map Prod.fst) ((b17_D8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C8x2 : levelOK false b17_T b17_t 7 (b17_D7.map Prod.fst) ((b17_D8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C8x3 : levelOK false b17_T b17_t 7 (b17_D7.map Prod.fst) ((b17_D8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C8x4 : levelOK false b17_T b17_t 7 (b17_D7.map Prod.fst) ((b17_D8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C8x5 : levelOK false b17_T b17_t 7 (b17_D7.map Prod.fst) ((b17_D8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I8 : LevelN false b17_T 8 b17_D8 := levelStep b17_B b17_W b17_I7 (chunks 16 b17_D8 6 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C8x0
  · exact b17_C8x1
  · exact b17_C8x2
  · exact b17_C8x3
  · exact b17_C8x4
  · exact b17_C8x5
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C9x0 : levelOK false b17_T b17_t 8 (b17_D8.map Prod.fst) ((b17_D9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C9x1 : levelOK false b17_T b17_t 8 (b17_D8.map Prod.fst) ((b17_D9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C9x2 : levelOK false b17_T b17_t 8 (b17_D8.map Prod.fst) ((b17_D9.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C9x3 : levelOK false b17_T b17_t 8 (b17_D8.map Prod.fst) ((b17_D9.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C9x4 : levelOK false b17_T b17_t 8 (b17_D8.map Prod.fst) ((b17_D9.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C9x5 : levelOK false b17_T b17_t 8 (b17_D8.map Prod.fst) ((b17_D9.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C9x6 : levelOK false b17_T b17_t 8 (b17_D8.map Prod.fst) ((b17_D9.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C9x7 : levelOK false b17_T b17_t 8 (b17_D8.map Prod.fst) ((b17_D9.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I9 : LevelN false b17_T 9 b17_D9 := levelStep b17_B b17_W b17_I8 (chunks 16 b17_D9 8 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C9x0
  · exact b17_C9x1
  · exact b17_C9x2
  · exact b17_C9x3
  · exact b17_C9x4
  · exact b17_C9x5
  · exact b17_C9x6
  · exact b17_C9x7
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C10x0 : levelOK false b17_T b17_t 9 (b17_D9.map Prod.fst) ((b17_D10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I10 : LevelN false b17_T 10 b17_D10 := levelStep b17_B b17_W b17_I9 (chunks 16 b17_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C10x0
  ))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b17_C11x0 : levelOK false b17_T b17_t 10 (b17_D10.map Prod.fst) ((b17_D11.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem b17_I11 : LevelN false b17_T 11 b17_D11 := levelStep b17_B b17_W b17_I10 (chunks 16 b17_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C11x0
  ))
theorem b17_L : LowN false b17_R b17_T 12 := lowSearch b17_B b17_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b17_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b17_T
theorem graph_proper : proper graph := (baseOK_ok b17_B).prop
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
  have b := baseOK_ok b17_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b17_T) = false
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
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b17_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (7098302631340758335037290112710309751 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.and, [17, 13]⟩, ⟨GateOp.not, [18]⟩]
theorem wfits : FanInTwo ⟨wg, 19⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 19⟩ (List.ofFn x) = ffun x := by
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
  exact excludes b17_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem mono_step (w v : List Bool) (hl : w.length = v.length)
    (h : ∀ i, w.getD i false = true → v.getD i false = true) (b c : Bool) (hbc : b = true → c = true) :
    ∀ i, (w ++ [b]).getD i false = true → (v ++ [c]).getD i false = true := by
  intro i
  have e : ∀ (u : List Bool) (d : Bool), (u ++ [d]).getD i false =
      if i < u.length then u.getD i false else if i = u.length then d else false := by
    intro u d
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split_ifs with a b
    · rfl
    · subst b; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  rw [e w, e v, hl]
  split_ifs with a b
  · exact h i
  · exact hbc
  · exact id

theorem gate_mono (w v : List Bool) (h : ∀ i, w.getD i false = true → v.getD i false = true) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) :
    g.op.eval (g.inputs.map fun i => w.getD i false) = true → g.op.eval (g.inputs.map fun i => v.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_map, List.all_eq_true, Function.comp, id_eq]
    intro k x hx
    exact h x (k x hx)
  · simp only [List.any_map, List.any_eq_true, Function.comp, id_eq]
    rintro ⟨x, hx, k⟩
    exact ⟨x, hx, h x k⟩

def wst (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem mono_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ w v : List Bool, w.length = v.length → (∀ i, w.getD i false = true → v.getD i false = true) →
    (gs.foldl wst w).length = (gs.foldl wst v).length ∧
    ∀ i, (gs.foldl wst w).getD i false = true → (gs.foldl wst v).getD i false = true := by
  induction gs with
  | nil => intro w v hl h; exact ⟨hl, h⟩
  | cons g gs ih =>
    intro w v hl h
    exact ih (fun q hq => hg q (by simp [hq])) (wst w g) (wst v g) (by simp [wst, hl])
      (mono_step w v hl h _ _ (gate_mono w v h g (hg g (by simp))))

def z7 : Fin 7 → Bool := fun _ => false
def o7 : Fin 7 → Bool := fun _ => true

theorem low7 (x : Fin 7 → Bool) : ∀ i, (List.ofFn z7).getD i false = true → (List.ofFn x).getD i false = true := by
  intro i hi
  exfalso
  revert hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, z7]
  split_ifs <;> simp

theorem high7 (x : Fin 7 → Bool) : ∀ i, (List.ofFn x).getD i false = true → (List.ofFn o7).getD i false = true := by
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, o7]
  split_ifs <;> simp

theorem f0 : ffun z7 = true := by decide +kernel
theorem f1 : ffun o7 = false := by decide +kernel
theorem compl : ∀ x : Fin 7 → Bool, gfun x = !(ffun x) := by decide +kernel

theorem no_not (gs : List Gate) (o : ℕ) (h1 : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : False := by
  have m := (mono_fold gs h1 (List.ofFn z7) (List.ofFn o7) (by simp) (low7 o7)).2 o
  have m2 := m ((he z7).trans f0)
  exact Bool.noConfusion (((he o7).trans f1).symm.trans m2)

theorem one_not (p q : List Gate) (g : Gate) (o : ℕ) (hn : g.op = GateOp.not)
    (h1 : ∀ g ∈ p, g.op = GateOp.and ∨ g.op = GateOp.or) (h2 : ∀ g ∈ q, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨p ++ g :: q, o⟩ (List.ofFn x) = ffun x) :
    ∃ i, ∀ x : Fin 7 → Bool, Circuit.eval ⟨p, i⟩ (List.ofFn x) = gfun x := by
  let W1 : (Fin 7 → Bool) → List Bool := fun x => p.foldl wst (List.ofFn x)
  let U : (Fin 7 → Bool) → Bool := fun x => (g.inputs.map fun i => (W1 x).getD i false).headD false
  let H : (Fin 7 → Bool) → Bool → Bool := fun x b => (q.foldl wst (W1 x ++ [b])).getD o false
  have hH : ∀ x, ffun x = H x (!(U x)) := by
    intro x
    rw [← he x]
    change ((p ++ g :: q).foldl wst (List.ofFn x)).getD o false = _
    rw [List.foldl_append, List.foldl_cons]
    change (q.foldl wst (W1 x ++ [g.op.eval (g.inputs.map fun i => (W1 x).getD i false)])).getD o false = _
    rw [hn]
    rfl
  have mW : ∀ x y : Fin 7 → Bool, (∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true) →
      (W1 x).length = (W1 y).length ∧ ∀ i, (W1 x).getD i false = true → (W1 y).getD i false = true :=
    fun x y h => mono_fold p h1 _ _ (by simp) h
  have mH : ∀ x y : Fin 7 → Bool, (∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true) →
      ∀ b, H x b = true → H y b = true := by
    intro x y h b
    have m := mW x y h
    exact (mono_fold q h2 _ _ (by simp [m.1]) (mono_step _ _ m.1 m.2 b b id)).2 o
  have mU : ∀ x y : Fin 7 → Bool, (∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true) →
      U x = true → U y = true := by
    intro x y h
    have m := mW x y h
    change (g.inputs.map fun i => (W1 x).getD i false).headD false = true → (g.inputs.map fun i => (W1 y).getD i false).headD false = true
    cases g.inputs with
    | nil => exact id
    | cons a l => exact m.2 a
  have key : ∀ x, U x = !(ffun x) := by
    intro x
    cases hu : U x
    · cases hf : ffun x
      · exfalso
        have u0 : U z7 = false := by
          cases h : U z7
          · rfl
          · exact absurd (mU z7 x (low7 x) h) (by simp [hu])
        have a : H z7 true = true := by
          have t := hH z7
          rw [f0, u0] at t
          exact t.symm
        have b := mH z7 x (low7 x) true a
        have c := hH x
        rw [hu, hf] at c
        exact Bool.noConfusion (c.trans b)
      · rfl
    · cases hf : ffun x
      · rfl
      · exfalso
        have u1 : U o7 = true := mU x o7 (high7 x) hu
        have a := hH x
        rw [hu, hf] at a
        have b := mH x o7 (high7 x) false a.symm
        have c := hH o7
        rw [f1, u1] at c
        exact Bool.noConfusion (c.trans b)
  cases hi : g.inputs with
  | nil =>
    exfalso
    have a := key z7
    have b : U z7 = false := by
      change (g.inputs.map fun i => (W1 z7).getD i false).headD false = false
      rw [hi]; rfl
    have c := key o7
    have d : U o7 = false := by
      change (g.inputs.map fun i => (W1 o7).getD i false).headD false = false
      rw [hi]; rfl
    rw [d, f1] at c
    exact Bool.noConfusion c
  | cons i l =>
    refine ⟨i, fun x => ?_⟩
    have a := key x
    have b : U x = (W1 x).getD i false := by
      change (g.inputs.map fun i => (W1 x).getD i false).headD false = _
      rw [hi]; rfl
    rw [compl x, ← a, b]
    rfl

theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 13 ≤ gs.length := by
  have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
    obtain ⟨k,hk,run⟩ := physicalN ⟨gs, o⟩ hg (fun x => by rw [he x, compl x, Bool.not_not])
    by_contra! small
    exact excludes b9_L k (lt_of_le_of_lt hk small) run
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hn
    obtain ⟨p, q, rfl⟩ := List.append_of_mem mem
    have e : (p ++ g :: q).countP (fun q => !isNot q) = p.countP (fun q => !isNot q) + q.countP (fun q => !isNot q) := by
      simp [List.countP_append, List.countP_cons, isNotOf g op]
    have l : (p ++ g :: q).length = p.length + q.length + 1 := by simp; omega
    have lp := List.countP_le_length (p := fun g => !isNot g) (l := p)
    have lq := List.countP_le_length (p := fun g => !isNot g) (l := q)
    by_cases hp : ∃ g ∈ p, g.op = GateOp.not
    · have := bc_lt p hp
      omega
    by_cases hq : ∃ g ∈ q, g.op = GateOp.not
    · have := bc_lt q hq
      omega
    have gp : ∀ i, FanInTwo ⟨p, i⟩ := fun i g m => hg g (by simp [m])
    have gq : FanInTwo ⟨q, 0⟩ := fun g m => hg g (by simp [m])
    have np := no_nots p 0 (gp 0) hp
    obtain ⟨i, hi⟩ := one_not p q g o op np (no_nots q 0 gq hq) he
    have := mono_low p i (gp i) np hi
    omega
  · exact (no_not gs o (no_nots gs o hg hn) he).elim

end PEqualNP.Outside.V_meta_97352__k13

theorem PEqualNP.Outside.V_meta_97352__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7098302631340758335037290112710309751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7098302631340758335037290112710309751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_97352__k13.wg, 19⟩, PEqualNP.Outside.V_meta_97352__k13.wfits, by decide, fun x => PEqualNP.Outside.V_meta_97352__k13.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_97352__k13.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
