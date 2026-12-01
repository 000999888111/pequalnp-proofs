import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_121572.SmallBody
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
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

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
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

abbrev Row := Fin 512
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

def inputs : List Sig := [((((((((((8938 * 1000000000000000 + 538619961731399) * 1000000000000000 + 716016665470564) * 1000000000000000 + 84986243880394) * 1000000000000000 + 928918482374295) * 1000000000000000 + 814509353382364) * 1000000000000000 + 651201249532111) * 1000000000000000 + 268951793354572) * 1000000000000000 + 124324033902502) * 1000000000000000 + 588541297713297) * 1000000000000000 + 622432670722730),((((((((((10726 * 1000000000000000 + 246343954077679) * 1000000000000000 + 659219998564676) * 1000000000000000 + 901983492656473) * 1000000000000000 + 914702178849154) * 1000000000000000 + 977411224058837) * 1000000000000000 + 581441499438533) * 1000000000000000 + 522742152025486) * 1000000000000000 + 549188840683003) * 1000000000000000 + 106249557255957) * 1000000000000000 + 146919204867276),((((((((((12619 * 1000000000000000 + 113345828326681) * 1000000000000000 + 952023527723149) * 1000000000000000 + 296451167831145) * 1000000000000000 + 782002563351947) * 1000000000000000 + 32248498892750) * 1000000000000000 + 95813528751215) * 1000000000000000 + 909108414147631) * 1000000000000000 + 234339812568238) * 1000000000000000 + 948528890889361) * 1000000000000000 + 349316711608560),((((((((((13355 * 1000000000000000 + 637471071225126) * 1000000000000000 + 423931515722554) * 1000000000000000 + 897411352724014) * 1000000000000000 + 212858744092333) * 1000000000000000 + 45803858750303) * 1000000000000000 + 603351283347590) * 1000000000000000 + 378511628981150) * 1000000000000000 + 567083381395178) * 1000000000000000 + 964979993470452) * 1000000000000000 + 478654262869760),((((((((((13407 * 1000000000000000 + 603346151304507) * 1000000000000000 + 647333602124270) * 1000000000000000 + 744930157291580) * 1000000000000000 + 986197148043437) * 1000000000000000 + 687863763597662) * 1000000000000000 + 2711256755796) * 1000000000000000 + 972443613438635) * 1000000000000000 + 551055889478487) * 1000000000000000 + 182262900810351) * 1000000000000000 + 549134401372160),((((((((((13407 * 1000000000000000 + 807926820848549) * 1000000000000000 + 984871490950625) * 1000000000000000 + 460264621687587) * 1000000000000000 + 329935306297008) * 1000000000000000 + 442977448960781) * 1000000000000000 + 863686381587396) * 1000000000000000 + 241115434734742) * 1000000000000000 + 314166555940848) * 1000000000000000 + 600484775015044) * 1000000000000000 + 616064818216960),((((((((((13407 * 1000000000000000 + 807929942597098) * 1000000000000000 + 847186273910239) * 1000000000000000 + 236969444018900) * 1000000000000000 + 783322580063136) * 1000000000000000 + 98668673514857) * 1000000000000000 + 287274768220802) * 1000000000000000 + 268387129003177) * 1000000000000000 + 701362428774192) * 1000000000000000 + 761570871467260) * 1000000000000000 + 109520434626560),((((((((((13407 * 1000000000000000 + 807929942597099) * 1000000000000000 + 574024998205846) * 1000000000000000 + 127439963814395) * 1000000000000000 + 998898511282403) * 1000000000000000 + 621620416268583) * 1000000000000000 + 29620646167694) * 1000000000000000 + 378705270794824) * 1000000000000000 + 322841769944638) * 1000000000000000 + 336182637648515) * 1000000000000000 + 27502377205760),((((((((((13407 * 1000000000000000 + 807929942597099) * 1000000000000000 + 574024998205846) * 1000000000000000 + 127479365820592) * 1000000000000000 + 393377723561443) * 1000000000000000 + 721764030073431) * 1000000000000000 + 184712636981971) * 1000000000000000 + 479856705023170) * 1000000000000000 + 278632780869088) * 1000000000000000 + 242247907112362) * 1000000000000000 + 425735876444160)]
def graph : Sig := ((((((((((13407 * 1000000000000000 + 807929942597098) * 1000000000000000 + 847175182385266) * 1000000000000000 + 347935991601318) * 1000000000000000 + 716667802031530) * 1000000000000000 + 811281669331797) * 1000000000000000 + 694785620941625) * 1000000000000000 + 468235890287455) * 1000000000000000 + 436801377888081) * 1000000000000000 + 244697466343076) * 1000000000000000 + 577891436112384)
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
 (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 3 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6)
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl

theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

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

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega

abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩

def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
 (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => ((((((((726838724295606 * 1000000000000000 + 890588725814084) * 1000000000000000 + 399013568056387) * 1000000000000000 + 823382584169080) * 1000000000000000 + 752246511603091) * 1000000000000000 + 378769339537499) * 1000000000000000 + 843825263836454) * 1000000000000000 + 776755850775885) * 1000000000000000 + 168074347773953)
  | 1 => (((((((39402006196 * 1000000000000000 + 394479212279040) * 1000000000000000 + 100143613805195) * 1000000000000000 + 531359702762863) * 1000000000000000 + 371864389254409) * 1000000000000000 + 679350820878446) * 1000000000000000 + 827757387836599) * 1000000000000000 + 421972888158209)
  | 2 => ((((((2135987 * 1000000000000000 + 35920910082510) * 1000000000000000 + 813795406868310) * 1000000000000000 + 26275507365340) * 1000000000000000 + 677800311592487) * 1000000000000000 + 860289820116580) * 1000000000000000 + 774948926128129)
  | 3 => (((((115 * 1000000000000000 + 792089237316195) * 1000000000000000 + 423570985008687) * 1000000000000000 + 907853269984665) * 1000000000000000 + 640564039457584) * 1000000000000000 + 7913129639937)
  | 4 => (((6277101735386 * 1000000000000000 + 680764176071790) * 1000000000000000 + 128604879584176) * 1000000000000000 + 795969512275969)
  | 5 => ((340282366 * 1000000000000000 + 920938463463374) * 1000000000000000 + 607431768211457)
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he

def essOK (m hints : Nat) : Bool :=
  let xs := graphPairs m hints
  properB (graphGoal m) && checkEssential (graphGoal m) (vars m) xs && (xs.map Prod.fst == vars m)
theorem plain_low {u} {m hints cap : Nat} (ok : essOK m hints = true)
    (a : Impossible u (graphGoal m) cap (vars m).toFinset) : Lower u (vars m) (graphGoal m) (cap+1) := by
  simp only [essOK,Bool.and_eq_true,beq_iff_eq] at ok
  apply lower_impossible (proper_of _ ok.1.1) (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 _ a
  intro v hv
  apply essential_ok ok.1.2 v
  rw [ok.2]
  exact List.mem_toFinset.mpr hv

def target (x : Fin 7 → Bool) : Bool := decide (∃ i < ([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [16, 14]⟩, ⟨.or, [18, 17]⟩], 19⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 7 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 13 := rfl

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim

def sevenInputs : List Sig := vars 127
def sampleSeven (r : Row) (i : Fin 7) : Bool := bit r (sevenInputs.getD i.val zero)
theorem sevenList : List.ofFn (fun i : Fin 7 => sevenInputs.getD i.val zero) = sevenInputs := rfl
theorem sevenSampled (r : Row) : List.ofFn (sampleSeven r) = sevenInputs.map (bit r) := by
  rw [←sevenList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sevenTable : ∀ r : Row, bit r graph = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 7) : Row := Fin.ofNat 512 (1 <<< ([3, 4, 5, 0, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 7) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 4, 5, 0, 0, 0, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 7, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 7, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : sevenInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sevenInputs) : ∃ i : Fin 7, sevenInputs.getD i.val zero = a := by
    rw [←sevenList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sevenInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sevenInputs (sevenInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allSevenRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allSevenRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩

theorem replaceShort
    (lower : Impossible true graph 11 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 7 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 7 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 13 ≤ gates.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,(by simpa only [witnessSize] using big),witnessCorrect⟩
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates,o,noNotReuse fit mono,Nat.le_refl _,correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot,hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨k,hk,run⟩ := physicalSigned (Circuit.mk gates o) legal correct
  change k ≤ gates.countP (fun q => !isNot q) at hk
  exact (lower k (by omega) run).elim

def paidSliceChoices (d : Sig) (pool : List Sig) : List Choice → List Choice
  | [] => []
  | c :: hist =>
    if availableB true d pool (choiceVal c) then paidSliceChoices d pool hist
    else c :: paidSliceChoices d (choiceVal c :: pool) hist

def zeroSliceOK (m s : Nat) : Bool :=
  let fixed := m - s
  let moves := fixRows fixed 0
  properB (graphGoal s) && (movedWord moves (subcube fixed 0) == one &&
    checkMap moves (vars m) (graphGoal m) (vars s) (graphGoal s))

theorem zeroSlice_sound {m s l} (ok : zeroSliceOK m s = true)
    (prior : Lower true (vars s) (graphGoal s) l) :
    Slice true (vars m) (graphGoal m) (subcube (m - s) 0) l := by
  simp only [zeroSliceOK, Bool.and_eq_true, beq_iff_eq] at ok
  exact slice_correct ok.2.2 ok.2.1 (proper_of _ ok.1) prior

def mixedPairs (support hints : Nat) : List (Sig × Row × Row) :=
  (selected support).map fun (i, w) =>
    let j := (hints >>> (4 * i)) &&& 15
    let r : Nat := if j < 9 then 1 <<< j else 0
    (w, Fin.ofNat 512 r, Fin.ofNat 512 (r ||| (1 <<< i)))

def mixedColumnOK (m z o q support hints L base : Nat) : Bool :=
  let ms := fixRows z o
  let free := colFree m z o
  let G := movedWord ms (graphGoal m)
  let xs := mixedPairs support hints
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (vars m) (graphGoal m) (vars free) G &&
    (movedWord ms (subcube z o) == one) &&
    (if q = 0 then checkEssential G (vars free) xs && decide (L ≤ count - 1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (vars free) (vars q) (graphGoal q) xs &&
       decide (L ≤ base + count))

theorem mixedColumn_sound {m z o q support hints L base : Nat}
    (prior : Lower true (vars q) (graphGoal q) base)
    (ok : mixedColumnOK m z o q support hints L base = true) :
    Slice true (vars m) (graphGoal m) (subcube z o) L := by
  let ms := fixRows z o
  let free := colFree m z o
  let G := movedWord ms (graphGoal m)
  let xs := mixedPairs support hints
  change (((properB G && checkMap ms (vars m) (graphGoal m) (vars free) G) &&
    (movedWord ms (subcube z o) == one)) && _) = true at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have h := ok.2
  by_cases hq : q = 0
  · simp only [hq, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.trans (lower_count (proper_of _ ok.1.1.1) xs h.1 p bank hr ha)
  · simp only [hq, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.trans (lift_ok h.1.2 (proper_of _ ok.1.1.1) (proper_of _ h.1.1) prior p bank hr ha)

theorem mixedBaseZero : Lower true (vars 0) (graphGoal 0) 0 :=
  fun _ _ _ _ => Nat.zero_le _

abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he

abbrev Bits := BitVec 1024
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 1024 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 1024 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 1024 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 1024 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 1024) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 1024) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
 (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 1024) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 1024) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide)]
abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 1024 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 1024) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 1024 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

def compactNext (path : Nat) (ws : List Decor) (hist : List Choice) :
    List Decor × List Choice :=
  let a := ws.getD (path &&& 31) defaultDecor
  let b := ws.getD ((path >>> 5) &&& 31) defaultDecor
  let d := (path >>> 10) &&& 3
  (ws ++ [dbin d a b], hist ++ [(d, a.1, b.1)])

def walkCompact : Nat → Nat → List Decor → List Choice → List Decor × List Choice
  | 0, _, ws, hist => (ws, hist)
  | depth + 1, path, ws, hist =>
    let next := compactNext path ws hist
    walkCompact depth (path >>> 12) next.1 next.2

theorem walkCompact_faithful (depth path : Nat) (ws : List Decor) (hist : List Choice)
    {r s} (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ (walkCompact depth path ws hist).1, faithful r s v := by
  induction depth generalizing path ws hist with
  | zero => exact base
  | succ depth ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hb | hz
    · exact base _ hb
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def rowWires : List Decor → Nat → List Decor
  | [], _ => []
  | v :: bank, mask =>
    if mask.testBit 0 then v :: rowWires bank (mask >>> 1)
    else rowWires bank (mask >>> 1)

theorem rowWires_faithful (bank : List Decor) (mask : Nat) {r s}
    (base : ∀ v ∈ bank, faithful r s v) :
    ∀ v ∈ rowWires bank mask, faithful r s v := by
  induction bank generalizing mask with
  | nil => simp [rowWires]
  | cons v bank ih =>
    have hv := List.forall_mem_cons.mp base
    unfold rowWires
    split
    · exact List.forall_mem_cons.mpr ⟨hv.1, ih _ hv.2⟩
    · exact ih _ hv.2

def compactPool (m : Nat) (domain : Sig × Nat) (hist : List Choice) : Option BoundPool :=
  materialize true (vars m) (paidSliceChoices domain.1 (vars m) hist) domain.1 domain.2

theorem compactPool_sound {m : Nat} {domain : Sig × Nat} {hist : List Choice} {pool : BoundPool}
    (slice : Slice true (vars m) (graphGoal m) domain.1 domain.2)
    (ok : compactPool m domain hist = some pool) :
    ValidPool true (vars m) (graphGoal m) pool :=
  materialize_sound slice ok

abbrev CompactGrid := Nat × Nat × (Nat → Bits) × (Nat → Bits)
def CompactGrid.mask (g : CompactGrid) := g.1
def CompactGrid.top (g : CompactGrid) := g.2.1
def CompactGrid.pos (g : CompactGrid) := g.2.2.1
def CompactGrid.neg (g : CompactGrid) := g.2.2.2

abbrev CompactTable := (Nat → Nat) × (Nat → Nat → Nat) × (Nat → Nat → Nat) ×
  (Nat → Nat → List Nat) × (Nat → Nat → List Nat)
def CompactTable.count (t : CompactTable) := t.1
def CompactTable.path (t : CompactTable) := t.2.1
def CompactTable.live (t : CompactTable) := t.2.2.1
def CompactTable.picks (t : CompactTable) := t.2.2.2.1
def CompactTable.bucket (t : CompactTable) := t.2.2.2.2

def chartAt (g : CompactGrid) (t : CompactTable) (k i : Nat) :=
  let bank := walkCompact (g.top-k) (t.path k i) (rawDecor g.mask g.pos g.neg) []
  (rowWires bank.1 (t.live k i), bank.2)

def wordsAt (g : CompactGrid) (t : CompactTable) (k i : Nat) :=
  (chartAt g t k i).1.map Prod.fst

abbrev Domains := Array (Sig × Nat)
abbrev Perms := Array (List Nat)

def selectedHistory : List Choice → Nat → List Choice
  | [], _ => []
  | a :: rest, mask =>
    if mask.testBit 0 then a :: selectedHistory rest (mask >>> 1)
    else selectedHistory rest (mask >>> 1)

def poolList (m : Nat) (dom : Domains) (h : List Choice) (picks : List Nat) :=
  picks.filterMap (fun j => dom[j % dom.size]?.bind (fun d => compactPool m d (selectedHistory h (j / dom.size))))

theorem poolList_valid {m dom h picks} (valid : ∀ d ∈ dom, Slice true (vars m) (graphGoal m) d.1 d.2) :
    ∀ pool ∈ poolList m dom h picks, ValidPool true (vars m) (graphGoal m) pool := by
  intro pool hp
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hp
  cases e : dom[j % dom.size]? with
  | none => simp [e] at hj
  | some d =>
    simp only [e,Option.bind_some] at hj
    exact compactPool_sound (valid d (Array.mem_of_getElem? e)) hj

def applySwaps : List Nat → List Sig → List Sig
  | [], xs => xs
  | p::ps,xs => xs.map (movedWord ((p::ps).map swapRows))

theorem applySwaps_valid {T k xs} {p : List Nat}
    (ok : autoOK T (p.map swapRows).reverse = true)
    (ih : Impossible true T k (List.toFinset xs)) :
    Impossible true T k (applySwaps p xs).toFinset := by
  cases p with
  | nil => exact ih
  | cons a p =>
    have := rotate_excluded ih (((a::p).map swapRows).reverse) ok
    simpa only [List.reverse_reverse,applySwaps] using this

def linkedCandidates (g : CompactGrid) (t : CompactTable) (perms : Perms) (k tag : Nat) :=
  (t.bucket k tag).filterMap (fun code =>
    let name := code / perms.size
    if name < t.count k then
      perms[code % perms.size]?.map (fun swaps => applySwaps swaps (wordsAt g t k name))
    else none)

theorem linkedCandidates_valid {g t perms k}
    (autos : ∀ p ∈ perms, autoOK (graphGoal g.mask) (p.map swapRows).reverse = true)
    (prev : ∀ i < t.count k, Impossible true (graphGoal g.mask) k (wordsAt g t k i).toFinset) :
    ∀ tag xs, xs ∈ linkedCandidates g t perms k tag → Impossible true (graphGoal g.mask) k xs.toFinset := by
  intro tag xs hx
  obtain ⟨code,_,he⟩ := List.mem_filterMap.mp hx
  dsimp only at he
  split at he
  next small =>
    cases eq : perms[code % perms.size]? with
    | none => simp [eq] at he
    | some p =>
      simp only [eq,Option.map_some,Option.some.injEq] at he
      subst xs
      exact applySwaps_valid (autos p (Array.mem_of_getElem? eq)) (prev _ small)
  next => contradiction

theorem cachedLiveSize {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

abbrev NodePool := BoundPool × List Sig × List Sig × Nat

def cacheOnePool (u : Bool) (front : List Sig) (p : BoundPool) : NodePool :=
  (p, front.filter (fun a => !(availableB u p.domain p.wires a)),
    p.wires.map (masked p.domain), front.countP (isMaskedConstant p.domain))

def maskedAvailable (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) : Bool :=
  let m := masked d a
  m == zero || m == d || pool.any (fun v => v==m) ||
    (u && (let c := masked d (neg a); pool.any (fun v => v==c)))

def cachedPoolCut (u : Bool) (a : NodePool) (k : Nat) (rest : List Sig) (op : Choice) : Bool :=
  let (c,missing,bank,maxCon) := a
  if c.bound + maxCon + 1 ≤ k + c.paid then false else
  let z := choiceVal op
  let con := c.bound + (z::rest).countP (isMaskedConstant c.domain)
  if con ≤ k+c.paid then false else
  let extra := !(maskedAvailable u c.domain bank z)
  (decide (k+c.paid+extra.toNat < con) &&
   missing.all (fun w => !(rest.contains w))) &&
    (!extra || (allowedB u op.1 && (!missing.contains op.2.1 && !missing.contains op.2.2)))

theorem cachedCut_ok {u p k rest op front}
    (sub : ∀ w ∈ rest, w ∈ front) (ha : op.2.1 ∈ front) (hb : op.2.2 ∈ front)
    (ok : cachedPoolCut u (cacheOnePool u front p) k rest op = true) :
    scalarPoolCut u p k rest op = true := by
  let miss := front.filter (fun a => !(availableB u p.domain p.wires a))
  let extra := !(availableB u p.domain p.wires (choiceVal op))
  have know (w) (hm : w ∈ front) (hn : w ∉ miss) : availableB u p.domain p.wires w = true := by
    by_contra h
    apply hn
    apply List.mem_filter.mpr
    exact ⟨hm, by simpa using h⟩
  dsimp only [cachedPoolCut, cacheOnePool] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  change ((_ && miss.all (fun w => !(rest.contains w))) &&
    (!extra || (allowedB u op.1 && (!miss.contains op.2.1 && !miss.contains op.2.2)))) = true at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
  change ((_ && rest.all (availableB u p.domain p.wires)) && (!extra || choiceOK u p.domain p.wires op)) = true
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true]
  refine ⟨⟨ok.1.1, ?_⟩, ?_⟩
  · intro w hw
    apply know w (sub w hw)
    intro no
    have contra := ok.1.2 w no
    simpa [hw] using contra
  · rcases ok.2 with h | ⟨allowed, ah, bh⟩
    · exact Or.inl h
    · right
      simp only [choiceOK, Bool.and_eq_true]
      exact ⟨allowed, know _ ha (by simpa using ah), know _ hb (by simpa using bh)⟩

def cachedClose (u : Bool) (pools : List NodePool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) : Bool :=
  pools.any (fun p => cachedPoolCut u p k rest op) ||
    (let ws := choiceVal op::rest; (links (keySet ws)).any (sameWords ws))

theorem cachedClose_sound {u raw T} {pools : List BoundPool} {links k rest op front}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op::rest).Nodup)
    (sub : ∀ w ∈ rest, w ∈ front) (ha : op.2.1 ∈ front) (hb : op.2.2 ∈ front)
    (ok : cachedClose u (pools.map (cacheOnePool u front)) links k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  simp only [cachedClose,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with ⟨c,hc,cut⟩ | ⟨w,hw,eq⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact scalarPoolCut_sound (pValid p hp) nd (cachedCut_ok sub ha hb cut)
  · rw [sameWords_sound eq]
    exact lValid _ _ hw

abbrev cached_NodeContext := Nat × Nat × List Decor × CovPair × List NodePool × (Nat → List (List Sig))
def cached_evalMove (c : cached_NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 1024 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      cachedClose cov.2 pools links (cap-1) rest (movedChoice op a b)

def cached_moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem cached_evalMove_sound {u raw T r s ws} {pools : List BoundPool} {links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : cached_evalMove (cap,ws.length,ws,preCov u ws,pools.map (cacheOnePool u (ws.map Prod.fst)),links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (cached_moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := cachedLiveSize h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold cached_evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 1024) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 1024 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact cachedClose_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc (sub.map _).subset (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) test k hk h

def cached_testPair (ctx : cached_NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := cached_evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def cached_opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem cached_opsOf_mem {u d} (h : allowed u d) : d ∈ cached_opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [cached_opsOf]
  · cases u <;> simp [cached_opsOf]
  · simp [cached_opsOf]
  · simp [cached_opsOf]
def cached_testRow (ctx : cached_NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (cached_opsOf ctx.2.2.2.1.2).all (cached_testPair ctx a b))
def cached_testAll (ctx : cached_NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => cached_testRow ctx a bs && cached_testAll ctx bs

theorem cached_all_binary {ctx ws} (h : cached_testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → cached_testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → cached_testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [cached_testAll,Bool.and_eq_true,cached_testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (cached_opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (cached_opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem cached_testPair_at {ctx a b d} (h : cached_testPair ctx a b d = true) (ka kb : Bool) :
    cached_evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [cached_testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem cached_keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem cached_mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem cached_unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem cached_kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,cached_mem_delone wn,cached_mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (cached_unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (cached_unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem cached_binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (cached_moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [cached_moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    cached_kept_value nd ha hb,cached_keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem cached_childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    cached_keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem cached_node_sound {u raw T r s ws} {pools : List BoundPool} {links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : cached_testAll (cap,ws.length,ws,preCov u ws,pools.map (cacheOnePool u (ws.map Prod.fst)),links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : cached_testPair (cap,ws.length,ws,preCov u ws,pools.map (cacheOnePool u (ws.map Prod.fst)),links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←cached_binary_front nd aa bb ne']
    exact cached_evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (cached_testPair_at test ka kb)
  rcases cached_all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [cached_childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)

def compactNode (g : CompactGrid) (t : CompactTable) (dom : Domains) (perms : Perms) (k i : Nat) : Bool :=
  let state := chartAt g t k i
  let ws := state.1
  let words := ws.map Prod.fst
  let pools := poolList g.mask dom state.2 (t.picks k i)
  let links := linkedCandidates g t perms (k-1)
  decide words.Nodup && (!(words.contains (graphGoal g.mask)) &&
    (if k=0 then true else cached_testAll (k,ws.length,ws,preCov true ws,pools.map (cacheOnePool true words),links) ws))

theorem compactNode_sound {g t dom perms k i}
    (pairs : properPairs (graphGoal g.mask) (asRow g.pos) (asRow g.neg))
    (valid : ∀ d ∈ dom, Slice true (vars g.mask) (graphGoal g.mask) d.1 d.2)
    (autos : ∀ p ∈ perms, autoOK (graphGoal g.mask) (p.map swapRows).reverse = true)
    (prev : 0 < k → ∀ j < t.count (k-1),
      Impossible true (graphGoal g.mask) (k-1) (wordsAt g t (k-1) j).toFinset)
    (check : compactNode g t dom perms k i = true) :
    Impossible true (graphGoal g.mask) k (wordsAt g t k i).toFinset := by
  simp only [compactNode,Bool.and_eq_true,decide_eq_true_eq] at check
  have out : graphGoal g.mask ∉ wordsAt g t k i := by simpa [wordsAt] using check.2.1
  by_cases hz : k=0
  · subst k
    intro n hn run
    obtain rfl : n = 0 := by omega
    exact out (List.mem_toFinset.mp (run.1.symm ▸ Finset.mem_singleton_self _))
  · have f : ∀ v ∈ (chartAt g t k i).1, faithful (asRow g.pos) (asRow g.neg) v :=
      rowWires_faithful _ (t.live k i) (walkCompact_faithful (g.top-k) (t.path k i)
        (rawDecor g.mask g.pos g.neg) [] (raw_faithful g.mask g.pos g.neg))
    apply cached_node_sound pairs f check.1 out (poolList_valid valid) (linkedCandidates_valid autos (prev (by omega)))
    simpa only [hz,ite_false] using check.2.2

def chartBlock (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && chartBlock test start n

theorem chartBlock_at {test start n} (ok : chartBlock test start n = true) (i)
    (a : start ≤ i) (b : i < start+n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [chartBlock,Bool.and_eq_true] at ok
    by_cases h : i=start+n
    · simpa only [h] using ok.1
    · exact ih ok.2 (by omega)

theorem chartBlock_join {test start a b}
    (left : chartBlock test start a = true) (right : chartBlock test (start+a) b = true) :
    chartBlock test start (a+b) = true := by
  induction b with
  | zero => simpa using left
  | succ b ih =>
    simp only [chartBlock,Bool.and_eq_true] at right
    simp only [Nat.add_succ,chartBlock,Bool.and_eq_true]
    constructor
    · change test (start + (a+b)) = true
      rw [← Nat.add_assoc]
      exact right.1
    · exact ih right.2

theorem compactAll {g t dom perms}
    (pairs : properPairs (graphGoal g.mask) (asRow g.pos) (asRow g.neg))
    (valid : ∀ d ∈ dom, Slice true (vars g.mask) (graphGoal g.mask) d.1 d.2)
    (autos : ∀ p ∈ perms, autoOK (graphGoal g.mask) (p.map swapRows).reverse = true)
    (blocks : ∀ k ≤ g.top, chartBlock (compactNode g t dom perms k) 0 (t.count k) = true) :
    ∀ k ≤ g.top, ∀ i < t.count k, Impossible true (graphGoal g.mask) k (wordsAt g t k i).toFinset := by
  intro k
  induction k with
  | zero =>
    intro h i hi
    exact compactNode_sound pairs valid autos (by omega) (chartBlock_at (blocks 0 h) i (by omega) (by simpa using hi))
  | succ k ih =>
    intro h i hi
    exact compactNode_sound pairs valid autos (fun _ => ih (by omega)) (chartBlock_at (blocks _ h) i (by omega) (by simpa using hi))

theorem compactPairs {g : CompactGrid}
    (yes : liftGoal g.mask g.pos = BitVec.allOnes 1024) (no : liftGoal g.mask g.neg = 0) :
    properPairs (graphGoal g.mask) (asRow g.pos) (asRow g.neg) := by
  intro i
  constructor
  · rw [bit_liftGoal,yes,BitVec.getLsbD_allOnes]
    exact decide_eq_true i.isLt
  · rw [bit_liftGoal,no]
    simp

abbrev SliceSpec := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def specDomain (s : SliceSpec) : Sig × Nat :=
  (subcube s.1 s.2.1, s.2.2.2.2.2.1)

def certifiesSlice (m : Nat) (earlier : List (Nat × Nat)) (s : SliceSpec) : Bool :=
  let (z,o,q,support,hints,L,base) := s
  ((q == 0 && base == 0) || earlier.contains (q,base)) &&
    ((z == m-q && o == 0 && L == base && zeroSliceOK m q) ||
      mixedColumnOK m z o q support hints L base)

theorem certifiesSlice_sound {m earlier s}
    (prior : ∀ e ∈ earlier, Lower true (vars e.1) (graphGoal e.1) e.2)
    (ok : certifiesSlice m earlier s = true) :
    Slice true (vars m) (graphGoal m) (specDomain s).1 (specDomain s).2 := by
  obtain ⟨z,o,q,support,hints,L,base⟩ := s
  simp only [certifiesSlice,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.contains_eq_mem,decide_eq_true_eq] at ok
  have lower : Lower true (vars q) (graphGoal q) base := by
    rcases ok.1 with ⟨rfl,rfl⟩ | he
    · exact mixedBaseZero
    · exact prior (q,base) he
  rcases ok.2 with ⟨⟨⟨rfl,rfl⟩,rfl⟩,h⟩ | h
  · exact zeroSlice_sound h lower
  · exact mixedColumn_sound lower h

theorem compactDomains_valid {m earlier specs ds}
    (prior : ∀ e ∈ earlier, Lower true (vars e.1) (graphGoal e.1) e.2)
    (ok : List.all specs (certifiesSlice m earlier) = true)
    (matchDs : (specs.map specDomain).toArray = ds) :
    ∀ d ∈ ds, Slice true (vars m) (graphGoal m) d.1 d.2 := by
  subst ds
  intro d hd
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hd)
  exact certifiesSlice_sound prior (List.all_eq_true.mp ok _ hs)

theorem compactAutos_valid {T : Sig} {ps : Perms}
    (ok : ps.toList.all (fun p => autoOK T (p.map swapRows).reverse) = true) :
    ∀ p ∈ ps, autoOK T (p.map swapRows).reverse = true := by
  intro p hp
  exact List.all_eq_true.mp ok _ (Array.mem_toList_iff.mpr hp)

theorem compactRoot {g t dom perms}
    (pairs : properPairs (graphGoal g.mask) (asRow g.pos) (asRow g.neg))
    (valid : ∀ d ∈ dom, Slice true (vars g.mask) (graphGoal g.mask) d.1 d.2)
    (autos : ∀ p ∈ perms, autoOK (graphGoal g.mask) (p.map swapRows).reverse = true)
    (blocks : ∀ k ≤ g.top, chartBlock (compactNode g t dom perms k) 0 (t.count k) = true)
    (existsRoot : 0 < t.count g.top)
    (root : wordsAt g t g.top 0 = vars g.mask) :
    Impossible true (graphGoal g.mask) g.top (vars g.mask).toFinset := by
  rw [←root]
  exact compactAll pairs valid autos blocks _ (Nat.le_refl _) 0 existsRoot
def readCompactBits (table : Nat → Nat) (start width : Nat) : Nat :=
  let i := start / 4096
  let j := start % 4096
  let low := table i >>> j
  let result := if j + width ≤ 4096 then low else low ||| (table (i+1) <<< (4096-j))
  result &&& ((1 <<< width)-1)

def compactIDsFromBits (bits width : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (bits &&& ((1 <<< width)-1)) :: compactIDsFromBits (bits >>> width) width n

def samplesP25 : Nat → Bits
  | 0 => 0xbfae
  | 3 => ~~~(0x1128 : Bits)
  | 4 => ~~~(0x2086 : Bits)
  | _ => 0

def samplesQ25 : Nat → Bits
  | 0 => 0x420a
  | 3 => ~~~(0xebfa : Bits)
  | 4 => 0x2830
  | _ => 0

def compactPerms25 : Array (List Nat) := ([[], [67], [48], [48, 67], [64, 67], [64]] : List (List Nat)).toArray

def compactDomains25 : Array (Sig × Nat) := ([] : List (Sig × Nat)).toArray

def compactWords25 : Nat → Nat
  | 0 => 0x7
  | _ => 0

def compactCount25 (k : Nat) : Nat := match k with
  | 3 => 1
  | _ => 0

def compactPath25 (k : Nat) (i : Nat) : Nat := match k with
  | 3 => 0
  | _ => 0

def compactLive25 (k : Nat) (i : Nat) : Nat := match k with
  | 3 => readCompactBits compactWords25 (0 + 3*i) 3
  | _ => 0

def compactPoolIDs25 (k : Nat) (i : Nat) : List Nat := match k with
  | 3 => let v := readCompactBits compactWords25 (3 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords25 (3 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket25 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP27 : Nat → Bits
  | 0 => 0x5ef9f1efddbe0e9a
  | 1 => 0x6cfe360dafc07f24
  | 3 => ~~~(0x6003741843078b4 : Bits)
  | 4 => ~~~(0x80800a0098e060a : Bits)
  | _ => 0

def samplesQ27 : Nat → Bits
  | 0 => 0x21224a0414921a12
  | 1 => 0x1382d13c8a16bf04
  | 3 => ~~~(0x79bf6bb7bebb5af6 : Bits)
  | 4 => 0x8100083200000e0
  | _ => 0

def compactPerms27 : Array (List Nat) := ([[], [48]] : List (List Nat)).toArray

def compactDomains27 : Array (Sig × Nat) := ([(subcube 2 0, 4)] : List (Sig × Nat)).toArray

def compactWords27 : Nat → Nat
  | 0 => 0x4f
  | _ => 0

def compactCount27 (k : Nat) : Nat := match k with
  | 4 => 1
  | _ => 0

def compactPath27 (k : Nat) (i : Nat) : Nat := match k with
  | 4 => 0
  | _ => 0

def compactLive27 (k : Nat) (i : Nat) : Nat := match k with
  | 4 => readCompactBits compactWords27 (0 + 4*i) 4
  | _ => 0

def compactPoolIDs27 (k : Nat) (i : Nat) : List Nat := match k with
  | 4 => let v := readCompactBits compactWords27 (5 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords27 (4 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket27 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP118 : Nat → Bits
  | 1 => ((((1457891 * 1000000000000000 + 195724550316440) * 1000000000000000 + 702188722966875) * 1000000000000000 + 640192923910577) * 1000000000000000 + 362498815465636)
  | 2 => ~~~(((((46087 * 1000000000000000 + 2203008960036) * 1000000000000000 + 68117117924134) * 1000000000000000 + 575395903229297) * 1000000000000000 + 241530626625260) : Bits)
  | 4 => ((((1624103 * 1000000000000000 + 305616537157102) * 1000000000000000 + 984931484355542) * 1000000000000000 + 437309558105561) * 1000000000000000 + 234376607917156)
  | 5 => ((((1258808 * 1000000000000000 + 372549969208000) * 1000000000000000 + 960644790732459) * 1000000000000000 + 903761702748358) * 1000000000000000 + 595378624516888)
  | 6 => ~~~(((((105312 * 1000000000000000 + 697042781078877) * 1000000000000000 + 657162334351494) * 1000000000000000 + 143623428587503) * 1000000000000000 + 541800693895476) : Bits)
  | _ => 0

def samplesQ118 : Nat → Bits
  | 1 => ((((227530 * 1000000000000000 + 480185506595688) * 1000000000000000 + 938450911648957) * 1000000000000000 + 326732259341073) * 1000000000000000 + 537428454314116)
  | 2 => ((((46218 * 1000000000000000 + 758505410627349) * 1000000000000000 + 882650807880178) * 1000000000000000 + 846359553812539) * 1000000000000000 + 7320432943122)
  | 4 => ((((61711 * 1000000000000000 + 298625009487590) * 1000000000000000 + 336095552847487) * 1000000000000000 + 578733818464342) * 1000000000000000 + 763955538945056)
  | 5 => ((((426393 * 1000000000000000 + 930307821707617) * 1000000000000000 + 321288246061410) * 1000000000000000 + 513555168602808) * 1000000000000000 + 317661498462472)
  | 6 => ~~~(((((1579632 * 1000000000000000 + 952905175374851) * 1000000000000000 + 235926685888736) * 1000000000000000 + 850726700896904) * 1000000000000000 + 789288850290110) : Bits)
  | _ => 0

def compactPerms118 : Array (List Nat) := ([[], [82], [33, 84], [33, 66, 84], [65], [65, 82], [81, 82, 84], [81, 66]] : List (List Nat)).toArray

def compactDomains118 : Array (Sig × Nat) := ([(subcube 2 0, 5), (subcube 4 0, 5), (subcube 16 0, 5), (subcube 32 0, 5), (subcube 18 0, 4), (subcube 36 0, 4)] : List (Sig × Nat)).toArray

def compactWords118 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((1201777952 * 1000000000000000 + 70321105317036) * 1000000000000000 + 219827609431551) * 1000000000000000 + 134037954541557) * 1000000000000000 + 77874141352929) * 1000000000000000 + 42157451266091) * 1000000000000000 + 800218579433365) * 1000000000000000 + 77561509028367) * 1000000000000000 + 375584010554542) * 1000000000000000 + 909778913126312) * 1000000000000000 + 191224131076540) * 1000000000000000 + 838899499057095) * 1000000000000000 + 175925251316745) * 1000000000000000 + 350005277022340) * 1000000000000000 + 365180057516491) * 1000000000000000 + 262527561610811) * 1000000000000000 + 852079846441551) * 1000000000000000 + 963633994106108) * 1000000000000000 + 698574685036077) * 1000000000000000 + 362764943126902) * 1000000000000000 + 821723374708036) * 1000000000000000 + 128873122949930) * 1000000000000000 + 622910485106092) * 1000000000000000 + 795395604366048) * 1000000000000000 + 68423240109368) * 1000000000000000 + 850690023633081) * 1000000000000000 + 793750547115332) * 1000000000000000 + 587714894904587) * 1000000000000000 + 197226913962942) * 1000000000000000 + 206621801567238) * 1000000000000000 + 273158493792958) * 1000000000000000 + 445498108394170) * 1000000000000000 + 710943879299940) * 1000000000000000 + 353004504207318) * 1000000000000000 + 418698373285461) * 1000000000000000 + 712182660648340) * 1000000000000000 + 429657594949700) * 1000000000000000 + 909051612420348) * 1000000000000000 + 282567037642271) * 1000000000000000 + 697299131308868) * 1000000000000000 + 369530747774350) * 1000000000000000 + 616723928026568) * 1000000000000000 + 818122761638460) * 1000000000000000 + 263951373839672) * 1000000000000000 + 592102055904951) * 1000000000000000 + 231802275201459) * 1000000000000000 + 247103040240076) * 1000000000000000 + 804478789144827) * 1000000000000000 + 755528500994335)
  | _ => 0

def compactCount118 (k : Nat) : Nat := match k with
  | 7 => 1
  | 6 => 3
  | 5 => 10
  | 4 => 3
  | _ => 0

def compactPath118 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => 0
  | 6 => readCompactBits compactWords118 (26 + 12*i) 12
  | 5 => let v := readCompactBits compactWords118 (469 + 14*i) 14
    (readCompactBits compactWords118 (433 + 12*(v >>> 12)) 12) ||| ((v &&& 4095) <<< 12)
  | 4 => let v := readCompactBits compactWords118 (1919 + 14*i) 14
    (readCompactBits compactWords118 (1847 + 24*(v >>> 12)) 24) ||| ((v &&& 4095) <<< 24)
  | _ => 0

def compactLive118 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => readCompactBits compactWords118 (0 + 5*i) 5
  | 6 => readCompactBits compactWords118 (62 + 6*i) 6
  | 5 => readCompactBits compactWords118 (609 + 7*i) 7
  | 4 => readCompactBits compactWords118 (1961 + 8*i) 8
  | _ => 0

def compactPoolIDs118 (k : Nat) (i : Nat) : List Nat := match k with
  | 7 => let v := readCompactBits compactWords118 (20 + 6*i) 6
    let n := v >>> 3
    let bits := readCompactBits compactWords118 (5 + 3*(v &&& 7)) (3*n)
    compactIDsFromBits bits 3 n
  | 6 => let v := readCompactBits compactWords118 (156 + 9*i) 9
    let n := v >>> 5
    let bits := readCompactBits compactWords118 (80 + 4*(v &&& 31)) (4*n)
    compactIDsFromBits bits 4 n
  | 5 => let v := readCompactBits compactWords118 (727 + 7*i) 7
    let n := v >>> 4
    let bits := readCompactBits compactWords118 (679 + 4*(v &&& 15)) (4*n)
    compactIDsFromBits bits 4 n
  | 4 => let v := readCompactBits compactWords118 (1985 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords118 (1985 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket118 (k : Nat) (i : Nat) : List Nat := match k with
  | 6 => let d := readCompactBits compactWords118 (183 + 4*(i % 4)) 4
    let off := ((i/4 + d) % 18)
    let v := readCompactBits compactWords118 (199 + 13*off) 13
    if v >>> 5 == (i/104729)%251 then [v &&& 31] else []
  | 5 => let d := readCompactBits compactWords118 (797 + 5*(i % 18)) 5
    let off := ((i/18 + d) % 64)
    let v := readCompactBits compactWords118 (887 + 15*off) 15
    if v >>> 7 == (i/104729)%251 then [v &&& 127] else []
  | 4 => let d := readCompactBits compactWords118 (1991 + 4*(i % 8)) 4
    let off := ((i/8 + d) % 31)
    let v := readCompactBits compactWords118 (2023 + 13*off) 13
    if v >>> 5 == (i/104729)%251 then [v &&& 31] else []
  | _ => []

def samplesP57 : Nat → Bits
  | 0 => 0xbffd3b7dedcc78e
  | 3 => ~~~(0x8103241258c788 : Bits)
  | 4 => ~~~(0x14286d5408da2e6 : Bits)
  | 5 => 0xdbfa64773e9aee0
  | _ => 0

def samplesQ57 : Nat → Bits
  | 0 => 0x40408404440008a
  | 3 => ~~~(0xf77fdded7ffffda : Bits)
  | 4 => 0x162448691095d10
  | 5 => 0x252411a02a95e40
  | _ => 0

def compactPerms57 : Array (List Nat) := ([[], [48], [84], [84, 48]] : List (List Nat)).toArray

def compactDomains57 : Array (Sig × Nat) := ([(subcube 16 0, 4)] : List (Sig × Nat)).toArray

def compactWords57 : Nat → Nat
  | 0 => 0x4f
  | _ => 0

def compactCount57 (k : Nat) : Nat := match k with
  | 4 => 1
  | _ => 0

def compactPath57 (k : Nat) (i : Nat) : Nat := match k with
  | 4 => 0
  | _ => 0

def compactLive57 (k : Nat) (i : Nat) : Nat := match k with
  | 4 => readCompactBits compactWords57 (0 + 4*i) 4
  | _ => 0

def compactPoolIDs57 (k : Nat) (i : Nat) : List Nat := match k with
  | 4 => let v := readCompactBits compactWords57 (5 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords57 (4 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket57 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP115 : Nat → Bits
  | 0 => ((((178 * 1000000000000000 + 363837897668939) * 1000000000000000 + 832954262079166) * 1000000000000000 + 842058752672394) * 1000000000000000 + 579984318588356)
  | 1 => ~~~(((((8 * 1000000000000000 + 838702232444219) * 1000000000000000 + 503001517173305) * 1000000000000000 + 520068340540876) * 1000000000000000 + 172867078893526) : Bits)
  | 4 => ~~~(((((51 * 1000000000000000 + 823975409086549) * 1000000000000000 + 70437275033249) * 1000000000000000 + 410442809387960) * 1000000000000000 + 540980407006178) : Bits)
  | 5 => ((((191 * 1000000000000000 + 623425357894550) * 1000000000000000 + 754900712984290) * 1000000000000000 + 65890705999102) * 1000000000000000 + 794929681703682)
  | 6 => ((((202 * 1000000000000000 + 472621148997029) * 1000000000000000 + 220848599360269) * 1000000000000000 + 12748227153878) * 1000000000000000 + 529098702281458)
  | _ => 0

def samplesQ115 : Nat → Bits
  | 0 => ((((27 * 1000000000000000 + 525141731599092) * 1000000000000000 + 858920179159898) * 1000000000000000 + 33119801399374) * 1000000000000000 + 120902067306884)
  | 1 => ~~~(((((196 * 1000000000000000 + 814944901228237) * 1000000000000000 + 946431926045535) * 1000000000000000 + 243527060274534) * 1000000000000000 + 559515707359198) : Bits)
  | 4 => ((((51 * 1000000000000000 + 874177544533621) * 1000000000000000 + 685210200370359) * 1000000000000000 + 605341683272772) * 1000000000000000 + 111743596006408)
  | 5 => ((((14 * 1000000000000000 + 77002349690081) * 1000000000000000 + 153892496027302) * 1000000000000000 + 251551336233622) * 1000000000000000 + 672747083505666)
  | 6 => ((((3 * 1000000000000000 + 314312808225342) * 1000000000000000 + 311555234836558) * 1000000000000000 + 945195848682274) * 1000000000000000 + 335560260653648)
  | _ => 0

def compactPerms115 : Array (List Nat) := ([[], [81, 64]] : List (List Nat)).toArray

def compactDomains115 : Array (Sig × Nat) := ([(subcube 1 0, 5), (subcube 2 0, 5), (subcube 16 0, 5), (subcube 32 0, 5)] : List (Sig × Nat)).toArray

def compactWords115 : Nat → Nat
  | 0 => 0x41c9f
  | _ => 0

def compactCount115 (k : Nat) : Nat := match k with
  | 6 => 1
  | _ => 0

def compactPath115 (k : Nat) (i : Nat) : Nat := match k with
  | 6 => 0
  | _ => 0

def compactLive115 (k : Nat) (i : Nat) : Nat := match k with
  | 6 => readCompactBits compactWords115 (0 + 5*i) 5
  | _ => 0

def compactPoolIDs115 (k : Nat) (i : Nat) : List Nat := match k with
  | 6 => let v := readCompactBits compactWords115 (13 + 6*i) 6
    let n := v >>> 3
    let bits := readCompactBits compactWords115 (5 + 2*(v &&& 7)) (2*n)
    compactIDsFromBits bits 2 n
  | _ => []

def compactBucket115 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP87 : Nat → Bits
  | 0 => ((((2987472695 * 1000000000000000 + 424980639059038) * 1000000000000000 + 695487093978905) * 1000000000000000 + 821516289033143) * 1000000000000000 + 494627913446280)
  | 1 => ((((3216642999 * 1000000000000000 + 872854169805250) * 1000000000000000 + 544227746175807) * 1000000000000000 + 834060908712615) * 1000000000000000 + 8724520970324)
  | 2 => ~~~(((((911593507 * 1000000000000000 + 713078620959674) * 1000000000000000 + 304124289863562) * 1000000000000000 + 933454217998060) * 1000000000000000 + 29727575388156) : Bits)
  | 4 => ((((3390212981 * 1000000000000000 + 591696476476324) * 1000000000000000 + 163875886176604) * 1000000000000000 + 672813354838334) * 1000000000000000 + 467407720207932)
  | 6 => ~~~(((((107839794 * 1000000000000000 + 929441806517659) * 1000000000000000 + 578428695355706) * 1000000000000000 + 95345795050697) * 1000000000000000 + 273192842760732) : Bits)
  | _ => 0

def samplesQ87 : Nat → Bits
  | 0 => ((((463612721 * 1000000000000000 + 793231605509208) * 1000000000000000 + 407834284415646) * 1000000000000000 + 500704795051418) * 1000000000000000 + 835110531244296)
  | 1 => ((((234638682 * 1000000000000000 + 68551892232136) * 1000000000000000 + 221224414862688) * 1000000000000000 + 718923118512687) * 1000000000000000 + 933487133794372)
  | 2 => ((((911719491 * 1000000000000000 + 653170867404649) * 1000000000000000 + 375184143188871) * 1000000000000000 + 233235839951081) * 1000000000000000 + 28087211610114)
  | 4 => ((((61505772 * 1000000000000000 + 237813277480195) * 1000000000000000 + 377999881211636) * 1000000000000000 + 988951926986097) * 1000000000000000 + 641017902781968)
  | 6 => ~~~(((((3342980730 * 1000000000000000 + 379855200740439) * 1000000000000000 + 297057008377989) * 1000000000000000 + 707119294928852) * 1000000000000000 + 119474550077278) : Bits)
  | _ => 0

def compactPerms87 : Array (List Nat) := ([[], [16]] : List (List Nat)).toArray

def compactDomains87 : Array (Sig × Nat) := ([(subcube 1 0, 5)] : List (Sig × Nat)).toArray

def compactWords87 : Nat → Nat
  | 0 => 0x9f
  | _ => 0

def compactCount87 (k : Nat) : Nat := match k with
  | 5 => 1
  | _ => 0

def compactPath87 (k : Nat) (i : Nat) : Nat := match k with
  | 5 => 0
  | _ => 0

def compactLive87 (k : Nat) (i : Nat) : Nat := match k with
  | 5 => readCompactBits compactWords87 (0 + 5*i) 5
  | _ => 0

def compactPoolIDs87 (k : Nat) (i : Nat) : List Nat := match k with
  | 5 => let v := readCompactBits compactWords87 (6 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords87 (5 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket87 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP55 : Nat → Bits
  | 0 => ((((167627888762141 * 1000000000000000 + 514281960171239) * 1000000000000000 + 774133046841223) * 1000000000000000 + 712413593912288) * 1000000000000000 + 900161604848612)
  | 1 => ~~~(((((15349996161771 * 1000000000000000 + 313986396832289) * 1000000000000000 + 184574279480025) * 1000000000000000 + 70551907172664) * 1000000000000000 + 334709558907894) : Bits)
  | 2 => ((((219530410371351 * 1000000000000000 + 752208631201941) * 1000000000000000 + 92030841636714) * 1000000000000000 + 249064729047684) * 1000000000000000 + 700435220378898)
  | 4 => ~~~(((((7509972855331 * 1000000000000000 + 266490123962787) * 1000000000000000 + 796941579327589) * 1000000000000000 + 641438706889571) * 1000000000000000 + 192736708693170) : Bits)
  | 5 => ((((197776441466731 * 1000000000000000 + 348666792750739) * 1000000000000000 + 578266272846609) * 1000000000000000 + 424716543608298) * 1000000000000000 + 493925692169906)
  | _ => 0

def samplesQ55 : Nat → Bits
  | 0 => ((((58535490766242 * 1000000000000000 + 209650970018277) * 1000000000000000 + 69358320165550) * 1000000000000000 + 933347796658365) * 1000000000000000 + 568051759319076)
  | 1 => ~~~(((((210779238708736 * 1000000000000000 + 825241740637999) * 1000000000000000 + 211253832188993) * 1000000000000000 + 160367119648469) * 1000000000000000 + 887977243120638) : Bits)
  | 2 => ((((6631004880335 * 1000000000000000 + 685099859354879) * 1000000000000000 + 834648146977640) * 1000000000000000 + 583071985376821) * 1000000000000000 + 422655546700034)
  | 4 => ((((7565289610798 * 1000000000000000 + 583473579455933) * 1000000000000000 + 405060720374383) * 1000000000000000 + 713391286449459) * 1000000000000000 + 90875669615432)
  | 5 => ((((28394649005858 * 1000000000000000 + 209025136813968) * 1000000000000000 + 736915818830949) * 1000000000000000 + 787623018916003) * 1000000000000000 + 538229793801872)
  | _ => 0

def compactPerms55 : Array (List Nat) := ([[], [33, 84]] : List (List Nat)).toArray

def compactDomains55 : Array (Sig × Nat) := ([] : List (Sig × Nat)).toArray

def compactWords55 : Nat → Nat
  | 0 => 0x1f
  | _ => 0

def compactCount55 (k : Nat) : Nat := match k with
  | 4 => 1
  | _ => 0

def compactPath55 (k : Nat) (i : Nat) : Nat := match k with
  | 4 => 0
  | _ => 0

def compactLive55 (k : Nat) (i : Nat) : Nat := match k with
  | 4 => readCompactBits compactWords55 (0 + 5*i) 5
  | _ => 0

def compactPoolIDs55 (k : Nat) (i : Nat) : List Nat := match k with
  | 4 => let v := readCompactBits compactWords55 (5 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords55 (5 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket55 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP51 : Nat → Bits
  | 0 => 0xbfff3bb9fbda7afa
  | 1 => ~~~(0x142c0b80325a707a : Bits)
  | 4 => ~~~(0x8120880818a52a8 : Bits)
  | 5 => 0xdbfec8beb78a57e8
  | _ => 0

def samplesQ51 : Nat → Bits
  | 0 => 0x404444208a10988a
  | 1 => ~~~(0xeadb95d3bee9647e : Bits)
  | 4 => 0xa11009124282454
  | 5 => 0x24b1215a10ae2760
  | _ => 0

def compactPerms51 : Array (List Nat) := ([[], [81, 64]] : List (List Nat)).toArray

def compactDomains51 : Array (Sig × Nat) := ([] : List (Sig × Nat)).toArray

def compactWords51 : Nat → Nat
  | 0 => 0xf
  | _ => 0

def compactCount51 (k : Nat) : Nat := match k with
  | 3 => 1
  | _ => 0

def compactPath51 (k : Nat) (i : Nat) : Nat := match k with
  | 3 => 0
  | _ => 0

def compactLive51 (k : Nat) (i : Nat) : Nat := match k with
  | 3 => readCompactBits compactWords51 (0 + 4*i) 4
  | _ => 0

def compactPoolIDs51 (k : Nat) (i : Nat) : List Nat := match k with
  | 3 => let v := readCompactBits compactWords51 (4 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords51 (4 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket51 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP119 : Nat → Bits
  | 0 => ((((((((((((((4 * 1000000000000000 + 579181715318920) * 1000000000000000 + 387671914961945) * 1000000000000000 + 196127560856016) * 1000000000000000 + 607045475699042) * 1000000000000000 + 980721977614907) * 1000000000000000 + 78660774328945) * 1000000000000000 + 481591286916988) * 1000000000000000 + 225154642093595) * 1000000000000000 + 699283851412993) * 1000000000000000 + 509791473814732) * 1000000000000000 + 759884633453096) * 1000000000000000 + 212828607300049) * 1000000000000000 + 253152061273191) * 1000000000000000 + 181353698088480)
  | 1 => ((((((((((((((5 * 1000000000000000 + 63329559602654) * 1000000000000000 + 984384535778893) * 1000000000000000 + 513032698259356) * 1000000000000000 + 115910686788541) * 1000000000000000 + 213303698898153) * 1000000000000000 + 401507919215803) * 1000000000000000 + 717651920307986) * 1000000000000000 + 322012439634826) * 1000000000000000 + 678230360793413) * 1000000000000000 + 299926027579286) * 1000000000000000 + 677789776926246) * 1000000000000000 + 406483476057483) * 1000000000000000 + 991180158427171) * 1000000000000000 + 998366045897028)
  | 2 => ~~~(((((((((((((((1 * 1000000000000000 + 319849834952997) * 1000000000000000 + 494212157017415) * 1000000000000000 + 330205927260371) * 1000000000000000 + 932162986977920) * 1000000000000000 + 371083761806070) * 1000000000000000 + 562403773261827) * 1000000000000000 + 738938448234725) * 1000000000000000 + 45452958437310) * 1000000000000000 + 505937082000466) * 1000000000000000 + 359518637527401) * 1000000000000000 + 23118928711409) * 1000000000000000 + 438774095675222) * 1000000000000000 + 625221564420078) * 1000000000000000 + 150195401717740) : Bits)
  | 4 => ((((((((((((((5 * 1000000000000000 + 213261973299410) * 1000000000000000 + 747136442174243) * 1000000000000000 + 574324389221254) * 1000000000000000 + 281998240521745) * 1000000000000000 + 537377803187018) * 1000000000000000 + 743889426288867) * 1000000000000000 + 906155996315377) * 1000000000000000 + 881733410260288) * 1000000000000000 + 396189888270907) * 1000000000000000 + 904680095632633) * 1000000000000000 + 475379030968179) * 1000000000000000 + 709603938956934) * 1000000000000000 + 175377272688380) * 1000000000000000 + 573833684631780)
  | 5 => ((((((((((((((4 * 1000000000000000 + 915965598851687) * 1000000000000000 + 851580667726408) * 1000000000000000 + 242306571045822) * 1000000000000000 + 469343533721912) * 1000000000000000 + 494447872119708) * 1000000000000000 + 875514422827773) * 1000000000000000 + 47945691028861) * 1000000000000000 + 710903627382305) * 1000000000000000 + 616675719412479) * 1000000000000000 + 416398428798944) * 1000000000000000 + 689924794136326) * 1000000000000000 + 334195882888929) * 1000000000000000 + 785825626672903) * 1000000000000000 + 303691915900952)
  | 6 => ~~~((((((((((((((82192131690215 * 1000000000000000 + 5702449885832) * 1000000000000000 + 839295523296163) * 1000000000000000 + 469305190033335) * 1000000000000000 + 222718149894701) * 1000000000000000 + 976725696102113) * 1000000000000000 + 593529099858620) * 1000000000000000 + 818925896295411) * 1000000000000000 + 489092477407924) * 1000000000000000 + 380575481430529) * 1000000000000000 + 20755938561151) * 1000000000000000 + 309549576088475) * 1000000000000000 + 366418048761709) * 1000000000000000 + 678800198326388) : Bits)
  | _ => 0

def samplesQ119 : Nat → Bits
  | 0 => (((((((((((((681114722558388 * 1000000000000000 + 36324320463754) * 1000000000000000 + 100789042399980) * 1000000000000000 + 585258261760219) * 1000000000000000 + 949809046614222) * 1000000000000000 + 352701910576182) * 1000000000000000 + 922321579653401) * 1000000000000000 + 53806147153398) * 1000000000000000 + 212831748137499) * 1000000000000000 + 216581937200751) * 1000000000000000 + 348531396095729) * 1000000000000000 + 104512335162441) * 1000000000000000 + 8895484730937) * 1000000000000000 + 239183999636512)
  | 1 => (((((((((((((196816298978653 * 1000000000000000 + 286767695655968) * 1000000000000000 + 1481518082734) * 1000000000000000 + 984959500537028) * 1000000000000000 + 267648524579040) * 1000000000000000 + 348790671539822) * 1000000000000000 + 965475034972130) * 1000000000000000 + 734388343334990) * 1000000000000000 + 557622977608276) * 1000000000000000 + 638624133339062) * 1000000000000000 + 978184321324536) * 1000000000000000 + 991101752210364) * 1000000000000000 + 616291805392284) * 1000000000000000 + 19161446220036)
  | 2 => ((((((((((((((1 * 1000000000000000 + 319930378103476) * 1000000000000000 + 386943380587717) * 1000000000000000 + 498551818133594) * 1000000000000000 + 488710837397990) * 1000000000000000 + 589337741532712) * 1000000000000000 + 260051113956786) * 1000000000000000 + 299555044102636) * 1000000000000000 + 897910350304101) * 1000000000000000 + 865865292769328) * 1000000000000000 + 859808687220447) * 1000000000000000 + 25377318000750) * 1000000000000000 + 145446065515788) * 1000000000000000 + 523009922962417) * 1000000000000000 + 701264474505234)
  | 4 => (((((((((((((46894012742053 * 1000000000000000 + 938730539756858) * 1000000000000000 + 102393664040771) * 1000000000000000 + 96804615876730) * 1000000000000000 + 272110943630818) * 1000000000000000 + 229694441325003) * 1000000000000000 + 505646805091781) * 1000000000000000 + 890593578555812) * 1000000000000000 + 826580936941613) * 1000000000000000 + 336858351465830) * 1000000000000000 + 162080399785912) * 1000000000000000 + 406624357812903) * 1000000000000000 + 389251343386459) * 1000000000000000 + 561957333975104)
  | 5 => (((((((((((((344174848859200 * 1000000000000000 + 685690599300790) * 1000000000000000 + 394586403954230) * 1000000000000000 + 251149828912901) * 1000000000000000 + 410453154020998) * 1000000000000000 + 958046759644021) * 1000000000000000 + 609598909280363) * 1000000000000000 + 782723573939918) * 1000000000000000 + 686633030775816) * 1000000000000000 + 983970014942578) * 1000000000000000 + 258571878779941) * 1000000000000000 + 855084876558348) * 1000000000000000 + 556948031143922) * 1000000000000000 + 815143119030280)
  | 6 => ~~~(((((((((((((((5 * 1000000000000000 + 177906146434519) * 1000000000000000 + 840971336521105) * 1000000000000000 + 931150298715400) * 1000000000000000 + 716388858608682) * 1000000000000000 + 146051810295109) * 1000000000000000 + 716268730941254) * 1000000000000000 + 955191674840284) * 1000000000000000 + 242504246140536) * 1000000000000000 + 364581620374884) * 1000000000000000 + 366834848234424) * 1000000000000000 + 991513072168503) * 1000000000000000 + 273283037892432) * 1000000000000000 + 579239693565210) * 1000000000000000 + 31244667968894) : Bits)
  | _ => 0

def compactPerms119 : Array (List Nat) := ([[], [33, 84]] : List (List Nat)).toArray

def compactDomains119 : Array (Sig × Nat) := ([(subcube 1 0, 8), (subcube 2 0, 7), (subcube 4 0, 7), (subcube 16 0, 6), (subcube 32 0, 6), (subcube 64 0, 5), (subcube 6 0, 5), (subcube 17 0, 5), (subcube 18 0, 5), (subcube 20 0, 5), (subcube 34 0, 5), (subcube 36 0, 5), (subcube 66 0, 4), (subcube 68 0, 4), (subcube 19 0, 4), (subcube 22 0, 4), (subcube 38 0, 4)] : List (Sig × Nat)).toArray

def compactWords119 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1044 * 1000000000000000 + 125935602173714) * 1000000000000000 + 702799435150161) * 1000000000000000 + 89975553292927) * 1000000000000000 + 316039244626475) * 1000000000000000 + 333987145026268) * 1000000000000000 + 862131310094462) * 1000000000000000 + 773620019911424) * 1000000000000000 + 96634104283365) * 1000000000000000 + 413840830812723) * 1000000000000000 + 682738528821700) * 1000000000000000 + 682084503675244) * 1000000000000000 + 40180520038455) * 1000000000000000 + 964161958900109) * 1000000000000000 + 472073318292107) * 1000000000000000 + 281959231216227) * 1000000000000000 + 624729992071898) * 1000000000000000 + 179914630269456) * 1000000000000000 + 59301724882800) * 1000000000000000 + 470191630742599) * 1000000000000000 + 182198011060460) * 1000000000000000 + 397021076165388) * 1000000000000000 + 81627037504465) * 1000000000000000 + 222963384247007) * 1000000000000000 + 180139146576221) * 1000000000000000 + 403460544592333) * 1000000000000000 + 828781972282209) * 1000000000000000 + 645874971845282) * 1000000000000000 + 447428192212667) * 1000000000000000 + 126778868524595) * 1000000000000000 + 830049383553334) * 1000000000000000 + 706661067142650) * 1000000000000000 + 192879370904620) * 1000000000000000 + 514593637194735) * 1000000000000000 + 457489064552086) * 1000000000000000 + 82537818675746) * 1000000000000000 + 807499850761348) * 1000000000000000 + 528019331871967) * 1000000000000000 + 189003852119273) * 1000000000000000 + 255514651793216) * 1000000000000000 + 523705399132517) * 1000000000000000 + 928274418926909) * 1000000000000000 + 623893682434089) * 1000000000000000 + 77450864980715) * 1000000000000000 + 26510442134362) * 1000000000000000 + 333786137904090) * 1000000000000000 + 359958197828194) * 1000000000000000 + 746072673828264) * 1000000000000000 + 637573438328646) * 1000000000000000 + 959840389947858) * 1000000000000000 + 877136888754909) * 1000000000000000 + 126592653751204) * 1000000000000000 + 391952092915684) * 1000000000000000 + 123646645864550) * 1000000000000000 + 375366630769725) * 1000000000000000 + 282953183240492) * 1000000000000000 + 293851221618141) * 1000000000000000 + 87046161355087) * 1000000000000000 + 157738243903594) * 1000000000000000 + 723431085672660) * 1000000000000000 + 668713634301264) * 1000000000000000 + 923597453388690) * 1000000000000000 + 172183085250027) * 1000000000000000 + 393812561097222) * 1000000000000000 + 223607832736142) * 1000000000000000 + 836233231270777) * 1000000000000000 + 932000905017863) * 1000000000000000 + 713094006420095) * 1000000000000000 + 820947017517563) * 1000000000000000 + 859610612652370) * 1000000000000000 + 180333181725893) * 1000000000000000 + 575635556638) * 1000000000000000 + 449533570789223) * 1000000000000000 + 648702565653226) * 1000000000000000 + 874627739445376) * 1000000000000000 + 502325681105570) * 1000000000000000 + 991957114039373) * 1000000000000000 + 953793499724994) * 1000000000000000 + 507569243126539) * 1000000000000000 + 815305762941740) * 1000000000000000 + 872162110786619) * 1000000000000000 + 63219103307961) * 1000000000000000 + 308450671216959)
  | 1 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((58 * 1000000000000000 + 710254361250518) * 1000000000000000 + 17895889685445) * 1000000000000000 + 765292441967836) * 1000000000000000 + 174995477810634) * 1000000000000000 + 821012312330920) * 1000000000000000 + 94973069594337) * 1000000000000000 + 200998057765383) * 1000000000000000 + 150021176768518) * 1000000000000000 + 759974931068087) * 1000000000000000 + 306331282974221) * 1000000000000000 + 189968291008584) * 1000000000000000 + 895197465123586) * 1000000000000000 + 358981720342674) * 1000000000000000 + 706304857647449) * 1000000000000000 + 494120169221976) * 1000000000000000 + 480456555246927) * 1000000000000000 + 618828946251066) * 1000000000000000 + 122440748697173) * 1000000000000000 + 551268140907106) * 1000000000000000 + 151541156852814) * 1000000000000000 + 200182026860044) * 1000000000000000 + 966220315335765) * 1000000000000000 + 623870905000650) * 1000000000000000 + 627094943467925) * 1000000000000000 + 859478891425153) * 1000000000000000 + 931261142460106) * 1000000000000000 + 16655703949380) * 1000000000000000 + 431906329195741) * 1000000000000000 + 326979152434333) * 1000000000000000 + 472153436584064) * 1000000000000000 + 623122188494455) * 1000000000000000 + 909600795726303) * 1000000000000000 + 624892981220971) * 1000000000000000 + 576664191963769) * 1000000000000000 + 209909027824744) * 1000000000000000 + 973284179532039) * 1000000000000000 + 416483788851501) * 1000000000000000 + 914210159598920) * 1000000000000000 + 394627192993610) * 1000000000000000 + 400071547234598) * 1000000000000000 + 97473121642492) * 1000000000000000 + 919883120947188) * 1000000000000000 + 69390622535470) * 1000000000000000 + 362565224376408) * 1000000000000000 + 446525334258591) * 1000000000000000 + 218013780024257) * 1000000000000000 + 967686018261797) * 1000000000000000 + 484228250238853) * 1000000000000000 + 53069789923033) * 1000000000000000 + 902622345670648) * 1000000000000000 + 878959822973830) * 1000000000000000 + 129848102896354) * 1000000000000000 + 169093967485349) * 1000000000000000 + 500518371994217) * 1000000000000000 + 783284260409117) * 1000000000000000 + 731538333518904) * 1000000000000000 + 251524395898401) * 1000000000000000 + 996447882578137) * 1000000000000000 + 100454812908515) * 1000000000000000 + 137929902181948) * 1000000000000000 + 388332594877657) * 1000000000000000 + 1454973289994) * 1000000000000000 + 592350344724254) * 1000000000000000 + 91591456117673) * 1000000000000000 + 139731969708278) * 1000000000000000 + 905516480952380) * 1000000000000000 + 948138513228817) * 1000000000000000 + 447857318002592) * 1000000000000000 + 845381171308869) * 1000000000000000 + 324763566848702) * 1000000000000000 + 618086310939887) * 1000000000000000 + 750581312456141) * 1000000000000000 + 533373347889844) * 1000000000000000 + 229309574535139) * 1000000000000000 + 935455513809561) * 1000000000000000 + 80693979654293) * 1000000000000000 + 929177677396331) * 1000000000000000 + 565318091497189) * 1000000000000000 + 835987029301606) * 1000000000000000 + 586802922884756) * 1000000000000000 + 535967430883595) * 1000000000000000 + 423104593034751)
  | 2 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((90 * 1000000000000000 + 37721398507500) * 1000000000000000 + 135667604139393) * 1000000000000000 + 183413393832874) * 1000000000000000 + 953741340926051) * 1000000000000000 + 342185043636531) * 1000000000000000 + 14596620210594) * 1000000000000000 + 739255676407832) * 1000000000000000 + 469884736678632) * 1000000000000000 + 737924825603621) * 1000000000000000 + 275203636295289) * 1000000000000000 + 888708276750903) * 1000000000000000 + 317513810722377) * 1000000000000000 + 749053609185950) * 1000000000000000 + 875909802221233) * 1000000000000000 + 820821801531621) * 1000000000000000 + 24158199480676) * 1000000000000000 + 277161930141229) * 1000000000000000 + 380509537770240) * 1000000000000000 + 609645634528930) * 1000000000000000 + 196446548367411) * 1000000000000000 + 187658851703736) * 1000000000000000 + 398449624121804) * 1000000000000000 + 6865511625853) * 1000000000000000 + 910564630024404) * 1000000000000000 + 155853576569876) * 1000000000000000 + 564998388083926) * 1000000000000000 + 321322576220342) * 1000000000000000 + 799337196235346) * 1000000000000000 + 777709246702443) * 1000000000000000 + 552607598539801) * 1000000000000000 + 691702446913000) * 1000000000000000 + 534691340893808) * 1000000000000000 + 78293952361002) * 1000000000000000 + 941057883087178) * 1000000000000000 + 299535154722414) * 1000000000000000 + 938914218438942) * 1000000000000000 + 722340823006750) * 1000000000000000 + 473645689509407) * 1000000000000000 + 214144109519205) * 1000000000000000 + 864927069132556) * 1000000000000000 + 551827862182367) * 1000000000000000 + 432586034810715) * 1000000000000000 + 92160487628273) * 1000000000000000 + 92138884682070) * 1000000000000000 + 403034020333876) * 1000000000000000 + 720057474499901) * 1000000000000000 + 907571571336855) * 1000000000000000 + 159773608949175) * 1000000000000000 + 899895095439636) * 1000000000000000 + 123446148444689) * 1000000000000000 + 345518579914048) * 1000000000000000 + 227263680822095) * 1000000000000000 + 517792624611507) * 1000000000000000 + 714055832931598) * 1000000000000000 + 370728331269264) * 1000000000000000 + 834689237214149) * 1000000000000000 + 458013070212728) * 1000000000000000 + 156870267584704) * 1000000000000000 + 886519402968566) * 1000000000000000 + 362277558659232) * 1000000000000000 + 34557772626876) * 1000000000000000 + 327470591997939) * 1000000000000000 + 678548989571951) * 1000000000000000 + 1170013329364) * 1000000000000000 + 707572484740271) * 1000000000000000 + 820447868633332) * 1000000000000000 + 523852721042693) * 1000000000000000 + 43213425551748) * 1000000000000000 + 509484446161391) * 1000000000000000 + 949886325575000) * 1000000000000000 + 82842326246370) * 1000000000000000 + 24760148065402) * 1000000000000000 + 559134403949999) * 1000000000000000 + 516842156151444) * 1000000000000000 + 712614942501736) * 1000000000000000 + 547761432948515) * 1000000000000000 + 768478902930808) * 1000000000000000 + 469442189376580) * 1000000000000000 + 799295466660279) * 1000000000000000 + 775067925185635) * 1000000000000000 + 60377415886677) * 1000000000000000 + 607443377176594)
  | 3 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((539 * 1000000000000000 + 417734118378199) * 1000000000000000 + 728732685460225) * 1000000000000000 + 812538554878854) * 1000000000000000 + 10763182242872) * 1000000000000000 + 379952145895255) * 1000000000000000 + 167591110927273) * 1000000000000000 + 489766633807718) * 1000000000000000 + 860975144820305) * 1000000000000000 + 567383739428759) * 1000000000000000 + 531476271481370) * 1000000000000000 + 975870762405415) * 1000000000000000 + 299172984111154) * 1000000000000000 + 605870382282305) * 1000000000000000 + 789280087256153) * 1000000000000000 + 132698834687781) * 1000000000000000 + 663197535844877) * 1000000000000000 + 225816533340632) * 1000000000000000 + 890194121684344) * 1000000000000000 + 326646688688186) * 1000000000000000 + 27331381656067) * 1000000000000000 + 768608522968488) * 1000000000000000 + 405293061998808) * 1000000000000000 + 291863888092349) * 1000000000000000 + 809277067190579) * 1000000000000000 + 933061276813746) * 1000000000000000 + 323980532327809) * 1000000000000000 + 894867714498652) * 1000000000000000 + 758243789832039) * 1000000000000000 + 603921104128012) * 1000000000000000 + 211230555358876) * 1000000000000000 + 793393269021657) * 1000000000000000 + 366023320509788) * 1000000000000000 + 791646970004946) * 1000000000000000 + 881930121575921) * 1000000000000000 + 56906604852288) * 1000000000000000 + 38819417989364) * 1000000000000000 + 17004862334405) * 1000000000000000 + 242461839564731) * 1000000000000000 + 314169377209601) * 1000000000000000 + 678447698612552) * 1000000000000000 + 621618869828157) * 1000000000000000 + 239523634462186) * 1000000000000000 + 378432865774357) * 1000000000000000 + 641267958233622) * 1000000000000000 + 187250297176416) * 1000000000000000 + 177963557566210) * 1000000000000000 + 880652681005645) * 1000000000000000 + 10175578491734) * 1000000000000000 + 125524236509329) * 1000000000000000 + 816953059746405) * 1000000000000000 + 910324311688322) * 1000000000000000 + 191281910427879) * 1000000000000000 + 166074836418304) * 1000000000000000 + 259207553784440) * 1000000000000000 + 124121482806523) * 1000000000000000 + 647774963873275) * 1000000000000000 + 351537817875254) * 1000000000000000 + 227746575547416) * 1000000000000000 + 936805016945892) * 1000000000000000 + 822991675560254) * 1000000000000000 + 117722439424338) * 1000000000000000 + 811689311261579) * 1000000000000000 + 734164961667756) * 1000000000000000 + 374289210092187) * 1000000000000000 + 87446095278760) * 1000000000000000 + 830424306732973) * 1000000000000000 + 767418325062773) * 1000000000000000 + 831954687738475) * 1000000000000000 + 293150271220631) * 1000000000000000 + 842762777991643) * 1000000000000000 + 194385669619211) * 1000000000000000 + 786826960654745) * 1000000000000000 + 704648581859977) * 1000000000000000 + 283772107931945) * 1000000000000000 + 621141759412408) * 1000000000000000 + 239436755469496) * 1000000000000000 + 883721041141830) * 1000000000000000 + 120317963349795) * 1000000000000000 + 692884119920894) * 1000000000000000 + 471886187175333) * 1000000000000000 + 928811300526024) * 1000000000000000 + 760157079312293)
  | 4 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((624 * 1000000000000000 + 361968238526650) * 1000000000000000 + 485578914135463) * 1000000000000000 + 56942294462454) * 1000000000000000 + 5959809809042) * 1000000000000000 + 178494324415506) * 1000000000000000 + 788429954459185) * 1000000000000000 + 231625250135988) * 1000000000000000 + 20440552438453) * 1000000000000000 + 300114726373442) * 1000000000000000 + 422111972108277) * 1000000000000000 + 824429706294768) * 1000000000000000 + 469376023346190) * 1000000000000000 + 946590159451459) * 1000000000000000 + 95411905666743) * 1000000000000000 + 291115304729371) * 1000000000000000 + 64006480835252) * 1000000000000000 + 668381028048260) * 1000000000000000 + 141734224817217) * 1000000000000000 + 217541796361865) * 1000000000000000 + 923780077611556) * 1000000000000000 + 255464070535005) * 1000000000000000 + 730014839871472) * 1000000000000000 + 786702851634768) * 1000000000000000 + 224532797163300) * 1000000000000000 + 378543916045097) * 1000000000000000 + 892524409705940) * 1000000000000000 + 610213448834430) * 1000000000000000 + 646960582718305) * 1000000000000000 + 748935131809919) * 1000000000000000 + 18112596835566) * 1000000000000000 + 959339668458011) * 1000000000000000 + 848543600705617) * 1000000000000000 + 608198490136620) * 1000000000000000 + 674087534893021) * 1000000000000000 + 228289125410837) * 1000000000000000 + 881160005965043) * 1000000000000000 + 795345708040151) * 1000000000000000 + 161905945998204) * 1000000000000000 + 790165032691912) * 1000000000000000 + 298829744670848) * 1000000000000000 + 328909329761053) * 1000000000000000 + 763778446516778) * 1000000000000000 + 239598749810732) * 1000000000000000 + 854266282991327) * 1000000000000000 + 791096526464102) * 1000000000000000 + 369238721454555) * 1000000000000000 + 719570248555877) * 1000000000000000 + 46857788993035) * 1000000000000000 + 105302042232631) * 1000000000000000 + 706329649872172) * 1000000000000000 + 972112321522913) * 1000000000000000 + 363916167471962) * 1000000000000000 + 74853432449874) * 1000000000000000 + 107709091835696) * 1000000000000000 + 312632609652994) * 1000000000000000 + 845581918902486) * 1000000000000000 + 726645135953343) * 1000000000000000 + 490722459387046) * 1000000000000000 + 621908918451181) * 1000000000000000 + 446781666897472) * 1000000000000000 + 217356494903818) * 1000000000000000 + 179084265625083) * 1000000000000000 + 428577186346729) * 1000000000000000 + 593469606948932) * 1000000000000000 + 895325488229602) * 1000000000000000 + 615665824999097) * 1000000000000000 + 384022160333430) * 1000000000000000 + 185630790269090) * 1000000000000000 + 416068214434645) * 1000000000000000 + 531902071904461) * 1000000000000000 + 649478686257520) * 1000000000000000 + 728270110675907) * 1000000000000000 + 632231260517848) * 1000000000000000 + 482128081235515) * 1000000000000000 + 560311947566237) * 1000000000000000 + 898278648977139) * 1000000000000000 + 764949434036703) * 1000000000000000 + 748512942956277) * 1000000000000000 + 748212443966983) * 1000000000000000 + 728566343327818) * 1000000000000000 + 719917192319897) * 1000000000000000 + 746899365939397)
  | 5 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((148 * 1000000000000000 + 922970562024722) * 1000000000000000 + 580702139864501) * 1000000000000000 + 731798603060620) * 1000000000000000 + 801471498380379) * 1000000000000000 + 165872640947699) * 1000000000000000 + 169866356211474) * 1000000000000000 + 778537261615431) * 1000000000000000 + 765185179193677) * 1000000000000000 + 651860009303224) * 1000000000000000 + 587940871792679) * 1000000000000000 + 940030000736209) * 1000000000000000 + 180711831503653) * 1000000000000000 + 463217374230913) * 1000000000000000 + 370895101690130) * 1000000000000000 + 469798230637438) * 1000000000000000 + 933723538191413) * 1000000000000000 + 354002347810888) * 1000000000000000 + 280426163030857) * 1000000000000000 + 149238690933008) * 1000000000000000 + 158982910594428) * 1000000000000000 + 742962208495235) * 1000000000000000 + 2997362329024) * 1000000000000000 + 707852904131567) * 1000000000000000 + 747841222166490) * 1000000000000000 + 820705389178064) * 1000000000000000 + 691622110719152) * 1000000000000000 + 199979502354743) * 1000000000000000 + 21322764538502) * 1000000000000000 + 158096268519147) * 1000000000000000 + 809243831226972) * 1000000000000000 + 63809775409309) * 1000000000000000 + 674224465191936) * 1000000000000000 + 305596557185403) * 1000000000000000 + 648697928228650) * 1000000000000000 + 806677938339781) * 1000000000000000 + 130454748234371) * 1000000000000000 + 685170911806963) * 1000000000000000 + 179409700801959) * 1000000000000000 + 769298841534180) * 1000000000000000 + 170304350795245) * 1000000000000000 + 104840238408179) * 1000000000000000 + 530229437817888) * 1000000000000000 + 225461942742018) * 1000000000000000 + 359702770335545) * 1000000000000000 + 718686690891980) * 1000000000000000 + 477211379765598) * 1000000000000000 + 635612490975528) * 1000000000000000 + 742347450420304) * 1000000000000000 + 797208452989141) * 1000000000000000 + 93166508739691) * 1000000000000000 + 559587580536671) * 1000000000000000 + 185505762767366) * 1000000000000000 + 278280429066467) * 1000000000000000 + 910067614346714) * 1000000000000000 + 135755706774440) * 1000000000000000 + 756561638491762) * 1000000000000000 + 642664803456875) * 1000000000000000 + 145042673548356) * 1000000000000000 + 838575235218005) * 1000000000000000 + 401643079156968) * 1000000000000000 + 134333379125490) * 1000000000000000 + 960481892635438) * 1000000000000000 + 566964824404234) * 1000000000000000 + 942683698184914) * 1000000000000000 + 418170486028524) * 1000000000000000 + 709091637501883) * 1000000000000000 + 762125234018806) * 1000000000000000 + 242285265847542) * 1000000000000000 + 728235122412319) * 1000000000000000 + 517548017036176) * 1000000000000000 + 597299552457373) * 1000000000000000 + 915724083568191) * 1000000000000000 + 327841774770559) * 1000000000000000 + 966551647157666) * 1000000000000000 + 679298202366871) * 1000000000000000 + 979201726744676) * 1000000000000000 + 327078265829429) * 1000000000000000 + 200849346318536) * 1000000000000000 + 466173734027291) * 1000000000000000 + 712286923399913) * 1000000000000000 + 552482433906068) * 1000000000000000 + 725218213645352)
  | 6 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((391 * 1000000000000000 + 926774372023738) * 1000000000000000 + 174215506371505) * 1000000000000000 + 636058417427839) * 1000000000000000 + 206545201954204) * 1000000000000000 + 290216942928451) * 1000000000000000 + 756757844574329) * 1000000000000000 + 679912693100998) * 1000000000000000 + 131740561282434) * 1000000000000000 + 859557615723706) * 1000000000000000 + 208702983188523) * 1000000000000000 + 590485037792774) * 1000000000000000 + 40022789317071) * 1000000000000000 + 855118049828592) * 1000000000000000 + 698691257601118) * 1000000000000000 + 602220280542353) * 1000000000000000 + 245758754129073) * 1000000000000000 + 115350288402351) * 1000000000000000 + 691895360220991) * 1000000000000000 + 169161098694852) * 1000000000000000 + 47325817969846) * 1000000000000000 + 789387732640749) * 1000000000000000 + 452159422957453) * 1000000000000000 + 610228680964947) * 1000000000000000 + 808110980542859) * 1000000000000000 + 790490259956459) * 1000000000000000 + 736854138632338) * 1000000000000000 + 424878941575358) * 1000000000000000 + 641800697648151) * 1000000000000000 + 831794950253639) * 1000000000000000 + 303270977854554) * 1000000000000000 + 52903936196299) * 1000000000000000 + 581145313654634) * 1000000000000000 + 848007808004566) * 1000000000000000 + 716856371145661) * 1000000000000000 + 495017464636227) * 1000000000000000 + 990766060182069) * 1000000000000000 + 580619227263186) * 1000000000000000 + 784278366419412) * 1000000000000000 + 990788378460072) * 1000000000000000 + 151491182453903) * 1000000000000000 + 464635014543030) * 1000000000000000 + 67406396898734) * 1000000000000000 + 898757666652076) * 1000000000000000 + 466924435339520) * 1000000000000000 + 550520668672179) * 1000000000000000 + 187868073469591) * 1000000000000000 + 416574231889535) * 1000000000000000 + 810839350637545) * 1000000000000000 + 955436301742161) * 1000000000000000 + 995531427640712) * 1000000000000000 + 669892423137498) * 1000000000000000 + 313763476299180) * 1000000000000000 + 707782156342498) * 1000000000000000 + 958139700449592) * 1000000000000000 + 641992631042334) * 1000000000000000 + 117532636575969) * 1000000000000000 + 918834597066610) * 1000000000000000 + 608571633773601) * 1000000000000000 + 680738853300720) * 1000000000000000 + 549758976575464) * 1000000000000000 + 71427315323118) * 1000000000000000 + 976341460902211) * 1000000000000000 + 642514065822400) * 1000000000000000 + 464298467108126) * 1000000000000000 + 494892274847939) * 1000000000000000 + 94531006263505) * 1000000000000000 + 41866897808531) * 1000000000000000 + 787155394727728) * 1000000000000000 + 668511979885990) * 1000000000000000 + 750658706611844) * 1000000000000000 + 979990444548463) * 1000000000000000 + 325970377779545) * 1000000000000000 + 854064882891519) * 1000000000000000 + 257603696141029) * 1000000000000000 + 857481443021110) * 1000000000000000 + 739402187061787) * 1000000000000000 + 616996408003126) * 1000000000000000 + 375977460587587) * 1000000000000000 + 65676782700555) * 1000000000000000 + 625822646821710) * 1000000000000000 + 716880859697495) * 1000000000000000 + 794718536108320)
  | 7 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((893 * 1000000000000000 + 746915288513577) * 1000000000000000 + 19222807793733) * 1000000000000000 + 759696128046452) * 1000000000000000 + 286277838201305) * 1000000000000000 + 907741744724662) * 1000000000000000 + 623578543972638) * 1000000000000000 + 799588249439485) * 1000000000000000 + 358496176221916) * 1000000000000000 + 496127013957439) * 1000000000000000 + 153786613656836) * 1000000000000000 + 825116532557281) * 1000000000000000 + 991684991824636) * 1000000000000000 + 728895203372799) * 1000000000000000 + 638880305460514) * 1000000000000000 + 236745720646596) * 1000000000000000 + 676412750375693) * 1000000000000000 + 229982733175371) * 1000000000000000 + 175885131760521) * 1000000000000000 + 592521621606473) * 1000000000000000 + 446292993478789) * 1000000000000000 + 844927669094497) * 1000000000000000 + 268299045769957) * 1000000000000000 + 380495609293787) * 1000000000000000 + 422403158816909) * 1000000000000000 + 592651637764444) * 1000000000000000 + 270481043998565) * 1000000000000000 + 740264011908637) * 1000000000000000 + 359909827730032) * 1000000000000000 + 25659729860847) * 1000000000000000 + 686596004949356) * 1000000000000000 + 338809533060224) * 1000000000000000 + 572473480891022) * 1000000000000000 + 989779526476224) * 1000000000000000 + 417584567425463) * 1000000000000000 + 487337660585733) * 1000000000000000 + 652002938372242) * 1000000000000000 + 654550096720835) * 1000000000000000 + 595687921810369) * 1000000000000000 + 831218931385906) * 1000000000000000 + 109945112742220) * 1000000000000000 + 63994062339966) * 1000000000000000 + 475137549800376) * 1000000000000000 + 298892228670509) * 1000000000000000 + 426139550627595) * 1000000000000000 + 623209060832658) * 1000000000000000 + 53008792341978) * 1000000000000000 + 576495754852237) * 1000000000000000 + 591569934160904) * 1000000000000000 + 797639590979480) * 1000000000000000 + 4927940366826) * 1000000000000000 + 756145109745013) * 1000000000000000 + 654724606487323) * 1000000000000000 + 842628461243992) * 1000000000000000 + 905965420651125) * 1000000000000000 + 660866667937574) * 1000000000000000 + 270386332618610) * 1000000000000000 + 909508678516900) * 1000000000000000 + 712388071447211) * 1000000000000000 + 943205279953823) * 1000000000000000 + 132757382599174) * 1000000000000000 + 599221778033234) * 1000000000000000 + 694794813822013) * 1000000000000000 + 559176665340992) * 1000000000000000 + 478461873674855) * 1000000000000000 + 230772121359596) * 1000000000000000 + 873077915793162) * 1000000000000000 + 519821012244769) * 1000000000000000 + 546135018689724) * 1000000000000000 + 252993825311445) * 1000000000000000 + 976531285451419) * 1000000000000000 + 187228001633804) * 1000000000000000 + 290706666073713) * 1000000000000000 + 176522063555549) * 1000000000000000 + 531629540113649) * 1000000000000000 + 975655291881981) * 1000000000000000 + 947451653003324) * 1000000000000000 + 694553917048532) * 1000000000000000 + 708314263040097) * 1000000000000000 + 484217782225859) * 1000000000000000 + 798939698044187) * 1000000000000000 + 980195719775262) * 1000000000000000 + 682009086470599)
  | 8 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((212 * 1000000000000000 + 222885162202827) * 1000000000000000 + 61588340913844) * 1000000000000000 + 682019288103053) * 1000000000000000 + 192174818926676) * 1000000000000000 + 312453528823487) * 1000000000000000 + 902745196141557) * 1000000000000000 + 442863543443478) * 1000000000000000 + 415092643890553) * 1000000000000000 + 730400070660365) * 1000000000000000 + 944760298610895) * 1000000000000000 + 51290052036573) * 1000000000000000 + 791383761336593) * 1000000000000000 + 63534374970330) * 1000000000000000 + 168399865705710) * 1000000000000000 + 492244134617722) * 1000000000000000 + 840774565394312) * 1000000000000000 + 649577463790790) * 1000000000000000 + 356596256871826) * 1000000000000000 + 953941391806122) * 1000000000000000 + 994596237985701) * 1000000000000000 + 221234235593222) * 1000000000000000 + 943640478866971) * 1000000000000000 + 864780197377498) * 1000000000000000 + 875102492454933) * 1000000000000000 + 14142549662170) * 1000000000000000 + 590330472991445) * 1000000000000000 + 43363066895762) * 1000000000000000 + 764128002270605) * 1000000000000000 + 223437410542617) * 1000000000000000 + 71959539276067) * 1000000000000000 + 803934523113488) * 1000000000000000 + 101074678889893) * 1000000000000000 + 411494291563303) * 1000000000000000 + 384268323994909) * 1000000000000000 + 723981096938551) * 1000000000000000 + 989221569130503) * 1000000000000000 + 193833134753306) * 1000000000000000 + 268393760479235) * 1000000000000000 + 633579255781810) * 1000000000000000 + 649464076155992) * 1000000000000000 + 641345051859653) * 1000000000000000 + 96616480425683) * 1000000000000000 + 9256403649489) * 1000000000000000 + 610431085691562) * 1000000000000000 + 197050821559053) * 1000000000000000 + 71514028809090) * 1000000000000000 + 568296779275909) * 1000000000000000 + 88888911139514) * 1000000000000000 + 757627351341663) * 1000000000000000 + 162097504667556) * 1000000000000000 + 618418430786928) * 1000000000000000 + 454024779603066) * 1000000000000000 + 54224542034719) * 1000000000000000 + 485090570657849) * 1000000000000000 + 670504492570767) * 1000000000000000 + 99730998060235) * 1000000000000000 + 417197010492037) * 1000000000000000 + 969919868924933) * 1000000000000000 + 979918452682936) * 1000000000000000 + 554145611620831) * 1000000000000000 + 708335012225494) * 1000000000000000 + 517025749840165) * 1000000000000000 + 912096074963029) * 1000000000000000 + 499818113585600) * 1000000000000000 + 926138570942555) * 1000000000000000 + 511366230990351) * 1000000000000000 + 882925325145260) * 1000000000000000 + 874773630266922) * 1000000000000000 + 505231679058414) * 1000000000000000 + 685105196165428) * 1000000000000000 + 967027485489168) * 1000000000000000 + 686389559169301) * 1000000000000000 + 945331271048998) * 1000000000000000 + 371062162402182) * 1000000000000000 + 30254795635680) * 1000000000000000 + 55640327908792) * 1000000000000000 + 888341955593299) * 1000000000000000 + 298739944015779) * 1000000000000000 + 45174306938477) * 1000000000000000 + 206040834896304) * 1000000000000000 + 129492220635951) * 1000000000000000 + 371906389089255)
  | 9 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((464 * 1000000000000000 + 513527686789362) * 1000000000000000 + 364658110226444) * 1000000000000000 + 899499705376901) * 1000000000000000 + 245740977351676) * 1000000000000000 + 941319013500755) * 1000000000000000 + 636435576064156) * 1000000000000000 + 208137381168697) * 1000000000000000 + 796755251909891) * 1000000000000000 + 703894937782903) * 1000000000000000 + 731713194960242) * 1000000000000000 + 956260751392971) * 1000000000000000 + 722256932500864) * 1000000000000000 + 624192645360538) * 1000000000000000 + 875777073502737) * 1000000000000000 + 27973678677691) * 1000000000000000 + 93877389403411) * 1000000000000000 + 959565225331714) * 1000000000000000 + 432897965456125) * 1000000000000000 + 252462798504480) * 1000000000000000 + 79438116748258) * 1000000000000000 + 358524419716244) * 1000000000000000 + 152555118653045) * 1000000000000000 + 340197507405434) * 1000000000000000 + 130328761321230) * 1000000000000000 + 98519263574257) * 1000000000000000 + 142106958440414) * 1000000000000000 + 812112656322308) * 1000000000000000 + 916067261251040) * 1000000000000000 + 707358904329815) * 1000000000000000 + 707526208244201) * 1000000000000000 + 585227063113584) * 1000000000000000 + 805573881926766) * 1000000000000000 + 823801717505038) * 1000000000000000 + 574725778406271) * 1000000000000000 + 86771132869894) * 1000000000000000 + 550839759203576) * 1000000000000000 + 484165767796821) * 1000000000000000 + 105290428397077) * 1000000000000000 + 868361010862123) * 1000000000000000 + 213875722130906) * 1000000000000000 + 684180901361021) * 1000000000000000 + 9609648283619) * 1000000000000000 + 181939092933085) * 1000000000000000 + 16936522914301) * 1000000000000000 + 980895571060735) * 1000000000000000 + 209193125794659) * 1000000000000000 + 999967282465931) * 1000000000000000 + 255097188986306) * 1000000000000000 + 837132644021496) * 1000000000000000 + 577470303125410) * 1000000000000000 + 691076499844943) * 1000000000000000 + 178292093832566) * 1000000000000000 + 982836522734415) * 1000000000000000 + 948895349040785) * 1000000000000000 + 310918342877357) * 1000000000000000 + 671471214408008) * 1000000000000000 + 813612390680382) * 1000000000000000 + 885574431970046) * 1000000000000000 + 970253156179742) * 1000000000000000 + 511896855239556) * 1000000000000000 + 539191375414539) * 1000000000000000 + 762413048215234) * 1000000000000000 + 802380185090091) * 1000000000000000 + 77621713161360) * 1000000000000000 + 929252158006910) * 1000000000000000 + 372008181831855) * 1000000000000000 + 657624486062993) * 1000000000000000 + 766701344326162) * 1000000000000000 + 742339745406876) * 1000000000000000 + 773731702665124) * 1000000000000000 + 995686213718678) * 1000000000000000 + 924106575407196) * 1000000000000000 + 873878257453316) * 1000000000000000 + 346886380253240) * 1000000000000000 + 443077650446066) * 1000000000000000 + 889803537350216) * 1000000000000000 + 634766118649426) * 1000000000000000 + 171967795212634) * 1000000000000000 + 556812010814058) * 1000000000000000 + 779116771147826) * 1000000000000000 + 768204505777587) * 1000000000000000 + 309803988167639)
  | 10 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((2412289686 * 1000000000000000 + 215706462360795) * 1000000000000000 + 892553700368951) * 1000000000000000 + 812878634784068) * 1000000000000000 + 265866551477919) * 1000000000000000 + 665871660243942) * 1000000000000000 + 202206212828148) * 1000000000000000 + 32807878104481) * 1000000000000000 + 127059725860533) * 1000000000000000 + 49357305376645) * 1000000000000000 + 338508996527899) * 1000000000000000 + 393173651606916) * 1000000000000000 + 612520413019690) * 1000000000000000 + 421616956798457) * 1000000000000000 + 231321464010445) * 1000000000000000 + 111966661605090) * 1000000000000000 + 491618459978398) * 1000000000000000 + 294648169036623) * 1000000000000000 + 157113362038611) * 1000000000000000 + 335587695880759) * 1000000000000000 + 362331907410973) * 1000000000000000 + 323545487473052) * 1000000000000000 + 577071928744130) * 1000000000000000 + 201405405479252) * 1000000000000000 + 279114654910021) * 1000000000000000 + 179570375115603) * 1000000000000000 + 284308171035948) * 1000000000000000 + 172952368943324) * 1000000000000000 + 454649505238289) * 1000000000000000 + 391362808003141) * 1000000000000000 + 478263293429043) * 1000000000000000 + 7112710328436) * 1000000000000000 + 90633823438862) * 1000000000000000 + 655719892547444) * 1000000000000000 + 741704364883583) * 1000000000000000 + 663130591475106) * 1000000000000000 + 51578951961328) * 1000000000000000 + 759383331271144) * 1000000000000000 + 743120893061121) * 1000000000000000 + 15967359701787) * 1000000000000000 + 992104654663331) * 1000000000000000 + 28694908776314) * 1000000000000000 + 105484432584633) * 1000000000000000 + 796915046241678) * 1000000000000000 + 248240744228281) * 1000000000000000 + 810686170026739) * 1000000000000000 + 834175878056331) * 1000000000000000 + 127917627235750) * 1000000000000000 + 493730438637264) * 1000000000000000 + 219602004101618) * 1000000000000000 + 591102249027158) * 1000000000000000 + 777282282075562) * 1000000000000000 + 836672791570269) * 1000000000000000 + 933176079685659) * 1000000000000000 + 959791943766912) * 1000000000000000 + 502784308374903) * 1000000000000000 + 630044869634602) * 1000000000000000 + 127783645372951) * 1000000000000000 + 658315490525087) * 1000000000000000 + 600377617863555) * 1000000000000000 + 74427408373803) * 1000000000000000 + 955904744778939) * 1000000000000000 + 320435092882998) * 1000000000000000 + 540162687132805) * 1000000000000000 + 381339815703846) * 1000000000000000 + 16555318847858) * 1000000000000000 + 851867450671190) * 1000000000000000 + 720199798091073) * 1000000000000000 + 310192593889465) * 1000000000000000 + 250266709271683) * 1000000000000000 + 828643637217861) * 1000000000000000 + 961587895918729) * 1000000000000000 + 661001960469280) * 1000000000000000 + 400695618042717) * 1000000000000000 + 397336758979162) * 1000000000000000 + 165275327921855) * 1000000000000000 + 524934139727374) * 1000000000000000 + 604777022625742)
  | _ => 0

def compactCount119 (k : Nat) : Nat := match k with
  | 9 => 1
  | 8 => 14
  | 7 => 120
  | 6 => 231
  | 5 => 70
  | 4 => 6
  | _ => 0

def compactPath119 (k : Nat) (i : Nat) : Nat := match k with
  | 9 => 0
  | 8 => readCompactBits compactWords119 (16 + 12*i) 12
  | 7 => let v := readCompactBits compactWords119 (1683 + 16*i) 16
    (readCompactBits compactWords119 (1515 + 12*(v >>> 12)) 12) ||| ((v &&& 4095) <<< 12)
  | 6 => let v := readCompactBits compactWords119 (16684 + 19*i) 19
    (readCompactBits compactWords119 (14884 + 24*(v >>> 12)) 24) ||| ((v &&& 4095) <<< 24)
  | 5 => let v := readCompactBits compactWords119 (39037 + 18*i) 18
    (readCompactBits compactWords119 (37309 + 36*(v >>> 12)) 36) ||| ((v &&& 4095) <<< 36)
  | 4 => let v := readCompactBits compactWords119 (44484 + 15*i) 15
    (readCompactBits compactWords119 (44244 + 48*(v >>> 12)) 48) ||| ((v &&& 4095) <<< 48)
  | _ => 0

def compactLive119 (k : Nat) (i : Nat) : Nat := match k with
  | 9 => readCompactBits compactWords119 (0 + 6*i) 6
  | 8 => readCompactBits compactWords119 (184 + 7*i) 7
  | 7 => readCompactBits compactWords119 (3603 + 8*i) 8
  | 6 => readCompactBits compactWords119 (21073 + 9*i) 9
  | 5 => readCompactBits compactWords119 (40297 + 10*i) 10
  | 4 => readCompactBits compactWords119 (44574 + 11*i) 11
  | _ => 0

def compactPoolIDs119 (k : Nat) (i : Nat) : List Nat := match k with
  | 9 => let v := readCompactBits compactWords119 (12 + 4*i) 4
    let n := v >>> 2
    let bits := readCompactBits compactWords119 (6 + 2*(v &&& 3)) (2*n)
    compactIDsFromBits bits 2 n
  | 8 => let v := readCompactBits compactWords119 (887 + 11*i) 11
    let n := v >>> 7
    let bits := readCompactBits compactWords119 (282 + 5*(v &&& 127)) (5*n)
    compactIDsFromBits bits 5 n
  | 7 => let v := readCompactBits compactWords119 (8391 + 14*i) 14
    let n := v >>> 10
    let bits := readCompactBits compactWords119 (4563 + 6*(v &&& 1023)) (6*n)
    compactIDsFromBits bits 6 n
  | 6 => let v := readCompactBits compactWords119 (24657 + 11*i) 11
    let n := v >>> 8
    let bits := readCompactBits compactWords119 (23152 + 7*(v &&& 255)) (7*n)
    compactIDsFromBits bits 7 n
  | 5 => let v := readCompactBits compactWords119 (41032 + 5*i) 5
    let n := v >>> 3
    let bits := readCompactBits compactWords119 (40997 + 7*(v &&& 7)) (7*n)
    compactIDsFromBits bits 7 n
  | 4 => let v := readCompactBits compactWords119 (44640 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords119 (44640 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket119 (k : Nat) (i : Nat) : List Nat := match k with
  | 8 => let d := readCompactBits compactWords119 (1041 + 5*(i % 9)) 5
    let off := ((i/9 + d) % 33)
    let v := readCompactBits compactWords119 (1086 + 13*off) 13
    if v >>> 5 == (i/104729)%251 then [v &&& 31] else []
  | 7 => let d := readCompactBits compactWords119 (10071 + 7*(i % 75)) 7
    let off := ((i/75 + d) % 268)
    let v := readCompactBits compactWords119 (10596 + 16*off) 16
    if v >>> 8 == (i/104729)%251 then [v &&& 255] else []
  | 6 => let d := readCompactBits compactWords119 (27198 + 7*(i % 150)) 7
    let off := ((i/150 + d) % 533)
    let v := readCompactBits compactWords119 (28248 + 17*off) 17
    if v >>> 9 == (i/104729)%251 then [v &&& 511] else []
  | 5 => let d := readCompactBits compactWords119 (41382 + 6*(i % 45)) 6
    let off := ((i/45 + d) % 162)
    let v := readCompactBits compactWords119 (41652 + 16*off) 16
    if v >>> 8 == (i/104729)%251 then [v &&& 255] else []
  | 4 => let d := readCompactBits compactWords119 (44652 + 2*(i % 4)) 2
    let off := ((i/4 + d) % 14)
    let v := readCompactBits compactWords119 (44660 + 12*off) 12
    if v >>> 4 == (i/104729)%251 then [v &&& 15] else []
  | _ => []

def samplesP89 : Nat → Bits
  | 0 => 0x5ff532fedaa69a
  | 3 => ~~~(0x4202ed80a3ed0 : Bits)
  | 4 => ~~~(0x811714681a2ae : Bits)
  | 6 => 0x6ff86d5fad3ae4
  | _ => 0

def samplesQ89 : Nat → Bits
  | 0 => 0x20820512100212
  | 3 => ~~~(0x7affd5fabfffd6 : Bits)
  | 4 => 0xa0050600c0d00
  | 6 => 0x10418088a000c4
  | _ => 0

def compactPerms89 : Array (List Nat) := ([[], [100], [67], [67, 100], [99, 100], [99], [48], [48, 100], [48, 67], [48, 67, 100], [48, 99, 100], [48, 99], [64, 67], [64, 67, 100], [64], [64, 100], [64, 99], [64, 99, 100], [96, 99, 100], [96, 99], [96, 100], [96], [96, 67, 100], [96, 67]] : List (List Nat)).toArray

def compactDomains89 : Array (Sig × Nat) := ([(subcube 1 0, 4), (subcube 8 0, 4), (subcube 16 0, 4), (subcube 64 0, 4)] : List (Sig × Nat)).toArray

def compactWords89 : Nat → Nat
  | 0 => ((((((((((((((((((((((((294656439960 * 1000000000000000 + 772755724270981) * 1000000000000000 + 894039272736672) * 1000000000000000 + 70157973526714) * 1000000000000000 + 885907169175997) * 1000000000000000 + 475757062966248) * 1000000000000000 + 927381809867256) * 1000000000000000 + 50206062461231) * 1000000000000000 + 593845492657417) * 1000000000000000 + 518693997952960) * 1000000000000000 + 319926713911968) * 1000000000000000 + 436170623689926) * 1000000000000000 + 59597772359539) * 1000000000000000 + 457509213031534) * 1000000000000000 + 392500750424549) * 1000000000000000 + 603978896760548) * 1000000000000000 + 894712362476718) * 1000000000000000 + 539190174920216) * 1000000000000000 + 526189865693955) * 1000000000000000 + 441998574782942) * 1000000000000000 + 491962376378279) * 1000000000000000 + 864347362688775) * 1000000000000000 + 61042170901850) * 1000000000000000 + 360675918100412) * 1000000000000000 + 349321111277135)
  | _ => 0

def compactCount89 (k : Nat) : Nat := match k with
  | 6 => 1
  | 5 => 1
  | 4 => 3
  | 3 => 2
  | _ => 0

def compactPath89 (k : Nat) (i : Nat) : Nat := match k with
  | 6 => 0
  | 5 => readCompactBits compactWords89 (18 + 12*i) 12
  | 4 => let v := readCompactBits compactWords89 (197 + 12*i) 12
    (readCompactBits compactWords89 (185 + 12*(v >>> 12)) 12) ||| ((v &&& 4095) <<< 12)
  | 3 => let v := readCompactBits compactWords89 (997 + 13*i) 13
    (readCompactBits compactWords89 (949 + 24*(v >>> 12)) 24) ||| ((v &&& 4095) <<< 24)
  | _ => 0

def compactLive89 (k : Nat) (i : Nat) : Nat := match k with
  | 6 => readCompactBits compactWords89 (0 + 4*i) 4
  | 5 => readCompactBits compactWords89 (30 + 5*i) 5
  | 4 => readCompactBits compactWords89 (233 + 6*i) 6
  | 3 => readCompactBits compactWords89 (1023 + 7*i) 7
  | _ => 0

def compactPoolIDs89 (k : Nat) (i : Nat) : List Nat := match k with
  | 6 => let v := readCompactBits compactWords89 (12 + 6*i) 6
    let n := v >>> 3
    let bits := readCompactBits compactWords89 (4 + 2*(v &&& 7)) (2*n)
    compactIDsFromBits bits 2 n
  | 5 => let v := readCompactBits compactWords89 (43 + 6*i) 6
    let n := v >>> 3
    let bits := readCompactBits compactWords89 (35 + 2*(v &&& 7)) (2*n)
    compactIDsFromBits bits 2 n
  | 4 => let v := readCompactBits compactWords89 (257 + 4*i) 4
    let n := v >>> 2
    let bits := readCompactBits compactWords89 (251 + 2*(v &&& 3)) (2*n)
    compactIDsFromBits bits 2 n
  | 3 => let v := readCompactBits compactWords89 (1041 + 4*i) 4
    let n := v >>> 2
    let bits := readCompactBits compactWords89 (1037 + 2*(v &&& 3)) (2*n)
    compactIDsFromBits bits 2 n
  | _ => []

def compactBucket89 (k : Nat) (i : Nat) : List Nat := match k with
  | 5 => let d := readCompactBits compactWords89 (49 + 3*(i % 2)) 3
    let off := ((i/2 + d) % 10)
    let v := readCompactBits compactWords89 (55 + 13*off) 13
    if v >>> 5 == (i/104729)%251 then [v &&& 31] else []
  | 4 => let d := readCompactBits compactWords89 (269 + 2*(i % 10)) 2
    let off := ((i/10 + d) % 44)
    let v := readCompactBits compactWords89 (289 + 15*off) 15
    if v >>> 7 == (i/104729)%251 then [v &&& 127] else []
  | 3 => let d := readCompactBits compactWords89 (1049 + 1*(i % 3)) 1
    let off := ((i/3 + d) % 13)
    let v := readCompactBits compactWords89 (1052 + 14*off) 14
    if v >>> 6 == (i/104729)%251 then [v &&& 63] else []
  | _ => []

def samplesP121 : Nat → Bits
  | 0 => (((41903962 * 1000000000000000 + 435802342764907) * 1000000000000000 + 34366517992247) * 1000000000000000 + 471937732127018)
  | 3 => ~~~((((11974140 * 1000000000000000 + 125341405740077) * 1000000000000000 + 201259499307397) * 1000000000000000 + 61829106592176) : Bits)
  | 4 => ~~~((((1126101 * 1000000000000000 + 598157812106133) * 1000000000000000 + 628009396631822) * 1000000000000000 + 383873840545118) : Bits)
  | 5 => (((44516949 * 1000000000000000 + 861997927217555) * 1000000000000000 + 355555404252103) * 1000000000000000 + 170700297008144)
  | 6 => (((46393760 * 1000000000000000 + 198835644816445) * 1000000000000000 + 822377862035788) * 1000000000000000 + 39355659536852)
  | _ => 0

def samplesQ121 : Nat → Bits
  | 0 => (((5998008 * 1000000000000000 + 791332700806198) * 1000000000000000 + 727092366301314) * 1000000000000000 + 70246726838306)
  | 3 => ~~~((((35894480 * 1000000000000000 + 100472080919207) * 1000000000000000 + 511904669945475) * 1000000000000000 + 236657855724470) : Bits)
  | 4 => (((1219269 * 1000000000000000 + 383411187912643) * 1000000000000000 + 946703721452402) * 1000000000000000 + 707113187312128)
  | 5 => (((3417380 * 1000000000000000 + 469657674871260) * 1000000000000000 + 719284566711886) * 1000000000000000 + 34194428465168)
  | 6 => (((1683699 * 1000000000000000 + 137401057853970) * 1000000000000000 + 885994041744333) * 1000000000000000 + 708372673053060)
  | _ => 0

def compactPerms121 : Array (List Nat) := ([[], [99], [48], [48, 99], [96, 99], [96], [84], [84, 99], [84, 48], [84, 48, 99], [84, 96, 99], [84, 96]] : List (List Nat)).toArray

def compactDomains121 : Array (Sig × Nat) := ([(subcube 16 0, 7)] : List (Sig × Nat)).toArray

def compactWords121 : Nat → Nat
  | 0 => 0x9f
  | _ => 0

def compactCount121 (k : Nat) : Nat := match k with
  | 7 => 1
  | _ => 0

def compactPath121 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => 0
  | _ => 0

def compactLive121 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => readCompactBits compactWords121 (0 + 5*i) 5
  | _ => 0

def compactPoolIDs121 (k : Nat) (i : Nat) : List Nat := match k with
  | 7 => let v := readCompactBits compactWords121 (6 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords121 (5 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket121 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP93 : Nat → Bits
  | 0 => ((((152 * 1000000000000000 + 652784141588504) * 1000000000000000 + 389680213849864) * 1000000000000000 + 694598159121897) * 1000000000000000 + 684192134584936)
  | 2 => ~~~(((((6 * 1000000000000000 + 30849782423263) * 1000000000000000 + 287384913940644) * 1000000000000000 + 171054243413405) * 1000000000000000 + 236110278279164) : Bits)
  | 3 => ((((198 * 1000000000000000 + 857784130565312) * 1000000000000000 + 264611272845909) * 1000000000000000 + 252830674136662) * 1000000000000000 + 278212521755836)
  | 4 => ((((192 * 1000000000000000 + 28506373421597) * 1000000000000000 + 216601307608980) * 1000000000000000 + 957211662160692) * 1000000000000000 + 725689784857924)
  | 6 => ~~~(((((25 * 1000000000000000 + 711018100122497) * 1000000000000000 + 828329811469753) * 1000000000000000 + 273367176644811) * 1000000000000000 + 232834720060524) : Bits)
  | _ => 0

def samplesQ93 : Nat → Bits
  | 0 => ((((53 * 1000000000000000 + 85473950356687) * 1000000000000000 + 159227200479839) * 1000000000000000 + 717812809086542) * 1000000000000000 + 268842484828232)
  | 2 => ((((6 * 1000000000000000 + 59305110870377) * 1000000000000000 + 215642816102811) * 1000000000000000 + 996820153238341) * 1000000000000000 + 980763298185218)
  | 3 => ((((6 * 1000000000000000 + 930031065633426) * 1000000000000000 + 633246344588376) * 1000000000000000 + 830715297860720) * 1000000000000000 + 71526225084580)
  | 4 => ((((13 * 1000000000000000 + 861607024550568) * 1000000000000000 + 130914819418456) * 1000000000000000 + 449714343478495) * 1000000000000000 + 597402532148224)
  | 6 => ~~~(((((179 * 1000000000000000 + 964503687603848) * 1000000000000000 + 344291348245201) * 1000000000000000 + 45199578714403) * 1000000000000000 + 41394531761390) : Bits)
  | _ => 0

def compactPerms93 : Array (List Nat) := ([[], [67], [48], [48, 67], [64, 67], [64]] : List (List Nat)).toArray

def compactDomains93 : Array (Sig × Nat) := ([(subcube 4 0, 7)] : List (Sig × Nat)).toArray

def compactWords93 : Nat → Nat
  | 0 => 0x9f
  | _ => 0

def compactCount93 (k : Nat) : Nat := match k with
  | 7 => 1
  | _ => 0

def compactPath93 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => 0
  | _ => 0

def compactLive93 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => readCompactBits compactWords93 (0 + 5*i) 5
  | _ => 0

def compactPoolIDs93 (k : Nat) (i : Nat) : List Nat := match k with
  | 7 => let v := readCompactBits compactWords93 (6 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords93 (5 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket93 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP91 : Nat → Bits
  | 0 => (((4683296309624 * 1000000000000000 + 683656433021445) * 1000000000000000 + 605045218182514) * 1000000000000000 + 352165855507506)
  | 1 => (((5418233549143 * 1000000000000000 + 529545639137080) * 1000000000000000 + 363498633538084) * 1000000000000000 + 747732622213700)
  | 3 => ~~~((((147191421967 * 1000000000000000 + 768901689952108) * 1000000000000000 + 108777323789263) * 1000000000000000 + 173327495755620) : Bits)
  | 4 => ~~~((((196171837501 * 1000000000000000 + 497696745848368) * 1000000000000000 + 442415114483838) * 1000000000000000 + 370543404160666) : Bits)
  | 6 => (((5884780137510 * 1000000000000000 + 571370563154075) * 1000000000000000 + 727951700338061) * 1000000000000000 + 394118279550856)
  | _ => 0

def samplesQ91 : Nat → Bits
  | 0 => (((1595427387125 * 1000000000000000 + 550477893342069) * 1000000000000000 + 808560196076288) * 1000000000000000 + 567243026272290)
  | 1 => (((864641976865 * 1000000000000000 + 212712260226201) * 1000000000000000 + 951000022354294) * 1000000000000000 + 262868788314628)
  | 3 => ~~~((((6126701651673 * 1000000000000000 + 785375469653825) * 1000000000000000 + 599937671796441) * 1000000000000000 + 49420856164206) : Bits)
  | 4 => (((208419443277 * 1000000000000000 + 361531161529570) * 1000000000000000 + 295181704073387) * 1000000000000000 + 991962549774400)
  | 6 => (((393085574106 * 1000000000000000 + 731567084363774) * 1000000000000000 + 577388400247540) * 1000000000000000 + 746292004160776)
  | _ => 0

def compactPerms91 : Array (List Nat) := ([[], [100], [48], [48, 100]] : List (List Nat)).toArray

def compactDomains91 : Array (Sig × Nat) := ([(subcube 2 0, 7)] : List (Sig × Nat)).toArray

def compactWords91 : Nat → Nat
  | 0 => 0x9f
  | _ => 0

def compactCount91 (k : Nat) : Nat := match k with
  | 7 => 1
  | _ => 0

def compactPath91 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => 0
  | _ => 0

def compactLive91 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => readCompactBits compactWords91 (0 + 5*i) 5
  | _ => 0

def compactPoolIDs91 (k : Nat) (i : Nat) : List Nat := match k with
  | 7 => let v := readCompactBits compactWords91 (6 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords91 (5 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket91 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP59 : Nat → Bits
  | 0 => ((((1257164 * 1000000000000000 + 271412992962898) * 1000000000000000 + 975584941251182) * 1000000000000000 + 202270327690438) * 1000000000000000 + 308737770499610)
  | 1 => ((((1556621 * 1000000000000000 + 530481470003554) * 1000000000000000 + 463756551286787) * 1000000000000000 + 460954808281530) * 1000000000000000 + 628793379573796)
  | 3 => ~~~(((((39511 * 1000000000000000 + 393505069736078) * 1000000000000000 + 438102860373023) * 1000000000000000 + 604845328145521) * 1000000000000000 + 63896210976308) : Bits)
  | 4 => ~~~(((((54304 * 1000000000000000 + 891739841790963) * 1000000000000000 + 689071151738803) * 1000000000000000 + 716707371376844) * 1000000000000000 + 968649879640970) : Bits)
  | 5 => ((((1469433 * 1000000000000000 + 657995715203219) * 1000000000000000 + 610318065353106) * 1000000000000000 + 920572416498093) * 1000000000000000 + 503937667922816)
  | _ => 0

def samplesQ59 : Nat → Bits
  | 0 => ((((427908 * 1000000000000000 + 723222606905787) * 1000000000000000 + 917266152201481) * 1000000000000000 + 558748292307338) * 1000000000000000 + 341222183371282)
  | 1 => ((((128793 * 1000000000000000 + 529663901359943) * 1000000000000000 + 819439550035447) * 1000000000000000 + 554177242784220) * 1000000000000000 + 903153400270852)
  | 3 => ~~~(((((1645395 * 1000000000000000 + 278421859088450) * 1000000000000000 + 605270683287072) * 1000000000000000 + 695216479032331) * 1000000000000000 + 661754725298038) : Bits)
  | 4 => ((((55126 * 1000000000000000 + 36292356500754) * 1000000000000000 + 991055129853805) * 1000000000000000 + 755262489523995) * 1000000000000000 + 263303957881952)
  | 5 => ((((215768 * 1000000000000000 + 668320083543447) * 1000000000000000 + 906721212618478) * 1000000000000000 + 11313515248872) * 1000000000000000 + 25974073682176)
  | _ => 0

def compactPerms59 : Array (List Nat) := ([[], [48]] : List (List Nat)).toArray

def compactDomains59 : Array (Sig × Nat) := ([(subcube 2 0, 5), (subcube 32 0, 5), (subcube 0 2, 5), (subcube 1 0, 4), (subcube 8 0, 4), (subcube 16 2, 4)] : List (Sig × Nat)).toArray

def compactWords59 : Nat → Nat
  | 0 => ((18541 * 1000000000000000 + 283189251424103) * 1000000000000000 + 378764353969439)
  | _ => 0

def compactCount59 (k : Nat) : Nat := match k with
  | 6 => 1
  | 5 => 1
  | 4 => 1
  | _ => 0

def compactPath59 (k : Nat) (i : Nat) : Nat := match k with
  | 6 => 0
  | 5 => readCompactBits compactWords59 (29 + 12*i) 12
  | 4 => let v := readCompactBits compactWords59 (83 + 12*i) 12
    (readCompactBits compactWords59 (71 + 12*(v >>> 12)) 12) ||| ((v &&& 4095) <<< 12)
  | _ => 0

def compactLive59 (k : Nat) (i : Nat) : Nat := match k with
  | 6 => readCompactBits compactWords59 (0 + 5*i) 5
  | 5 => readCompactBits compactWords59 (41 + 6*i) 6
  | 4 => readCompactBits compactWords59 (95 + 7*i) 7
  | _ => 0

def compactPoolIDs59 (k : Nat) (i : Nat) : List Nat := match k with
  | 6 => let v := readCompactBits compactWords59 (23 + 6*i) 6
    let n := v >>> 3
    let bits := readCompactBits compactWords59 (5 + 3*(v &&& 7)) (3*n)
    compactIDsFromBits bits 3 n
  | 5 => let v := readCompactBits compactWords59 (55 + 6*i) 6
    let n := v >>> 3
    let bits := readCompactBits compactWords59 (47 + 2*(v &&& 7)) (2*n)
    compactIDsFromBits bits 2 n
  | 4 => let v := readCompactBits compactWords59 (102 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords59 (102 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket59 (k : Nat) (i : Nat) : List Nat := match k with
  | 5 => let d := readCompactBits compactWords59 (61 + 1*(i % 1)) 1
    let off := ((i/1 + d) % 1)
    let v := readCompactBits compactWords59 (62 + 9*off) 9
    if v >>> 1 == (i/104729)%251 then [v &&& 1] else []
  | 4 => let d := readCompactBits compactWords59 (104 + 1*(i % 1)) 1
    let off := ((i/1 + d) % 1)
    let v := readCompactBits compactWords59 (105 + 9*off) 9
    if v >>> 1 == (i/104729)%251 then [v &&& 1] else []
  | _ => []

def samplesP123 : Nat → Bits
  | 0 => (((((((((((27670088479 * 1000000000000000 + 958427491836376) * 1000000000000000 + 138074036784458) * 1000000000000000 + 45060820285001) * 1000000000000000 + 471435717668392) * 1000000000000000 + 296821968420981) * 1000000000000000 + 863923690449433) * 1000000000000000 + 73517617692463) * 1000000000000000 + 781282317847916) * 1000000000000000 + 888729414847890) * 1000000000000000 + 516119126021685) * 1000000000000000 + 222107683047506)
  | 1 => (((((((((((30560675928 * 1000000000000000 + 57814582097378) * 1000000000000000 + 464065742602476) * 1000000000000000 + 594131970264205) * 1000000000000000 + 151129251071943) * 1000000000000000 + 634429489545777) * 1000000000000000 + 39295323949084) * 1000000000000000 + 545514204145569) * 1000000000000000 + 18506975456752) * 1000000000000000 + 225422900160230) * 1000000000000000 + 513445437509417) * 1000000000000000 + 446270481466500)
  | 3 => ~~~((((((((((((7976408283 * 1000000000000000 + 509584114279457) * 1000000000000000 + 63866552270378) * 1000000000000000 + 962113197843050) * 1000000000000000 + 526095299079431) * 1000000000000000 + 561876709529349) * 1000000000000000 + 745449425646771) * 1000000000000000 + 657676530143244) * 1000000000000000 + 64226270788112) * 1000000000000000 + 792918070755224) * 1000000000000000 + 15381814035458) * 1000000000000000 + 10687928749796) : Bits)
  | 4 => ~~~((((((((((((371026270 * 1000000000000000 + 500704926152752) * 1000000000000000 + 628849178454576) * 1000000000000000 + 806274164676300) * 1000000000000000 + 705755209158787) * 1000000000000000 + 196444556140083) * 1000000000000000 + 474005824255482) * 1000000000000000 + 886877807307297) * 1000000000000000 + 100628719091655) * 1000000000000000 + 83197805123383) * 1000000000000000 + 646603353479794) * 1000000000000000 + 673304802159930) : Bits)
  | 5 => (((((((((((29540403786 * 1000000000000000 + 288292646910481) * 1000000000000000 + 417460511792080) * 1000000000000000 + 284541987987815) * 1000000000000000 + 185013238324282) * 1000000000000000 + 328071065158685) * 1000000000000000 + 43518893127014) * 1000000000000000 + 724666076056878) * 1000000000000000 + 491864433457334) * 1000000000000000 + 431967574120095) * 1000000000000000 + 105679056443976) * 1000000000000000 + 837066553270304)
  | 6 => (((((((((((31163630570 * 1000000000000000 + 30389797055494) * 1000000000000000 + 94511486409581) * 1000000000000000 + 991290929913473) * 1000000000000000 + 356871540587685) * 1000000000000000 + 550517109920690) * 1000000000000000 + 646908903938822) * 1000000000000000 + 563167536236332) * 1000000000000000 + 822234053949835) * 1000000000000000 + 134136522790527) * 1000000000000000 + 868660301776712) * 1000000000000000 + 290082682982184)
  | _ => 0

def samplesQ123 : Nat → Bits
  | 0 => (((((((((((3988448090 * 1000000000000000 + 755586481212640) * 1000000000000000 + 637788690068974) * 1000000000000000 + 381284311542170) * 1000000000000000 + 46192687951125) * 1000000000000000 + 19638768781599) * 1000000000000000 + 241334153526985) * 1000000000000000 + 681620107161134) * 1000000000000000 + 534842480426121) * 1000000000000000 + 102161144985758) * 1000000000000000 + 544223043492126) * 1000000000000000 + 23337019260994)
  | 1 => (((((((((((1099533663 * 1000000000000000 + 510344932089364) * 1000000000000000 + 988513443266111) * 1000000000000000 + 437254837649362) * 1000000000000000 + 798282879841297) * 1000000000000000 + 700691173093067) * 1000000000000000 + 54329056172452) * 1000000000000000 + 171695730997294) * 1000000000000000 + 472391766384699) * 1000000000000000 + 299892015204846) * 1000000000000000 + 355024807834354) * 1000000000000000 + 515441946199044)
  | 3 => ~~~((((((((((((23681394380 * 1000000000000000 + 599313253937377) * 1000000000000000 + 857341466476357) * 1000000000000000 + 922678405944271) * 1000000000000000 + 908115923132196) * 1000000000000000 + 951253821701545) * 1000000000000000 + 208012624059546) * 1000000000000000 + 996090722251810) * 1000000000000000 + 614986177493264) * 1000000000000000 + 527786697634813) * 1000000000000000 + 306256161710347) * 1000000000000000 + 830481666432750) : Bits)
  | 4 => (((((((((((374890570 * 1000000000000000 + 997548641830522) * 1000000000000000 + 884447918799071) * 1000000000000000 + 265561659667411) * 1000000000000000 + 580080417324991) * 1000000000000000 + 536462061462449) * 1000000000000000 + 223223961678489) * 1000000000000000 + 380156013091635) * 1000000000000000 + 223808174449775) * 1000000000000000 + 492020765821537) * 1000000000000000 + 86118230021759) * 1000000000000000 + 117696525144192)
  | 5 => (((((((((((2118823544 * 1000000000000000 + 935565186851713) * 1000000000000000 + 612736618591395) * 1000000000000000 + 337101439963821) * 1000000000000000 + 235650962308831) * 1000000000000000 + 800986936281738) * 1000000000000000 + 332165909209114) * 1000000000000000 + 592295657929531) * 1000000000000000 + 555592169319442) * 1000000000000000 + 151080425122772) * 1000000000000000 + 27127062173260) * 1000000000000000 + 52009926557728)
  | 6 => (((((((((((502389878 * 1000000000000000 + 251410030010997) * 1000000000000000 + 257694339662926) * 1000000000000000 + 575382352420184) * 1000000000000000 + 896295979186723) * 1000000000000000 + 281949770706285) * 1000000000000000 + 655602453415779) * 1000000000000000 + 256064016150913) * 1000000000000000 + 882605097835701) * 1000000000000000 + 420340212931780) * 1000000000000000 + 424245851061192) * 1000000000000000 + 110836555057672)
  | _ => 0

def compactPerms123 : Array (List Nat) := ([[], [48]] : List (List Nat)).toArray

def compactDomains123 : Array (Sig × Nat) := ([(subcube 2 0, 8), (subcube 16 0, 8), (subcube 32 0, 8), (subcube 1 0, 7), (subcube 8 0, 7), (subcube 64 0, 7), (subcube 0 2, 6), (subcube 3 0, 5), (subcube 9 0, 5), (subcube 64 2, 5), (subcube 65 0, 4), (subcube 72 0, 4)] : List (Sig × Nat)).toArray

def compactWords123 : Nat → Nat
  | 0 => (((((((((((((((((((((((((((((((((((((((((((((((((41 * 1000000000000000 + 643610632587481) * 1000000000000000 + 204479980177600) * 1000000000000000 + 826758609998489) * 1000000000000000 + 933144965876585) * 1000000000000000 + 469852674326818) * 1000000000000000 + 800656954704086) * 1000000000000000 + 325953818297002) * 1000000000000000 + 890929595263950) * 1000000000000000 + 405745697579529) * 1000000000000000 + 680731808885135) * 1000000000000000 + 817500506988429) * 1000000000000000 + 890671516609189) * 1000000000000000 + 604095828382029) * 1000000000000000 + 396211864629000) * 1000000000000000 + 655618246846541) * 1000000000000000 + 37028173182275) * 1000000000000000 + 89944498085849) * 1000000000000000 + 379071594625961) * 1000000000000000 + 393631188523055) * 1000000000000000 + 703186190520210) * 1000000000000000 + 246105212722608) * 1000000000000000 + 214993302122602) * 1000000000000000 + 87070734901988) * 1000000000000000 + 891150350019318) * 1000000000000000 + 376536612776541) * 1000000000000000 + 128149262750603) * 1000000000000000 + 107639235637163) * 1000000000000000 + 81718286820278) * 1000000000000000 + 49625751819550) * 1000000000000000 + 321183358797326) * 1000000000000000 + 898446091897713) * 1000000000000000 + 581159565545443) * 1000000000000000 + 113918901028767) * 1000000000000000 + 492042714023990) * 1000000000000000 + 22990084079172) * 1000000000000000 + 592312405380765) * 1000000000000000 + 69960374092461) * 1000000000000000 + 451933764422797) * 1000000000000000 + 458310361962073) * 1000000000000000 + 90424268158056) * 1000000000000000 + 950565231515554) * 1000000000000000 + 337014893781695) * 1000000000000000 + 647636609404779) * 1000000000000000 + 206998967021426) * 1000000000000000 + 281447704182144) * 1000000000000000 + 75681253856520) * 1000000000000000 + 955202381421223) * 1000000000000000 + 727184386119910) * 1000000000000000 + 44959354466879)
  | _ => 0

def compactCount123 (k : Nat) : Nat := match k with
  | 9 => 1
  | 8 => 3
  | 7 => 9
  | 6 => 7
  | 5 => 1
  | _ => 0

def compactPath123 (k : Nat) (i : Nat) : Nat := match k with
  | 9 => 0
  | 8 => readCompactBits compactWords123 (30 + 12*i) 12
  | 7 => let v := readCompactBits compactWords123 (380 + 14*i) 14
    (readCompactBits compactWords123 (344 + 12*(v >>> 12)) 12) ||| ((v &&& 4095) <<< 12)
  | 6 => let v := readCompactBits compactWords123 (1648 + 15*i) 15
    (readCompactBits compactWords123 (1528 + 24*(v >>> 12)) 24) ||| ((v &&& 4095) <<< 24)
  | 5 => let v := readCompactBits compactWords123 (2376 + 12*i) 12
    (readCompactBits compactWords123 (2340 + 36*(v >>> 12)) 36) ||| ((v &&& 4095) <<< 36)
  | _ => 0

def compactLive123 (k : Nat) (i : Nat) : Nat := match k with
  | 9 => readCompactBits compactWords123 (0 + 6*i) 6
  | 8 => readCompactBits compactWords123 (66 + 7*i) 7
  | 7 => readCompactBits compactWords123 (506 + 8*i) 8
  | 6 => readCompactBits compactWords123 (1753 + 9*i) 9
  | 5 => readCompactBits compactWords123 (2388 + 10*i) 10
  | _ => 0

def compactPoolIDs123 (k : Nat) (i : Nat) : List Nat := match k with
  | 9 => let v := readCompactBits compactWords123 (24 + 6*i) 6
    let n := v >>> 3
    let bits := readCompactBits compactWords123 (6 + 3*(v &&& 7)) (3*n)
    compactIDsFromBits bits 3 n
  | 8 => let v := readCompactBits compactWords123 (227 + 9*i) 9
    let n := v >>> 5
    let bits := readCompactBits compactWords123 (87 + 5*(v &&& 31)) (5*n)
    compactIDsFromBits bits 5 n
  | 7 => let v := readCompactBits compactWords123 (1076 + 11*i) 11
    let n := v >>> 7
    let bits := readCompactBits compactWords123 (578 + 6*(v &&& 127)) (6*n)
    compactIDsFromBits bits 6 n
  | 6 => let v := readCompactBits compactWords123 (2033 + 9*i) 9
    let n := v >>> 5
    let bits := readCompactBits compactWords123 (1816 + 7*(v &&& 31)) (7*n)
    compactIDsFromBits bits 7 n
  | 5 => let v := readCompactBits compactWords123 (2398 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords123 (2398 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket123 (k : Nat) (i : Nat) : List Nat := match k with
  | 8 => let d := readCompactBits compactWords123 (254 + 1*(i % 2)) 1
    let off := ((i/2 + d) % 8)
    let v := readCompactBits compactWords123 (256 + 11*off) 11
    if v >>> 3 == (i/104729)%251 then [v &&& 7] else []
  | 7 => let d := readCompactBits compactWords123 (1175 + 3*(i % 5)) 3
    let off := ((i/5 + d) % 26)
    let v := readCompactBits compactWords123 (1190 + 13*off) 13
    if v >>> 5 == (i/104729)%251 then [v &&& 31] else []
  | 6 => let d := readCompactBits compactWords123 (2096 + 1*(i % 4)) 1
    let off := ((i/4 + d) % 20)
    let v := readCompactBits compactWords123 (2100 + 12*off) 12
    if v >>> 4 == (i/104729)%251 then [v &&& 15] else []
  | 5 => let d := readCompactBits compactWords123 (2400 + 1*(i % 2)) 1
    let off := ((i/2 + d) % 5)
    let v := readCompactBits compactWords123 (2402 + 9*off) 9
    if v >>> 1 == (i/104729)%251 then [v &&& 1] else []
  | _ => []

def samplesP95 : Nat → Bits
  | 0 => ((((((((((((((134796982560 * 1000000000000000 + 828194211749122) * 1000000000000000 + 60886137120332) * 1000000000000000 + 939340797612105) * 1000000000000000 + 728548878450785) * 1000000000000000 + 900742437816837) * 1000000000000000 + 794138417008974) * 1000000000000000 + 461759775159317) * 1000000000000000 + 517611081289732) * 1000000000000000 + 283735335895440) * 1000000000000000 + 956186719938771) * 1000000000000000 + 807919186627456) * 1000000000000000 + 93979218368810) * 1000000000000000 + 206391879337721) * 1000000000000000 + 593187986624712)
  | 1 => ((((((((((((((157554573062 * 1000000000000000 + 187647474299316) * 1000000000000000 + 931827823244039) * 1000000000000000 + 937730076837557) * 1000000000000000 + 849497165692501) * 1000000000000000 + 183599361329395) * 1000000000000000 + 692447568450876) * 1000000000000000 + 608577892455137) * 1000000000000000 + 582225218934634) * 1000000000000000 + 168120165911201) * 1000000000000000 + 247596435019375) * 1000000000000000 + 433312802570571) * 1000000000000000 + 122562654787087) * 1000000000000000 + 106876365975504) * 1000000000000000 + 804798990608)
  | 2 => ~~~(((((((((((((((2421379520 * 1000000000000000 + 496305088039890) * 1000000000000000 + 499734471152431) * 1000000000000000 + 671453539715500) * 1000000000000000 + 965839343649882) * 1000000000000000 + 795805459835939) * 1000000000000000 + 519241522704244) * 1000000000000000 + 665020000410376) * 1000000000000000 + 896656870090350) * 1000000000000000 + 458596491779297) * 1000000000000000 + 395584204300199) * 1000000000000000 + 259730223345871) * 1000000000000000 + 974210075278330) * 1000000000000000 + 824287153734083) * 1000000000000000 + 267925266661372) : Bits)
  | 3 => ((((((((((((((177526782728 * 1000000000000000 + 866183291534157) * 1000000000000000 + 11616601082900) * 1000000000000000 + 983192647483742) * 1000000000000000 + 399139631145586) * 1000000000000000 + 762477107974115) * 1000000000000000 + 447642979107505) * 1000000000000000 + 401838899720015) * 1000000000000000 + 293780977788132) * 1000000000000000 + 398248563024814) * 1000000000000000 + 591515935499410) * 1000000000000000 + 587911380652382) * 1000000000000000 + 907689463408773) * 1000000000000000 + 731967513692710) * 1000000000000000 + 412043910390380)
  | 4 => ((((((((((((((175000614940 * 1000000000000000 + 571319498315877) * 1000000000000000 + 11336990052483) * 1000000000000000 + 482908221547556) * 1000000000000000 + 463092381011239) * 1000000000000000 + 547850611702400) * 1000000000000000 + 155237103139659) * 1000000000000000 + 27236510776077) * 1000000000000000 + 510369622507119) * 1000000000000000 + 231156850215800) * 1000000000000000 + 403392740981292) * 1000000000000000 + 639233808781143) * 1000000000000000 + 758272300077783) * 1000000000000000 + 480145808367558) * 1000000000000000 + 600328712922516)
  | 6 => ~~~(((((((((((((((11296055835 * 1000000000000000 + 328900269434585) * 1000000000000000 + 57987450711033) * 1000000000000000 + 122829461858312) * 1000000000000000 + 633340373903523) * 1000000000000000 + 423391165093648) * 1000000000000000 + 573056021675606) * 1000000000000000 + 998515319429623) * 1000000000000000 + 957945194840358) * 1000000000000000 + 333783063575319) * 1000000000000000 + 471573729286342) * 1000000000000000 + 77773952402726) * 1000000000000000 + 643338852352554) * 1000000000000000 + 254029960621382) * 1000000000000000 + 79320347156956) : Bits)
  | _ => 0

def samplesQ95 : Nat → Bits
  | 0 => ((((((((((((((45940256868 * 1000000000000000 + 641505640396061) * 1000000000000000 + 478968935303581) * 1000000000000000 + 673131404396783) * 1000000000000000 + 419672840248421) * 1000000000000000 + 433761556323158) * 1000000000000000 + 975816237371711) * 1000000000000000 + 505542728600931) * 1000000000000000 + 427542478888342) * 1000000000000000 + 702897477898111) * 1000000000000000 + 219803345635076) * 1000000000000000 + 588953848087639) * 1000000000000000 + 605091028391929) * 1000000000000000 + 123031408723989) * 1000000000000000 + 788370942836872)
  | 1 => ((((((((((((((23183678084 * 1000000000000000 + 165416723349472) * 1000000000000000 + 465312661248005) * 1000000000000000 + 219674406333092) * 1000000000000000 + 933031389713267) * 1000000000000000 + 940383017682854) * 1000000000000000 + 192663736223800) * 1000000000000000 + 437462637643271) * 1000000000000000 + 998190741687640) * 1000000000000000 + 942153765556294) * 1000000000000000 + 3077885598491) * 1000000000000000 + 112091612837334) * 1000000000000000 + 997185513149973) * 1000000000000000 + 542695452325930) * 1000000000000000 + 627476400637968)
  | 2 => ((((((((((((((2421589780 * 1000000000000000 + 4614611854272) * 1000000000000000 + 438192536621487) * 1000000000000000 + 866752036355053) * 1000000000000000 + 131494931095277) * 1000000000000000 + 954639741936443) * 1000000000000000 + 676467741231970) * 1000000000000000 + 831062247723267) * 1000000000000000 + 251548855088984) * 1000000000000000 + 339893392034791) * 1000000000000000 + 6889222808194) * 1000000000000000 + 432226060363330) * 1000000000000000 + 749701491597780) * 1000000000000000 + 408581590696806) * 1000000000000000 + 602689228308482)
  | 3 => ((((((((((((((3210810194 * 1000000000000000 + 953269573106998) * 1000000000000000 + 742617564540733) * 1000000000000000 + 455398485334038) * 1000000000000000 + 781724271676401) * 1000000000000000 + 837250615593618) * 1000000000000000 + 411221236822087) * 1000000000000000 + 436850239341381) * 1000000000000000 + 334450051465282) * 1000000000000000 + 732475244127919) * 1000000000000000 + 86017259581894) * 1000000000000000 + 660726812566124) * 1000000000000000 + 523367957483415) * 1000000000000000 + 597026265548664) * 1000000000000000 + 10311655752260)
  | 4 => ((((((((((((((5739038893 * 1000000000000000 + 993200901445370) * 1000000000000000 + 762476380658639) * 1000000000000000 + 242868949351551) * 1000000000000000 + 704891633626784) * 1000000000000000 + 169849984490700) * 1000000000000000 + 441177264372724) * 1000000000000000 + 660984836978981) * 1000000000000000 + 460510982685369) * 1000000000000000 + 641681186263215) * 1000000000000000 + 281170953271913) * 1000000000000000 + 882528974081664) * 1000000000000000 + 140844050617005) * 1000000000000000 + 478426380324623) * 1000000000000000 + 293306990076160)
  | 6 => ~~~(((((((((((((((169440751340 * 1000000000000000 + 262059204623780) * 1000000000000000 + 534688900756884) * 1000000000000000 + 27825403930986) * 1000000000000000 + 58227939639390) * 1000000000000000 + 683800736317933) * 1000000000000000 + 247707590781327) * 1000000000000000 + 843569965662771) * 1000000000000000 + 750396689044791) * 1000000000000000 + 640307937489112) * 1000000000000000 + 322138872934200) * 1000000000000000 + 255454530094563) * 1000000000000000 + 445562283169798) * 1000000000000000 + 703228948544152) * 1000000000000000 + 257200108989406) : Bits)
  | _ => 0

def compactPerms95 : Array (List Nat) := ([[], [48]] : List (List Nat)).toArray

def compactDomains95 : Array (Sig × Nat) := ([(subcube 2 0, 8)] : List (Sig × Nat)).toArray

def compactWords95 : Nat → Nat
  | 0 => 0x13f
  | _ => 0

def compactCount95 (k : Nat) : Nat := match k with
  | 8 => 1
  | _ => 0

def compactPath95 (k : Nat) (i : Nat) : Nat := match k with
  | 8 => 0
  | _ => 0

def compactLive95 (k : Nat) (i : Nat) : Nat := match k with
  | 8 => readCompactBits compactWords95 (0 + 6*i) 6
  | _ => 0

def compactPoolIDs95 (k : Nat) (i : Nat) : List Nat := match k with
  | 8 => let v := readCompactBits compactWords95 (7 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords95 (6 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket95 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP63 : Nat → Bits
  | 0 => ((((((((((((((((2 * 1000000000000000 + 498724859500865) * 1000000000000000 + 358138267811687) * 1000000000000000 + 309423663773059) * 1000000000000000 + 620989288263396) * 1000000000000000 + 346470772004706) * 1000000000000000 + 704537655966320) * 1000000000000000 + 57034538312408) * 1000000000000000 + 724894004756902) * 1000000000000000 + 351812432644641) * 1000000000000000 + 769229537592177) * 1000000000000000 + 399393715260720) * 1000000000000000 + 218686374847761) * 1000000000000000 + 220600164059941) * 1000000000000000 + 872977619591724) * 1000000000000000 + 410203452911018) * 1000000000000000 + 241298860177450)
  | 1 => ((((((((((((((((3 * 1000000000000000 + 103578307997484) * 1000000000000000 + 338753418619842) * 1000000000000000 + 870873992120469) * 1000000000000000 + 406800834302196) * 1000000000000000 + 347129417086765) * 1000000000000000 + 761412980857396) * 1000000000000000 + 53548341026793) * 1000000000000000 + 410862607648258) * 1000000000000000 + 373858137635309) * 1000000000000000 + 728336284199854) * 1000000000000000 + 398996191512895) * 1000000000000000 + 487328559591081) * 1000000000000000 + 638807454812453) * 1000000000000000 + 423242854632976) * 1000000000000000 + 630690232637790) * 1000000000000000 + 146975243337796)
  | 2 => ((((((((((((((((3 * 1000000000000000 + 297607620515307) * 1000000000000000 + 849446694605398) * 1000000000000000 + 104992810822860) * 1000000000000000 + 281366970573643) * 1000000000000000 + 649175574451070) * 1000000000000000 + 365087206244983) * 1000000000000000 + 876208948466336) * 1000000000000000 + 385722515560078) * 1000000000000000 + 197887062082539) * 1000000000000000 + 872059976158501) * 1000000000000000 + 825508343168508) * 1000000000000000 + 781935931747893) * 1000000000000000 + 92190236796549) * 1000000000000000 + 735474827692774) * 1000000000000000 + 12259064371611) * 1000000000000000 + 796348261777936)
  | 3 => ~~~((((((((((((((((65550046482891 * 1000000000000000 + 401317355840716) * 1000000000000000 + 138099023928813) * 1000000000000000 + 380926888695999) * 1000000000000000 + 925277248753720) * 1000000000000000 + 997454255771741) * 1000000000000000 + 489760551800793) * 1000000000000000 + 800002667331918) * 1000000000000000 + 445094446289856) * 1000000000000000 + 639615793797248) * 1000000000000000 + 520018737491433) * 1000000000000000 + 329927275097926) * 1000000000000000 + 121451307356158) * 1000000000000000 + 127618089617668) * 1000000000000000 + 183018961423902) * 1000000000000000 + 844225558641268) : Bits)
  | 4 => ~~~((((((((((((((((107647102220746 * 1000000000000000 + 112595344644960) * 1000000000000000 + 73686364942166) * 1000000000000000 + 134938934240009) * 1000000000000000 + 732424347066891) * 1000000000000000 + 409786416157226) * 1000000000000000 + 803700930066199) * 1000000000000000 + 895678423472800) * 1000000000000000 + 251248502199498) * 1000000000000000 + 534489680602116) * 1000000000000000 + 944714437285303) * 1000000000000000 + 184470129494669) * 1000000000000000 + 906215093492616) * 1000000000000000 + 274624595207169) * 1000000000000000 + 945945518739729) * 1000000000000000 + 738925257699098) : Bits)
  | 5 => ((((((((((((((((2 * 1000000000000000 + 916238852950137) * 1000000000000000 + 374474908877829) * 1000000000000000 + 25382562755957) * 1000000000000000 + 776484486356418) * 1000000000000000 + 850147453951742) * 1000000000000000 + 654183346182490) * 1000000000000000 + 370027567908555) * 1000000000000000 + 134856570765448) * 1000000000000000 + 193629607590561) * 1000000000000000 + 684551118901233) * 1000000000000000 + 302354570894127) * 1000000000000000 + 846327635505203) * 1000000000000000 + 649888702238146) * 1000000000000000 + 226400150912425) * 1000000000000000 + 675408539713939) * 1000000000000000 + 816948645736208)
  | _ => 0

def samplesQ63 : Nat → Bits
  | 0 => (((((((((((((((835283151440289 * 1000000000000000 + 346589564363827) * 1000000000000000 + 906883155663262) * 1000000000000000 + 629076669441981) * 1000000000000000 + 278307126530194) * 1000000000000000 + 598462767674222) * 1000000000000000 + 712813896388820) * 1000000000000000 + 31617717658673) * 1000000000000000 + 267694572211448) * 1000000000000000 + 135784626595700) * 1000000000000000 + 759514389005025) * 1000000000000000 + 469651108971804) * 1000000000000000 + 26516698614928) * 1000000000000000 + 830047038041215) * 1000000000000000 + 232682855953342) * 1000000000000000 + 103854680377378)
  | 1 => (((((((((((((((230435391901999 * 1000000000000000 + 80008129038021) * 1000000000000000 + 60709166110921) * 1000000000000000 + 259857363503099) * 1000000000000000 + 906272483564643) * 1000000000000000 + 914540534588735) * 1000000000000000 + 379016758689327) * 1000000000000000 + 193708982177646) * 1000000000000000 + 232819971204469) * 1000000000000000 + 454771687211647) * 1000000000000000 + 640324880575957) * 1000000000000000 + 623482851981349) * 1000000000000000 + 786478492901725) * 1000000000000000 + 984437895213716) * 1000000000000000 + 558159886837420) * 1000000000000000 + 174932511195140)
  | 2 => (((((((((((((((36400049459650 * 1000000000000000 + 649882215228224) * 1000000000000000 + 273525058632066) * 1000000000000000 + 371569788693266) * 1000000000000000 + 230759453103278) * 1000000000000000 + 475674749662657) * 1000000000000000 + 493105835089515) * 1000000000000000 + 92334528942305) * 1000000000000000 + 119732219096115) * 1000000000000000 + 548803094026447) * 1000000000000000 + 227038506906847) * 1000000000000000 + 905952350144813) * 1000000000000000 + 158431061441658) * 1000000000000000 + 282927004264598) * 1000000000000000 + 475367957841404) * 1000000000000000 + 747560969584656)
  | 3 => ~~~(((((((((((((((((3 * 1000000000000000 + 268455777347549) * 1000000000000000 + 15684783992162) * 1000000000000000 + 846588555094902) * 1000000000000000 + 311540308386708) * 1000000000000000 + 749132250978334) * 1000000000000000 + 363311067437878) * 1000000000000000 + 404265125105175) * 1000000000000000 + 341034991435617) * 1000000000000000 + 73322472996464) * 1000000000000000 + 677552056108876) * 1000000000000000 + 121414088495366) * 1000000000000000 + 525387967460039) * 1000000000000000 + 680071165725567) * 1000000000000000 + 614673455870273) * 1000000000000000 + 487640298454813) * 1000000000000000 + 862199567548150) : Bits)
  | 4 => (((((((((((((((107659811133988 * 1000000000000000 + 860653899746538) * 1000000000000000 + 203579711674090) * 1000000000000000 + 127702168718822) * 1000000000000000 + 938436145751242) * 1000000000000000 + 702070522288903) * 1000000000000000 + 886451370357936) * 1000000000000000 + 758440959165666) * 1000000000000000 + 875844966154918) * 1000000000000000 + 760562197956283) * 1000000000000000 + 406810863458412) * 1000000000000000 + 586299420218904) * 1000000000000000 + 655537316429979) * 1000000000000000 + 922759085014353) * 1000000000000000 + 362612451485192) * 1000000000000000 + 919893596524736)
  | 5 => (((((((((((((((417771543037734 * 1000000000000000 + 140066925242137) * 1000000000000000 + 926888087289024) * 1000000000000000 + 963708494214104) * 1000000000000000 + 366154719219878) * 1000000000000000 + 486916499569743) * 1000000000000000 + 66313556047519) * 1000000000000000 + 993811943539444) * 1000000000000000 + 759927919206882) * 1000000000000000 + 26652245371384) * 1000000000000000 + 622266408672139) * 1000000000000000 + 294287237357324) * 1000000000000000 + 683369282004664) * 1000000000000000 + 856875195640072) * 1000000000000000 + 168875040050399) * 1000000000000000 + 727879836870144)
  | _ => 0

def compactPerms63 : Array (List Nat) := ([[], [48], [33, 84], [33, 48, 84]] : List (List Nat)).toArray

def compactDomains63 : Array (Sig × Nat) := ([(subcube 2 0, 7)] : List (Sig × Nat)).toArray

def compactWords63 : Nat → Nat
  | 0 => 0x13f
  | _ => 0

def compactCount63 (k : Nat) : Nat := match k with
  | 7 => 1
  | _ => 0

def compactPath63 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => 0
  | _ => 0

def compactLive63 (k : Nat) (i : Nat) : Nat := match k with
  | 7 => readCompactBits compactWords63 (0 + 6*i) 6
  | _ => 0

def compactPoolIDs63 (k : Nat) (i : Nat) : List Nat := match k with
  | 7 => let v := readCompactBits compactWords63 (7 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords63 (6 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket63 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP79 : Nat → Bits
  | 0 => ((((209785347130878 * 1000000000000000 + 532381803204975) * 1000000000000000 + 954584825207542) * 1000000000000000 + 273564916825458) * 1000000000000000 + 932933989211540)
  | 1 => ((((216908062065614 * 1000000000000000 + 137273032943568) * 1000000000000000 + 205538164269092) * 1000000000000000 + 485403774241402) * 1000000000000000 + 670405084104256)
  | 2 => ~~~(((((29788372141114 * 1000000000000000 + 142355071723292) * 1000000000000000 + 415495700434502) * 1000000000000000 + 890174535221357) * 1000000000000000 + 850439545358332) : Bits)
  | 3 => ((((168457607883338 * 1000000000000000 + 477146529797122) * 1000000000000000 + 909651374135305) * 1000000000000000 + 438341996764548) * 1000000000000000 + 371678274369596)
  | 6 => ~~~(((((3533748069199 * 1000000000000000 + 377899570625295) * 1000000000000000 + 34386713022301) * 1000000000000000 + 342444993851769) * 1000000000000000 + 204061042743316) : Bits)
  | _ => 0

def samplesQ79 : Nat → Bits
  | 0 => ((((16378411924864 * 1000000000000000 + 694738870375080) * 1000000000000000 + 63031330314300) * 1000000000000000 + 546442019525354) * 1000000000000000 + 234967266331908)
  | 1 => ((((9249319828635 * 1000000000000000 + 154868021704815) * 1000000000000000 + 467266942236) * 1000000000000000 + 829147023857655) * 1000000000000000 + 47708764652608)
  | 2 => ((((29792062487058 * 1000000000000000 + 965055611243686) * 1000000000000000 + 941869564489526) * 1000000000000000 + 716026288425304) * 1000000000000000 + 698332687005698)
  | 3 => ((((57712625848034 * 1000000000000000 + 500248457686913) * 1000000000000000 + 941435415499414) * 1000000000000000 + 473309710355169) * 1000000000000000 + 109433160380464)
  | 6 => ~~~(((((222621004718907 * 1000000000000000 + 703380161598415) * 1000000000000000 + 230795534197794) * 1000000000000000 + 475136857759091) * 1000000000000000 + 792281314786678) : Bits)
  | _ => 0

def compactPerms79 : Array (List Nat) := ([[], [48], [33], [33, 48]] : List (List Nat)).toArray

def compactDomains79 : Array (Sig × Nat) := ([(subcube 2 0, 5)] : List (Sig × Nat)).toArray

def compactWords79 : Nat → Nat
  | 0 => 0x9f
  | _ => 0

def compactCount79 (k : Nat) : Nat := match k with
  | 5 => 1
  | _ => 0

def compactPath79 (k : Nat) (i : Nat) : Nat := match k with
  | 5 => 0
  | _ => 0

def compactLive79 (k : Nat) (i : Nat) : Nat := match k with
  | 5 => readCompactBits compactWords79 (0 + 5*i) 5
  | _ => 0

def compactPoolIDs79 (k : Nat) (i : Nat) : List Nat := match k with
  | 5 => let v := readCompactBits compactWords79 (6 + 2*i) 2
    let n := v >>> 1
    let bits := readCompactBits compactWords79 (5 + 1*(v &&& 1)) (1*n)
    compactIDsFromBits bits 1 n
  | _ => []

def compactBucket79 (k : Nat) (i : Nat) : List Nat := match k with
  | _ => []

def samplesP127 : Nat → Bits
  | 0 => ((((((((((((((((((((33800249 * 1000000000000000 + 818112371835416) * 1000000000000000 + 376416486782760) * 1000000000000000 + 569775682746252) * 1000000000000000 + 555753011622069) * 1000000000000000 + 710821423510701) * 1000000000000000 + 892427056452876) * 1000000000000000 + 485300825446220) * 1000000000000000 + 273303916673766) * 1000000000000000 + 439825238991762) * 1000000000000000 + 430223517596439) * 1000000000000000 + 203291186084469) * 1000000000000000 + 286558315906065) * 1000000000000000 + 356834083668038) * 1000000000000000 + 512037463680322) * 1000000000000000 + 416418541148761) * 1000000000000000 + 109069921174269) * 1000000000000000 + 621887925173568) * 1000000000000000 + 368208940367991) * 1000000000000000 + 167306426716029) * 1000000000000000 + 613301463925320)
  | 1 => ((((((((((((((((((((36871859 * 1000000000000000 + 644796718765145) * 1000000000000000 + 815735847795362) * 1000000000000000 + 180300383838160) * 1000000000000000 + 937395794921859) * 1000000000000000 + 123672000508181) * 1000000000000000 + 769456852513632) * 1000000000000000 + 654787313068752) * 1000000000000000 + 58255526993026) * 1000000000000000 + 171449492799111) * 1000000000000000 + 487204549050461) * 1000000000000000 + 675930446759666) * 1000000000000000 + 764384696545390) * 1000000000000000 + 571326496753809) * 1000000000000000 + 64701058530861) * 1000000000000000 + 70764878891381) * 1000000000000000 + 576306375844771) * 1000000000000000 + 646254606067885) * 1000000000000000 + 849848356053644) * 1000000000000000 + 943500847158468) * 1000000000000000 + 734599110337552)
  | 2 => ((((((((((((((((((((141163822 * 1000000000000000 + 580574168492303) * 1000000000000000 + 228807183165865) * 1000000000000000 + 520922506689360) * 1000000000000000 + 811595277864651) * 1000000000000000 + 98435434210495) * 1000000000000000 + 213132973454105) * 1000000000000000 + 205329920339555) * 1000000000000000 + 365918857299912) * 1000000000000000 + 542246572510192) * 1000000000000000 + 925956274200311) * 1000000000000000 + 510928843845392) * 1000000000000000 + 222125975909340) * 1000000000000000 + 779694176144996) * 1000000000000000 + 881971870160123) * 1000000000000000 + 987366838785189) * 1000000000000000 + 115393627423569) * 1000000000000000 + 804995983498440) * 1000000000000000 + 268264037684497) * 1000000000000000 + 807419029915311) * 1000000000000000 + 538541542244611)
  | 3 => ((((((((((((((((((((146742858 * 1000000000000000 + 355618172719153) * 1000000000000000 + 52440795591204) * 1000000000000000 + 156763954836672) * 1000000000000000 + 177970029954298) * 1000000000000000 + 296377651310555) * 1000000000000000 + 568209263382833) * 1000000000000000 + 447020039232976) * 1000000000000000 + 372380230831217) * 1000000000000000 + 876601542786406) * 1000000000000000 + 129417605497770) * 1000000000000000 + 25148490816509) * 1000000000000000 + 127028109158171) * 1000000000000000 + 734742330143314) * 1000000000000000 + 903902296423410) * 1000000000000000 + 889953319356109) * 1000000000000000 + 834546167284556) * 1000000000000000 + 198843818256211) * 1000000000000000 + 527711793403071) * 1000000000000000 + 30488287465829) * 1000000000000000 + 208245637056620)
  | 4 => ((((((((((((((((((((33086560 * 1000000000000000 + 40417895872378) * 1000000000000000 + 640151174439528) * 1000000000000000 + 771322896593161) * 1000000000000000 + 346657242592422) * 1000000000000000 + 736189253172256) * 1000000000000000 + 233455478241644) * 1000000000000000 + 554932465618489) * 1000000000000000 + 388708543003949) * 1000000000000000 + 316033294660267) * 1000000000000000 + 493776217200214) * 1000000000000000 + 93989916888549) * 1000000000000000 + 279923367116470) * 1000000000000000 + 808329572277611) * 1000000000000000 + 28714414614077) * 1000000000000000 + 167554570709785) * 1000000000000000 + 165479896916342) * 1000000000000000 + 444598987359870) * 1000000000000000 + 675974788750168) * 1000000000000000 + 940547010263936) * 1000000000000000 + 623928322070036)
  | 5 => ((((((((((((((((((((7905195 * 1000000000000000 + 540151648163172) * 1000000000000000 + 467595324771752) * 1000000000000000 + 468063472588842) * 1000000000000000 + 639548606974335) * 1000000000000000 + 217489896371316) * 1000000000000000 + 679635288691027) * 1000000000000000 + 995990150410516) * 1000000000000000 + 650822975974186) * 1000000000000000 + 500653960446401) * 1000000000000000 + 199834833456195) * 1000000000000000 + 737377746774352) * 1000000000000000 + 517475311841431) * 1000000000000000 + 866726978579316) * 1000000000000000 + 92600814625833) * 1000000000000000 + 704112189062105) * 1000000000000000 + 116678910435240) * 1000000000000000 + 389317216944164) * 1000000000000000 + 409924529159683) * 1000000000000000 + 858894324239671) * 1000000000000000 + 926759169524096)
  | 6 => ((((((((((((((((((((139737394 * 1000000000000000 + 479023796471221) * 1000000000000000 + 976087625865877) * 1000000000000000 + 842608938944666) * 1000000000000000 + 986842507993230) * 1000000000000000 + 433636093597638) * 1000000000000000 + 822224879991944) * 1000000000000000 + 22647345806950) * 1000000000000000 + 790301428634631) * 1000000000000000 + 624193322101875) * 1000000000000000 + 281610584634103) * 1000000000000000 + 210733498754284) * 1000000000000000 + 499388929512597) * 1000000000000000 + 37673936721388) * 1000000000000000 + 159743298794882) * 1000000000000000 + 618170803671516) * 1000000000000000 + 410353577791554) * 1000000000000000 + 808921341112427) * 1000000000000000 + 68280753482221) * 1000000000000000 + 7460445852883) * 1000000000000000 + 715353647151267)
  | _ => 0

def samplesQ127 : Nat → Bits
  | 0 => ((((((((((((((((((((99189 * 1000000000000000 + 677335150295009) * 1000000000000000 + 309440162722346) * 1000000000000000 + 903763762176842) * 1000000000000000 + 522694429532544) * 1000000000000000 + 291831874032238) * 1000000000000000 + 658049176084560) * 1000000000000000 + 336623919553400) * 1000000000000000 + 404762033899639) * 1000000000000000 + 139467720800799) * 1000000000000000 + 449618585706647) * 1000000000000000 + 771841921528380) * 1000000000000000 + 575292801143431) * 1000000000000000 + 669646749711694) * 1000000000000000 + 122815836374056) * 1000000000000000 + 12834486252012) * 1000000000000000 + 699987969830846) * 1000000000000000 + 471170891560567) * 1000000000000000 + 28403860242147) * 1000000000000000 + 904273675597700) * 1000000000000000 + 412718242202120)
  | 1 => ((((((((((((((((((((97023862 * 1000000000000000 + 354386949943031) * 1000000000000000 + 665401256064341) * 1000000000000000 + 550070785040631) * 1000000000000000 + 718678812396534) * 1000000000000000 + 510114603616277) * 1000000000000000 + 781774254709) * 1000000000000000 + 803702731724915) * 1000000000000000 + 924512314022818) * 1000000000000000 + 837341750088620) * 1000000000000000 + 266180984812592) * 1000000000000000 + 354876162284112) * 1000000000000000 + 741272721694421) * 1000000000000000 + 206689410090969) * 1000000000000000 + 482694122740974) * 1000000000000000 + 241960819633421) * 1000000000000000 + 726830191519089) * 1000000000000000 + 828346475165406) * 1000000000000000 + 524877396225944) * 1000000000000000 + 609403522418771) * 1000000000000000 + 657763363758096)
  | 2 => ((((((((((((((((((((5781560 * 1000000000000000 + 673618363898771) * 1000000000000000 + 398575317393982) * 1000000000000000 + 959809305303624) * 1000000000000000 + 401450654134415) * 1000000000000000 + 235654978396976) * 1000000000000000 + 973265853383876) * 1000000000000000 + 320043817859586) * 1000000000000000 + 872644157675825) * 1000000000000000 + 599426148147180) * 1000000000000000 + 828359529445312) * 1000000000000000 + 662799620433545) * 1000000000000000 + 586381567320558) * 1000000000000000 + 744536809549705) * 1000000000000000 + 831015179725239) * 1000000000000000 + 908888282787834) * 1000000000000000 + 508066736164833) * 1000000000000000 + 277566730377563) * 1000000000000000 + 730011374473562) * 1000000000000000 + 623119446106344) * 1000000000000000 + 754647230578946)
  | 3 => ((((((((((((((((((((8455555 * 1000000000000000 + 889381653680973) * 1000000000000000 + 371816095273878) * 1000000000000000 + 988822297135259) * 1000000000000000 + 870006670687493) * 1000000000000000 + 519658560397387) * 1000000000000000 + 612332777402242) * 1000000000000000 + 190543550395953) * 1000000000000000 + 271849007946503) * 1000000000000000 + 647419141598392) * 1000000000000000 + 974639768544913) * 1000000000000000 + 77726951320781) * 1000000000000000 + 166095659211008) * 1000000000000000 + 119615965885065) * 1000000000000000 + 240081139195216) * 1000000000000000 + 499291352265800) * 1000000000000000 + 319342872353697) * 1000000000000000 + 310143303668455) * 1000000000000000 + 895752529875637) * 1000000000000000 + 691205380707265) * 1000000000000000 + 456015247738948)
  | 4 => ((((((((((((((((((((11411139 * 1000000000000000 + 408362609008175) * 1000000000000000 + 968003216609440) * 1000000000000000 + 218580951884053) * 1000000000000000 + 156802893917867) * 1000000000000000 + 825436150747427) * 1000000000000000 + 390256500310428) * 1000000000000000 + 101567773461108) * 1000000000000000 + 252269156147341) * 1000000000000000 + 635102249917973) * 1000000000000000 + 818981849741713) * 1000000000000000 + 684296813577585) * 1000000000000000 + 848251675520013) * 1000000000000000 + 67485509737032) * 1000000000000000 + 960623062090028) * 1000000000000000 + 400041917737567) * 1000000000000000 + 43312182415721) * 1000000000000000 + 423002317315537) * 1000000000000000 + 228527419324980) * 1000000000000000 + 424686974457281) * 1000000000000000 + 500175828812800)
  | 5 => ((((((((((((((((((((67764610 * 1000000000000000 + 191437760847199) * 1000000000000000 + 93746942765526) * 1000000000000000 + 423893932030566) * 1000000000000000 + 920514252022297) * 1000000000000000 + 87933112371820) * 1000000000000000 + 356955240680273) * 1000000000000000 + 103695852220869) * 1000000000000000 + 84382166343624) * 1000000000000000 + 763041332021221) * 1000000000000000 + 137402491736099) * 1000000000000000 + 118528271060207) * 1000000000000000 + 290486321287097) * 1000000000000000 + 998871057977232) * 1000000000000000 + 980228084247739) * 1000000000000000 + 76791110026233) * 1000000000000000 + 218497804777986) * 1000000000000000 + 901006933253817) * 1000000000000000 + 772381341888885) * 1000000000000000 + 440350754671269) * 1000000000000000 + 10379545247872)
  | 6 => ((((((((((((((((((((702909 * 1000000000000000 + 646327004659808) * 1000000000000000 + 534341340416893) * 1000000000000000 + 909595635285158) * 1000000000000000 + 651794836222308) * 1000000000000000 + 736468710768951) * 1000000000000000 + 276830598532289) * 1000000000000000 + 868055760192709) * 1000000000000000 + 196872912310450) * 1000000000000000 + 992565841732607) * 1000000000000000 + 66806476842853) * 1000000000000000 + 444735911568111) * 1000000000000000 + 322376013214392) * 1000000000000000 + 847076159026731) * 1000000000000000 + 189801370277727) * 1000000000000000 + 166588581745740) * 1000000000000000 + 816491890199400) * 1000000000000000 + 135491060233739) * 1000000000000000 + 527001461569687) * 1000000000000000 + 172838119086635) * 1000000000000000 + 19326996893729)
  | _ => 0

def compactPerms127 : Array (List Nat) := ([[], [48], [33, 84], [33, 48, 84]] : List (List Nat)).toArray

def compactDomains127 : Array (Sig × Nat) := ([(subcube 1 0, 10), (subcube 2 0, 10), (subcube 4 0, 10), (subcube 8 0, 10), (subcube 16 0, 9), (subcube 32 0, 9), (subcube 64 0, 8), (subcube 34 0, 8), (subcube 0 2, 7), (subcube 0 4, 7), (subcube 48 0, 6), (subcube 16 2, 6), (subcube 80 2, 5), (subcube 96 4, 5)] : List (Sig × Nat)).toArray

def compactWords127 : Nat → Nat
  | 0 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((569 * 1000000000000000 + 923683674303564) * 1000000000000000 + 724940892731871) * 1000000000000000 + 935984045098283) * 1000000000000000 + 807582633744661) * 1000000000000000 + 35533722527437) * 1000000000000000 + 724543821841031) * 1000000000000000 + 144287044331621) * 1000000000000000 + 385487647550681) * 1000000000000000 + 111591483928834) * 1000000000000000 + 196051367437032) * 1000000000000000 + 152145769751931) * 1000000000000000 + 668630075755288) * 1000000000000000 + 130361399855284) * 1000000000000000 + 80722236167686) * 1000000000000000 + 822242801858079) * 1000000000000000 + 737868351701489) * 1000000000000000 + 482828287517331) * 1000000000000000 + 972612029317173) * 1000000000000000 + 855861850017488) * 1000000000000000 + 203518533853532) * 1000000000000000 + 293460078638277) * 1000000000000000 + 566611004463185) * 1000000000000000 + 52291986054278) * 1000000000000000 + 234182035053383) * 1000000000000000 + 594261839493397) * 1000000000000000 + 836376331452867) * 1000000000000000 + 601064293918983) * 1000000000000000 + 906717182218746) * 1000000000000000 + 104691101036471) * 1000000000000000 + 225993627794600) * 1000000000000000 + 507355893863880) * 1000000000000000 + 798333927166206) * 1000000000000000 + 632009831687672) * 1000000000000000 + 150142308855335) * 1000000000000000 + 896314219227362) * 1000000000000000 + 38284280737179) * 1000000000000000 + 704174608228143) * 1000000000000000 + 464988619002661) * 1000000000000000 + 590222944145880) * 1000000000000000 + 152983560315707) * 1000000000000000 + 295663809562067) * 1000000000000000 + 914114995091989) * 1000000000000000 + 893365809223720) * 1000000000000000 + 418621918940275) * 1000000000000000 + 553875454075485) * 1000000000000000 + 827195170477697) * 1000000000000000 + 12829733667923) * 1000000000000000 + 809826387367117) * 1000000000000000 + 635909459216152) * 1000000000000000 + 204586187941767) * 1000000000000000 + 511996285146677) * 1000000000000000 + 736232021515005) * 1000000000000000 + 683554652869703) * 1000000000000000 + 556084290020790) * 1000000000000000 + 261225914838991) * 1000000000000000 + 221498491474744) * 1000000000000000 + 199371715323116) * 1000000000000000 + 259581650692569) * 1000000000000000 + 251349065099039) * 1000000000000000 + 805460044773359) * 1000000000000000 + 691311105408461) * 1000000000000000 + 460653243091475) * 1000000000000000 + 906023659323842) * 1000000000000000 + 982673982510325) * 1000000000000000 + 610988383259876) * 1000000000000000 + 962868442381905) * 1000000000000000 + 993629580276048) * 1000000000000000 + 837568177581608) * 1000000000000000 + 858997736769719) * 1000000000000000 + 595664781767660) * 1000000000000000 + 311117692860728) * 1000000000000000 + 33012203102997) * 1000000000000000 + 457377945577564) * 1000000000000000 + 569208536162579) * 1000000000000000 + 300815728137951) * 1000000000000000 + 860984560713509) * 1000000000000000 + 597940198386856) * 1000000000000000 + 700630404375012) * 1000000000000000 + 116287597279864) * 1000000000000000 + 814125611408306) * 1000000000000000 + 221342031504781) * 1000000000000000 + 561390067508351)
  | 1 => (((((((((((((((((718239270 * 1000000000000000 + 25339904344463) * 1000000000000000 + 546638165568719) * 1000000000000000 + 824410739588396) * 1000000000000000 + 869405400444497) * 1000000000000000 + 587570540594209) * 1000000000000000 + 79637452004960) * 1000000000000000 + 181658135289548) * 1000000000000000 + 80357156406878) * 1000000000000000 + 878344879724638) * 1000000000000000 + 443821879723037) * 1000000000000000 + 706864605573941) * 1000000000000000 + 524519162008634) * 1000000000000000 + 634175467764477) * 1000000000000000 + 778049172410923) * 1000000000000000 + 796536450173127) * 1000000000000000 + 946121389604524) * 1000000000000000 + 429294605498644)
  | _ => 0

def compactCount127 (k : Nat) : Nat := match k with
  | 11 => 1
  | 10 => 3
  | 9 => 11
  | 8 => 14
  | 7 => 8
  | _ => 0

def compactPath127 (k : Nat) (i : Nat) : Nat := match k with
  | 11 => 0
  | 10 => readCompactBits compactWords127 (31 + 12*i) 12
  | 9 => let v := readCompactBits compactWords127 (497 + 14*i) 14
    (readCompactBits compactWords127 (461 + 12*(v >>> 12)) 12) ||| ((v &&& 4095) <<< 12)
  | 8 => let v := readCompactBits compactWords127 (2211 + 15*i) 15
    (readCompactBits compactWords127 (2067 + 24*(v >>> 12)) 24) ||| ((v &&& 4095) <<< 24)
  | 7 => let v := readCompactBits compactWords127 (4295 + 14*i) 14
    (readCompactBits compactWords127 (4151 + 36*(v >>> 12)) 36) ||| ((v &&& 4095) <<< 36)
  | _ => 0

def compactLive127 (k : Nat) (i : Nat) : Nat := match k with
  | 11 => readCompactBits compactWords127 (0 + 7*i) 7
  | 10 => readCompactBits compactWords127 (67 + 8*i) 8
  | 9 => readCompactBits compactWords127 (651 + 9*i) 9
  | 8 => readCompactBits compactWords127 (2421 + 10*i) 10
  | 7 => readCompactBits compactWords127 (4407 + 11*i) 11
  | _ => 0

def compactPoolIDs127 (k : Nat) (i : Nat) : List Nat := match k with
  | 11 => let v := readCompactBits compactWords127 (25 + 6*i) 6
    let n := v >>> 3
    let bits := readCompactBits compactWords127 (7 + 3*(v &&& 7)) (3*n)
    compactIDsFromBits bits 3 n
  | 10 => let v := readCompactBits compactWords127 (271 + 10*i) 10
    let n := v >>> 6
    let bits := readCompactBits compactWords127 (91 + 5*(v &&& 63)) (5*n)
    compactIDsFromBits bits 5 n
  | 9 => let v := readCompactBits compactWords127 (1542 + 13*i) 13
    let n := v >>> 8
    let bits := readCompactBits compactWords127 (750 + 6*(v &&& 255)) (6*n)
    compactIDsFromBits bits 6 n
  | 8 => let v := readCompactBits compactWords127 (3485 + 12*i) 12
    let n := v >>> 8
    let bits := readCompactBits compactWords127 (2561 + 7*(v &&& 255)) (7*n)
    compactIDsFromBits bits 7 n
  | 7 => let v := readCompactBits compactWords127 (4615 + 7*i) 7
    let n := v >>> 4
    let bits := readCompactBits compactWords127 (4495 + 8*(v &&& 15)) (8*n)
    compactIDsFromBits bits 8 n
  | _ => []

def compactBucket127 (k : Nat) (i : Nat) : List Nat := match k with
  | 10 => let d := readCompactBits compactWords127 (301 + 2*(i % 2)) 2
    let off := ((i/2 + d) % 13)
    let v := readCompactBits compactWords127 (305 + 12*off) 12
    if v >>> 4 == (i/104729)%251 then [v &&& 15] else []
  | 9 => let d := readCompactBits compactWords127 (1685 + 3*(i % 6)) 3
    let off := ((i/6 + d) % 26)
    let v := readCompactBits compactWords127 (1703 + 14*off) 14
    if v >>> 6 == (i/104729)%251 then [v &&& 63] else []
  | 8 => let d := readCompactBits compactWords127 (3653 + 4*(i % 9)) 4
    let off := ((i/9 + d) % 33)
    let v := readCompactBits compactWords127 (3689 + 14*off) 14
    if v >>> 6 == (i/104729)%251 then [v &&& 63] else []
  | 7 => let d := readCompactBits compactWords127 (4671 + 1*(i % 4)) 1
    let off := ((i/4 + d) % 23)
    let v := readCompactBits compactWords127 (4675 + 13*off) 13
    if v >>> 5 == (i/104729)%251 then [v &&& 31] else []
  | _ => []
theorem compactHalves {test : Nat → Bool} {start n : Nat}
    (first : chartBlock test start (n / 2) = true)
    (last : chartBlock test (start + n / 2) (n - n / 2) = true) :
    chartBlock test start n = true := by
  have eq : n / 2 + (n - n / 2) = n := by omega
  simpa only [eq] using chartBlock_join first last

def grid25 : CompactGrid := (25, 3, samplesP25, samplesQ25)
def tab25 : CompactTable := (compactCount25, compactPath25, compactLive25, compactPoolIDs25, compactBucket25)
def check25 (k : Nat) := compactNode grid25 tab25 compactDomains25 compactPerms25 k
def sliceSpecs25 : List SliceSpec := []
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains25 : ∀ d ∈ compactDomains25, Slice true (vars 25) (graphGoal 25) d.1 d.2 := by
  apply compactDomains_valid (earlier := []) (specs := sliceSpecs25)
  · simp
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs25 : properPairs (graphGoal 25) (asRow samplesP25) (asRow samplesQ25) :=
  compactPairs (g := grid25) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos25 : ∀ p ∈ compactPerms25, autoOK (graphGoal 25) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c25k3p0 : chartBlock (check25 3) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev25k3 : chartBlock (check25 3) 0 1 = true :=
  c25k3p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded25 : Impossible true (graphGoal 25) 3 (vars 25).toFinset := by
  apply compactRoot (g := grid25) (t := tab25) (dom := compactDomains25) (perms := compactPerms25) pairs25 domains25 autos25
  · intro k hk
    change k ≤ 3 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · exact lev25k3
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound25 : Lower true (vars 25) (graphGoal 25) 4 :=
  plain_low (hints := 3) (by decide +kernel) excluded25

def grid27 : CompactGrid := (27, 4, samplesP27, samplesQ27)
def tab27 : CompactTable := (compactCount27, compactPath27, compactLive27, compactPoolIDs27, compactBucket27)
def check27 (k : Nat) := compactNode grid27 tab27 compactDomains27 compactPerms27 k
def sliceSpecs27 : List SliceSpec := [(2, 0, 25, 0, 0, 4, 4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains27 : ∀ d ∈ compactDomains27, Slice true (vars 27) (graphGoal 27) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(25, 4)]) (specs := sliceSpecs27)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · exact bound25
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs27 : properPairs (graphGoal 27) (asRow samplesP27) (asRow samplesQ27) :=
  compactPairs (g := grid27) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos27 : ∀ p ∈ compactPerms27, autoOK (graphGoal 27) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c27k4p0 : chartBlock (check27 4) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev27k4 : chartBlock (check27 4) 0 1 = true :=
  c27k4p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded27 : Impossible true (graphGoal 27) 4 (vars 27).toFinset := by
  apply compactRoot (g := grid27) (t := tab27) (dom := compactDomains27) (perms := compactPerms27) pairs27 domains27 autos27
  · intro k hk
    change k ≤ 4 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev27k4
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound27 : Lower true (vars 27) (graphGoal 27) 5 :=
  plain_low (hints := 67) (by decide +kernel) excluded27

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound116 : Lower true (vars 116) (graphGoal 116) 5 :=
  carry_of (old := 116) (rep := 27) (swaps := [32, 65, 83, 97, 49]) (by decide +kernel) bound27

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound114 : Lower true (vars 114) (graphGoal 114) 5 :=
  carry_of (old := 114) (rep := 27) (swaps := [16, 67, 80, 99]) (by decide +kernel) bound27

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound102 : Lower true (vars 102) (graphGoal 102) 5 :=
  carry_of (old := 102) (rep := 27) (swaps := [32, 83, 100]) (by decide +kernel) bound27

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound86 : Lower true (vars 86) (graphGoal 86) 5 :=
  carry_of (old := 86) (rep := 27) (swaps := [16, 32, 67, 99]) (by decide +kernel) bound27

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound100 : Lower true (vars 100) (graphGoal 100) 4 :=
  carry_of (old := 100) (rep := 25) (swaps := [32, 83, 100]) (by decide +kernel) bound25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound82 : Lower true (vars 82) (graphGoal 82) 4 :=
  carry_of (old := 82) (rep := 25) (swaps := [16, 99]) (by decide +kernel) bound25

def grid118 : CompactGrid := (118, 7, samplesP118, samplesQ118)
def tab118 : CompactTable := (compactCount118, compactPath118, compactLive118, compactPoolIDs118, compactBucket118)
def check118 (k : Nat) := compactNode grid118 tab118 compactDomains118 compactPerms118 k
def sliceSpecs118 : List SliceSpec := [(2, 0, 116, 0, 0, 5, 5), (4, 0, 114, 0, 0, 5, 5), (16, 0, 102, 0, 0, 5, 5), (32, 0, 86, 0, 0, 5, 5), (18, 0, 100, 0, 0, 4, 4), (36, 0, 82, 0, 0, 4, 4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains118 : ∀ d ∈ compactDomains118, Slice true (vars 118) (graphGoal 118) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(116, 5), (114, 5), (102, 5), (86, 5), (100, 4), (82, 4)]) (specs := sliceSpecs118)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound116
    · exact bound114
    · exact bound102
    · exact bound86
    · exact bound100
    · exact bound82
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs118 : properPairs (graphGoal 118) (asRow samplesP118) (asRow samplesQ118) :=
  compactPairs (g := grid118) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos118 : ∀ p ∈ compactPerms118, autoOK (graphGoal 118) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c118k4p0 : chartBlock (check118 4) 0 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev118k4 : chartBlock (check118 4) 0 3 = true :=
  c118k4p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c118k5p0 : chartBlock (check118 5) 0 10 = true := by
  iterate 2 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev118k5 : chartBlock (check118 5) 0 10 = true :=
  c118k5p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c118k6p0 : chartBlock (check118 6) 0 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev118k6 : chartBlock (check118 6) 0 3 = true :=
  c118k6p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c118k7p0 : chartBlock (check118 7) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev118k7 : chartBlock (check118 7) 0 1 = true :=
  c118k7p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded118 : Impossible true (graphGoal 118) 7 (vars 118).toFinset := by
  apply compactRoot (g := grid118) (t := tab118) (dom := compactDomains118) (perms := compactPerms118) pairs118 domains118 autos118
  · intro k hk
    change k ≤ 7 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev118k4
    · exact lev118k5
    · exact lev118k6
    · exact lev118k7
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound118 : Lower true (vars 118) (graphGoal 118) 8 :=
  plain_low (hints := 18941248) (by decide +kernel) excluded118

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound41 : Lower true (vars 41) (graphGoal 41) 4 :=
  carry_of (old := 41) (rep := 25) (swaps := [84]) (by decide +kernel) bound25

def grid57 : CompactGrid := (57, 4, samplesP57, samplesQ57)
def tab57 : CompactTable := (compactCount57, compactPath57, compactLive57, compactPoolIDs57, compactBucket57)
def check57 (k : Nat) := compactNode grid57 tab57 compactDomains57 compactPerms57 k
def sliceSpecs57 : List SliceSpec := [(16, 0, 41, 0, 0, 4, 4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains57 : ∀ d ∈ compactDomains57, Slice true (vars 57) (graphGoal 57) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(41, 4)]) (specs := sliceSpecs57)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · exact bound41
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs57 : properPairs (graphGoal 57) (asRow samplesP57) (asRow samplesQ57) :=
  compactPairs (g := grid57) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos57 : ∀ p ∈ compactPerms57, autoOK (graphGoal 57) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c57k4p0 : chartBlock (check57 4) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev57k4 : chartBlock (check57 4) 0 1 = true :=
  c57k4p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded57 : Impossible true (graphGoal 57) 4 (vars 57).toFinset := by
  apply compactRoot (g := grid57) (t := tab57) (dom := compactDomains57) (perms := compactPerms57) pairs57 domains57 autos57
  · intro k hk
    change k ≤ 4 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev57k4
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound57 : Lower true (vars 57) (graphGoal 57) 5 :=
  plain_low (hints := 3) (by decide +kernel) excluded57

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound113 : Lower true (vars 113) (graphGoal 113) 5 :=
  carry_of (old := 113) (rep := 57) (swaps := [99]) (by decide +kernel) bound57

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound99 : Lower true (vars 99) (graphGoal 99) 5 :=
  carry_of (old := 99) (rep := 27) (swaps := [83, 100]) (by decide +kernel) bound27

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound83 : Lower true (vars 83) (graphGoal 83) 5 :=
  carry_of (old := 83) (rep := 57) (swaps := [64, 81, 99, 83]) (by decide +kernel) bound57

def grid115 : CompactGrid := (115, 6, samplesP115, samplesQ115)
def tab115 : CompactTable := (compactCount115, compactPath115, compactLive115, compactPoolIDs115, compactBucket115)
def check115 (k : Nat) := compactNode grid115 tab115 compactDomains115 compactPerms115 k
def sliceSpecs115 : List SliceSpec := [(1, 0, 114, 0, 0, 5, 5), (2, 0, 113, 0, 0, 5, 5), (16, 0, 99, 0, 0, 5, 5), (32, 0, 83, 0, 0, 5, 5)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains115 : ∀ d ∈ compactDomains115, Slice true (vars 115) (graphGoal 115) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(114, 5), (113, 5), (99, 5), (83, 5)]) (specs := sliceSpecs115)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact bound114
    · exact bound113
    · exact bound99
    · exact bound83
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs115 : properPairs (graphGoal 115) (asRow samplesP115) (asRow samplesQ115) :=
  compactPairs (g := grid115) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos115 : ∀ p ∈ compactPerms115, autoOK (graphGoal 115) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c115k6p0 : chartBlock (check115 6) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev115k6 : chartBlock (check115 6) 0 1 = true :=
  c115k6p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded115 : Impossible true (graphGoal 115) 6 (vars 115).toFinset := by
  apply compactRoot (g := grid115) (t := tab115) (dom := compactDomains115) (perms := compactPerms115) pairs115 domains115 autos115
  · intro k hk
    change k ≤ 6 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev115k6
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound115 : Lower true (vars 115) (graphGoal 115) 7 :=
  plain_low (hints := 68) (by decide +kernel) excluded115

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound117 : Lower true (vars 117) (graphGoal 117) 7 :=
  carry_of (old := 117) (rep := 115) (swaps := [33, 84]) (by decide +kernel) bound115

def grid87 : CompactGrid := (87, 5, samplesP87, samplesQ87)
def tab87 : CompactTable := (compactCount87, compactPath87, compactLive87, compactPoolIDs87, compactBucket87)
def check87 (k : Nat) := compactNode grid87 tab87 compactDomains87 compactPerms87 k
def sliceSpecs87 : List SliceSpec := [(1, 0, 86, 0, 0, 5, 5)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains87 : ∀ d ∈ compactDomains87, Slice true (vars 87) (graphGoal 87) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(86, 5)]) (specs := sliceSpecs87)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · exact bound86
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs87 : properPairs (graphGoal 87) (asRow samplesP87) (asRow samplesQ87) :=
  compactPairs (g := grid87) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos87 : ∀ p ∈ compactPerms87, autoOK (graphGoal 87) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c87k5p0 : chartBlock (check87 5) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev87k5 : chartBlock (check87 5) 0 1 = true :=
  c87k5p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded87 : Impossible true (graphGoal 87) 5 (vars 87).toFinset := by
  apply compactRoot (g := grid87) (t := tab87) (dom := compactDomains87) (perms := compactPerms87) pairs87 domains87 autos87
  · intro k hk
    change k ≤ 5 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev87k5
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound87 : Lower true (vars 87) (graphGoal 87) 6 :=
  plain_low (hints := 1604) (by decide +kernel) excluded87

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound103 : Lower true (vars 103) (graphGoal 103) 6 :=
  carry_of (old := 103) (rep := 87) (swaps := [33, 84]) (by decide +kernel) bound87

def grid55 : CompactGrid := (55, 4, samplesP55, samplesQ55)
def tab55 : CompactTable := (compactCount55, compactPath55, compactLive55, compactPoolIDs55, compactBucket55)
def check55 (k : Nat) := compactNode grid55 tab55 compactDomains55 compactPerms55 k
def sliceSpecs55 : List SliceSpec := []
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains55 : ∀ d ∈ compactDomains55, Slice true (vars 55) (graphGoal 55) d.1 d.2 := by
  apply compactDomains_valid (earlier := []) (specs := sliceSpecs55)
  · simp
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs55 : properPairs (graphGoal 55) (asRow samplesP55) (asRow samplesQ55) :=
  compactPairs (g := grid55) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos55 : ∀ p ∈ compactPerms55, autoOK (graphGoal 55) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c55k4p0 : chartBlock (check55 4) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev55k4 : chartBlock (check55 4) 0 1 = true :=
  c55k4p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded55 : Impossible true (graphGoal 55) 4 (vars 55).toFinset := by
  apply compactRoot (g := grid55) (t := tab55) (dom := compactDomains55) (perms := compactPerms55) pairs55 domains55 autos55
  · intro k hk
    change k ≤ 4 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev55k4
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound55 : Lower true (vars 55) (graphGoal 55) 5 :=
  plain_low (hints := 1348) (by decide +kernel) excluded55

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound101 : Lower true (vars 101) (graphGoal 101) 5 :=
  carry_of (old := 101) (rep := 57) (swaps := [64, 82, 83, 100]) (by decide +kernel) bound57

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound85 : Lower true (vars 85) (graphGoal 85) 5 :=
  carry_of (old := 85) (rep := 27) (swaps := [33, 67, 99]) (by decide +kernel) bound27

def grid51 : CompactGrid := (51, 3, samplesP51, samplesQ51)
def tab51 : CompactTable := (compactCount51, compactPath51, compactLive51, compactPoolIDs51, compactBucket51)
def check51 (k : Nat) := compactNode grid51 tab51 compactDomains51 compactPerms51 k
def sliceSpecs51 : List SliceSpec := []
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains51 : ∀ d ∈ compactDomains51, Slice true (vars 51) (graphGoal 51) d.1 d.2 := by
  apply compactDomains_valid (earlier := []) (specs := sliceSpecs51)
  · simp
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs51 : properPairs (graphGoal 51) (asRow samplesP51) (asRow samplesQ51) :=
  compactPairs (g := grid51) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos51 : ∀ p ∈ compactPerms51, autoOK (graphGoal 51) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c51k3p0 : chartBlock (check51 3) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev51k3 : chartBlock (check51 3) 0 1 = true :=
  c51k3p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded51 : Impossible true (graphGoal 51) 3 (vars 51).toFinset := by
  apply compactRoot (g := grid51) (t := tab51) (dom := compactDomains51) (perms := compactPerms51) pairs51 domains51 autos51
  · intro k hk
    change k ≤ 3 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · exact lev51k3
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound51 : Lower true (vars 51) (graphGoal 51) 4 :=
  plain_low (hints := 68) (by decide +kernel) excluded51

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound53 : Lower true (vars 53) (graphGoal 53) 4 :=
  carry_of (old := 53) (rep := 51) (swaps := [33, 84]) (by decide +kernel) bound51

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound97 : Lower true (vars 97) (graphGoal 97) 4 :=
  carry_of (old := 97) (rep := 25) (swaps := [83, 100]) (by decide +kernel) bound25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound81 : Lower true (vars 81) (graphGoal 81) 4 :=
  carry_of (old := 81) (rep := 25) (swaps := [99]) (by decide +kernel) bound25

def grid119 : CompactGrid := (119, 9, samplesP119, samplesQ119)
def tab119 : CompactTable := (compactCount119, compactPath119, compactLive119, compactPoolIDs119, compactBucket119)
def check119 (k : Nat) := compactNode grid119 tab119 compactDomains119 compactPerms119 k
def sliceSpecs119 : List SliceSpec := [(1, 0, 118, 0, 0, 8, 8), (2, 0, 117, 0, 0, 7, 7), (4, 0, 115, 0, 0, 7, 7), (16, 0, 103, 0, 0, 6, 6), (32, 0, 87, 0, 0, 6, 6), (64, 0, 55, 0, 0, 5, 5), (6, 0, 113, 0, 0, 5, 5), (17, 0, 102, 0, 0, 5, 5), (18, 0, 101, 0, 0, 5, 5), (20, 0, 99, 0, 0, 5, 5), (34, 0, 85, 0, 0, 5, 5), (36, 0, 83, 0, 0, 5, 5), (66, 0, 53, 0, 0, 4, 4), (68, 0, 51, 0, 0, 4, 4), (19, 0, 100, 0, 0, 4, 4), (22, 0, 97, 0, 0, 4, 4), (38, 0, 81, 0, 0, 4, 4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains119 : ∀ d ∈ compactDomains119, Slice true (vars 119) (graphGoal 119) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(118, 8), (117, 7), (115, 7), (103, 6), (87, 6), (55, 5), (113, 5), (102, 5), (101, 5), (99, 5), (85, 5), (83, 5), (53, 4), (51, 4), (100, 4), (97, 4), (81, 4)]) (specs := sliceSpecs119)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound118
    · exact bound117
    · exact bound115
    · exact bound103
    · exact bound87
    · exact bound55
    · exact bound113
    · exact bound102
    · exact bound101
    · exact bound99
    · exact bound85
    · exact bound83
    · exact bound53
    · exact bound51
    · exact bound100
    · exact bound97
    · exact bound81
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs119 : properPairs (graphGoal 119) (asRow samplesP119) (asRow samplesQ119) :=
  compactPairs (g := grid119) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos119 : ∀ p ∈ compactPerms119, autoOK (graphGoal 119) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k4p0 : chartBlock (check119 4) 0 6 = true := by
  iterate 1 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev119k4 : chartBlock (check119 4) 0 6 = true :=
  c119k4p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k5p0 : chartBlock (check119 5) 0 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k5p1 : chartBlock (check119 5) 32 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k5p2 : chartBlock (check119 5) 64 6 = true := by
  iterate 1 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev119k5 : chartBlock (check119 5) 0 70 = true :=
  (chartBlock_join (a := 32) (b := 38) c119k5p0 (chartBlock_join (a := 32) (b := 6) c119k5p1 c119k5p2))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k6p0 : chartBlock (check119 6) 0 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k6p1 : chartBlock (check119 6) 32 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k6p2 : chartBlock (check119 6) 64 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k6p3 : chartBlock (check119 6) 96 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k6p4 : chartBlock (check119 6) 128 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k6p5 : chartBlock (check119 6) 160 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k6p6 : chartBlock (check119 6) 192 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k6p7 : chartBlock (check119 6) 224 7 = true := by
  iterate 1 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev119k6 : chartBlock (check119 6) 0 231 = true :=
  (chartBlock_join (a := 128) (b := 103) (chartBlock_join (a := 64) (b := 64) (chartBlock_join (a := 32) (b := 32) c119k6p0 c119k6p1) (chartBlock_join (a := 32) (b := 32) c119k6p2 c119k6p3)) (chartBlock_join (a := 64) (b := 39) (chartBlock_join (a := 32) (b := 32) c119k6p4 c119k6p5) (chartBlock_join (a := 32) (b := 7) c119k6p6 c119k6p7)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k7p0 : chartBlock (check119 7) 0 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k7p1 : chartBlock (check119 7) 32 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k7p2 : chartBlock (check119 7) 64 32 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k7p3 : chartBlock (check119 7) 96 24 = true := by
  iterate 3 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev119k7 : chartBlock (check119 7) 0 120 = true :=
  (chartBlock_join (a := 64) (b := 56) (chartBlock_join (a := 32) (b := 32) c119k7p0 c119k7p1) (chartBlock_join (a := 32) (b := 24) c119k7p2 c119k7p3))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k8p0 : chartBlock (check119 8) 0 14 = true := by
  iterate 2 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev119k8 : chartBlock (check119 8) 0 14 = true :=
  c119k8p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c119k9p0 : chartBlock (check119 9) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev119k9 : chartBlock (check119 9) 0 1 = true :=
  c119k9p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded119 : Impossible true (graphGoal 119) 9 (vars 119).toFinset := by
  apply compactRoot (g := grid119) (t := tab119) (dom := compactDomains119) (perms := compactPerms119) pairs119 domains119 autos119
  · intro k hk
    change k ≤ 9 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev119k4
    · exact lev119k5
    · exact lev119k6
    · exact lev119k7
    · exact lev119k8
    · exact lev119k9
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound119 : Lower true (vars 119) (graphGoal 119) 10 :=
  plain_low (hints := 1348) (by decide +kernel) excluded119

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound126 : Lower true (vars 126) (graphGoal 126) 10 :=
  carry_of (old := 126) (rep := 119) (swaps := [48]) (by decide +kernel) bound119

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound88 : Lower true (vars 88) (graphGoal 88) 4 :=
  carry_of (old := 88) (rep := 25) (swaps := [96]) (by decide +kernel) bound25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound73 : Lower true (vars 73) (graphGoal 73) 4 :=
  carry_of (old := 73) (rep := 25) (swaps := [100]) (by decide +kernel) bound25

def grid89 : CompactGrid := (89, 6, samplesP89, samplesQ89)
def tab89 : CompactTable := (compactCount89, compactPath89, compactLive89, compactPoolIDs89, compactBucket89)
def check89 (k : Nat) := compactNode grid89 tab89 compactDomains89 compactPerms89 k
def sliceSpecs89 : List SliceSpec := [(1, 0, 88, 0, 0, 4, 4), (8, 0, 81, 0, 0, 4, 4), (16, 0, 73, 0, 0, 4, 4), (64, 0, 25, 0, 0, 4, 4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains89 : ∀ d ∈ compactDomains89, Slice true (vars 89) (graphGoal 89) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(88, 4), (81, 4), (73, 4), (25, 4)]) (specs := sliceSpecs89)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact bound88
    · exact bound81
    · exact bound73
    · exact bound25
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs89 : properPairs (graphGoal 89) (asRow samplesP89) (asRow samplesQ89) :=
  compactPairs (g := grid89) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos89 : ∀ p ∈ compactPerms89, autoOK (graphGoal 89) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c89k3p0 : chartBlock (check89 3) 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev89k3 : chartBlock (check89 3) 0 2 = true :=
  c89k3p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c89k4p0 : chartBlock (check89 4) 0 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev89k4 : chartBlock (check89 4) 0 3 = true :=
  c89k4p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c89k5p0 : chartBlock (check89 5) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev89k5 : chartBlock (check89 5) 0 1 = true :=
  c89k5p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c89k6p0 : chartBlock (check89 6) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev89k6 : chartBlock (check89 6) 0 1 = true :=
  c89k6p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded89 : Impossible true (graphGoal 89) 6 (vars 89).toFinset := by
  apply compactRoot (g := grid89) (t := tab89) (dom := compactDomains89) (perms := compactPerms89) pairs89 domains89 autos89
  · intro k hk
    change k ≤ 6 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · exact lev89k3
    · exact lev89k4
    · exact lev89k5
    · exact lev89k6
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound89 : Lower true (vars 89) (graphGoal 89) 7 :=
  plain_low (hints := 3) (by decide +kernel) excluded89

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound105 : Lower true (vars 105) (graphGoal 105) 7 :=
  carry_of (old := 105) (rep := 89) (swaps := [84]) (by decide +kernel) bound89

def grid121 : CompactGrid := (121, 7, samplesP121, samplesQ121)
def tab121 : CompactTable := (compactCount121, compactPath121, compactLive121, compactPoolIDs121, compactBucket121)
def check121 (k : Nat) := compactNode grid121 tab121 compactDomains121 compactPerms121 k
def sliceSpecs121 : List SliceSpec := [(16, 0, 105, 0, 0, 7, 7)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains121 : ∀ d ∈ compactDomains121, Slice true (vars 121) (graphGoal 121) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(105, 7)]) (specs := sliceSpecs121)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · exact bound105
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs121 : properPairs (graphGoal 121) (asRow samplesP121) (asRow samplesQ121) :=
  compactPairs (g := grid121) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos121 : ∀ p ∈ compactPerms121, autoOK (graphGoal 121) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c121k7p0 : chartBlock (check121 7) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev121k7 : chartBlock (check121 7) 0 1 = true :=
  c121k7p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded121 : Impossible true (graphGoal 121) 7 (vars 121).toFinset := by
  apply compactRoot (g := grid121) (t := tab121) (dom := compactDomains121) (perms := compactPerms121) pairs121 domains121 autos121
  · intro k hk
    change k ≤ 7 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev121k7
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound121 : Lower true (vars 121) (graphGoal 121) 8 :=
  plain_low (hints := 3) (by decide +kernel) excluded121

def grid93 : CompactGrid := (93, 7, samplesP93, samplesQ93)
def tab93 : CompactTable := (compactCount93, compactPath93, compactLive93, compactPoolIDs93, compactBucket93)
def check93 (k : Nat) := compactNode grid93 tab93 compactDomains93 compactPerms93 k
def sliceSpecs93 : List SliceSpec := [(4, 0, 89, 0, 0, 7, 7)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains93 : ∀ d ∈ compactDomains93, Slice true (vars 93) (graphGoal 93) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(89, 7)]) (specs := sliceSpecs93)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · exact bound89
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs93 : properPairs (graphGoal 93) (asRow samplesP93) (asRow samplesQ93) :=
  compactPairs (g := grid93) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos93 : ∀ p ∈ compactPerms93, autoOK (graphGoal 93) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c93k7p0 : chartBlock (check93 7) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev93k7 : chartBlock (check93 7) 0 1 = true :=
  c93k7p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded93 : Impossible true (graphGoal 93) 7 (vars 93).toFinset := by
  apply compactRoot (g := grid93) (t := tab93) (dom := compactDomains93) (perms := compactPerms93) pairs93 domains93 autos93
  · intro k hk
    change k ≤ 7 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev93k7
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound93 : Lower true (vars 93) (graphGoal 93) 8 :=
  plain_low (hints := 1539) (by decide +kernel) excluded93

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound107 : Lower true (vars 107) (graphGoal 107) 8 :=
  carry_of (old := 107) (rep := 93) (swaps := [33, 84]) (by decide +kernel) bound93

def grid91 : CompactGrid := (91, 7, samplesP91, samplesQ91)
def tab91 : CompactTable := (compactCount91, compactPath91, compactLive91, compactPoolIDs91, compactBucket91)
def check91 (k : Nat) := compactNode grid91 tab91 compactDomains91 compactPerms91 k
def sliceSpecs91 : List SliceSpec := [(2, 0, 89, 0, 0, 7, 7)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains91 : ∀ d ∈ compactDomains91, Slice true (vars 91) (graphGoal 91) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(89, 7)]) (specs := sliceSpecs91)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · exact bound89
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs91 : properPairs (graphGoal 91) (asRow samplesP91) (asRow samplesQ91) :=
  compactPairs (g := grid91) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos91 : ∀ p ∈ compactPerms91, autoOK (graphGoal 91) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c91k7p0 : chartBlock (check91 7) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev91k7 : chartBlock (check91 7) 0 1 = true :=
  c91k7p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded91 : Impossible true (graphGoal 91) 7 (vars 91).toFinset := by
  apply compactRoot (g := grid91) (t := tab91) (dom := compactDomains91) (perms := compactPerms91) pairs91 domains91 autos91
  · intro k hk
    change k ≤ 7 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev91k7
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound91 : Lower true (vars 91) (graphGoal 91) 8 :=
  plain_low (hints := 67) (by decide +kernel) excluded91

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound122 : Lower true (vars 122) (graphGoal 122) 7 :=
  carry_of (old := 122) (rep := 115) (swaps := [48]) (by decide +kernel) bound115

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound58 : Lower true (vars 58) (graphGoal 58) 4 :=
  carry_of (old := 58) (rep := 51) (swaps := [48]) (by decide +kernel) bound51

def grid59 : CompactGrid := (59, 6, samplesP59, samplesQ59)
def tab59 : CompactTable := (compactCount59, compactPath59, compactLive59, compactPoolIDs59, compactBucket59)
def check59 (k : Nat) := compactNode grid59 tab59 compactDomains59 compactPerms59 k
def sliceSpecs59 : List SliceSpec := [(2, 0, 57, 0, 0, 5, 5), (32, 0, 27, 0, 0, 5, 5), (0, 2, 41, 16, 983040, 5, 4), (1, 0, 58, 0, 0, 4, 4), (8, 0, 51, 0, 0, 4, 4), (16, 2, 41, 0, 0, 4, 4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains59 : ∀ d ∈ compactDomains59, Slice true (vars 59) (graphGoal 59) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(57, 5), (27, 5), (41, 4), (58, 4), (51, 4)]) (specs := sliceSpecs59)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact bound57
    · exact bound27
    · exact bound41
    · exact bound58
    · exact bound51
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs59 : properPairs (graphGoal 59) (asRow samplesP59) (asRow samplesQ59) :=
  compactPairs (g := grid59) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos59 : ∀ p ∈ compactPerms59, autoOK (graphGoal 59) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c59k4p0 : chartBlock (check59 4) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev59k4 : chartBlock (check59 4) 0 1 = true :=
  c59k4p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c59k5p0 : chartBlock (check59 5) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev59k5 : chartBlock (check59 5) 0 1 = true :=
  c59k5p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c59k6p0 : chartBlock (check59 6) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev59k6 : chartBlock (check59 6) 0 1 = true :=
  c59k6p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded59 : Impossible true (graphGoal 59) 6 (vars 59).toFinset := by
  apply compactRoot (g := grid59) (t := tab59) (dom := compactDomains59) (perms := compactPerms59) pairs59 domains59 autos59
  · intro k hk
    change k ≤ 6 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev59k4
    · exact lev59k5
    · exact lev59k6
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound59 : Lower true (vars 59) (graphGoal 59) 7 :=
  plain_low (hints := 67) (by decide +kernel) excluded59

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound120 : Lower true (vars 120) (graphGoal 120) 5 :=
  carry_of (old := 120) (rep := 57) (swaps := [96]) (by decide +kernel) bound57

def grid123 : CompactGrid := (123, 9, samplesP123, samplesQ123)
def tab123 : CompactTable := (compactCount123, compactPath123, compactLive123, compactPoolIDs123, compactBucket123)
def check123 (k : Nat) := compactNode grid123 tab123 compactDomains123 compactPerms123 k
def sliceSpecs123 : List SliceSpec := [(2, 0, 121, 0, 0, 8, 8), (16, 0, 107, 0, 0, 8, 8), (32, 0, 91, 0, 0, 8, 8), (1, 0, 122, 0, 0, 7, 7), (8, 0, 115, 0, 0, 7, 7), (64, 0, 59, 0, 0, 7, 7), (0, 2, 41, 80, 252641280, 6, 4), (3, 0, 120, 0, 0, 5, 5), (9, 0, 114, 0, 0, 5, 5), (64, 2, 41, 16, 983040, 5, 4), (65, 0, 58, 0, 0, 4, 4), (72, 0, 51, 0, 0, 4, 4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains123 : ∀ d ∈ compactDomains123, Slice true (vars 123) (graphGoal 123) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(121, 8), (107, 8), (91, 8), (122, 7), (115, 7), (59, 7), (41, 4), (120, 5), (114, 5), (58, 4), (51, 4)]) (specs := sliceSpecs123)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound121
    · exact bound107
    · exact bound91
    · exact bound122
    · exact bound115
    · exact bound59
    · exact bound41
    · exact bound120
    · exact bound114
    · exact bound58
    · exact bound51
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs123 : properPairs (graphGoal 123) (asRow samplesP123) (asRow samplesQ123) :=
  compactPairs (g := grid123) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos123 : ∀ p ∈ compactPerms123, autoOK (graphGoal 123) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c123k5p0 : chartBlock (check123 5) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev123k5 : chartBlock (check123 5) 0 1 = true :=
  c123k5p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c123k6p0 : chartBlock (check123 6) 0 7 = true := by
  iterate 1 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev123k6 : chartBlock (check123 6) 0 7 = true :=
  c123k6p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c123k7p0 : chartBlock (check123 7) 0 9 = true := by
  iterate 2 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev123k7 : chartBlock (check123 7) 0 9 = true :=
  c123k7p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c123k8p0 : chartBlock (check123 8) 0 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev123k8 : chartBlock (check123 8) 0 3 = true :=
  c123k8p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c123k9p0 : chartBlock (check123 9) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev123k9 : chartBlock (check123 9) 0 1 = true :=
  c123k9p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded123 : Impossible true (graphGoal 123) 9 (vars 123).toFinset := by
  apply compactRoot (g := grid123) (t := tab123) (dom := compactDomains123) (perms := compactPerms123) pairs123 domains123 autos123
  · intro k hk
    change k ≤ 9 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev123k5
    · exact lev123k6
    · exact lev123k7
    · exact lev123k8
    · exact lev123k9
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound123 : Lower true (vars 123) (graphGoal 123) 10 :=
  plain_low (hints := 67) (by decide +kernel) excluded123

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound125 : Lower true (vars 125) (graphGoal 125) 10 :=
  carry_of (old := 125) (rep := 123) (swaps := [33, 84]) (by decide +kernel) bound123

def grid95 : CompactGrid := (95, 8, samplesP95, samplesQ95)
def tab95 : CompactTable := (compactCount95, compactPath95, compactLive95, compactPoolIDs95, compactBucket95)
def check95 (k : Nat) := compactNode grid95 tab95 compactDomains95 compactPerms95 k
def sliceSpecs95 : List SliceSpec := [(2, 0, 93, 0, 0, 8, 8)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains95 : ∀ d ∈ compactDomains95, Slice true (vars 95) (graphGoal 95) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(93, 8)]) (specs := sliceSpecs95)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · exact bound93
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs95 : properPairs (graphGoal 95) (asRow samplesP95) (asRow samplesQ95) :=
  compactPairs (g := grid95) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos95 : ∀ p ∈ compactPerms95, autoOK (graphGoal 95) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c95k8p0 : chartBlock (check95 8) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev95k8 : chartBlock (check95 8) 0 1 = true :=
  c95k8p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded95 : Impossible true (graphGoal 95) 8 (vars 95).toFinset := by
  apply compactRoot (g := grid95) (t := tab95) (dom := compactDomains95) (perms := compactPerms95) pairs95 domains95 autos95
  · intro k hk
    change k ≤ 8 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev95k8
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound95 : Lower true (vars 95) (graphGoal 95) 9 :=
  plain_low (hints := 1603) (by decide +kernel) excluded95

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound111 : Lower true (vars 111) (graphGoal 111) 9 :=
  carry_of (old := 111) (rep := 95) (swaps := [33, 84]) (by decide +kernel) bound95

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound61 : Lower true (vars 61) (graphGoal 61) 7 :=
  carry_of (old := 61) (rep := 59) (swaps := [33, 84]) (by decide +kernel) bound59

def grid63 : CompactGrid := (63, 7, samplesP63, samplesQ63)
def tab63 : CompactTable := (compactCount63, compactPath63, compactLive63, compactPoolIDs63, compactBucket63)
def check63 (k : Nat) := compactNode grid63 tab63 compactDomains63 compactPerms63 k
def sliceSpecs63 : List SliceSpec := [(2, 0, 61, 0, 0, 7, 7)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains63 : ∀ d ∈ compactDomains63, Slice true (vars 63) (graphGoal 63) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(61, 7)]) (specs := sliceSpecs63)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · exact bound61
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs63 : properPairs (graphGoal 63) (asRow samplesP63) (asRow samplesQ63) :=
  compactPairs (g := grid63) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos63 : ∀ p ∈ compactPerms63, autoOK (graphGoal 63) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c63k7p0 : chartBlock (check63 7) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev63k7 : chartBlock (check63 7) 0 1 = true :=
  c63k7p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded63 : Impossible true (graphGoal 63) 7 (vars 63).toFinset := by
  apply compactRoot (g := grid63) (t := tab63) (dom := compactDomains63) (perms := compactPerms63) pairs63 domains63 autos63
  · intro k hk
    change k ≤ 7 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev63k7
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound63 : Lower true (vars 63) (graphGoal 63) 8 :=
  plain_low (hints := 1347) (by decide +kernel) excluded63

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound45 : Lower true (vars 45) (graphGoal 45) 5 :=
  carry_of (old := 45) (rep := 27) (swaps := [33, 84]) (by decide +kernel) bound27

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound77 : Lower true (vars 77) (graphGoal 77) 5 :=
  carry_of (old := 77) (rep := 27) (swaps := [33, 100]) (by decide +kernel) bound27

def grid79 : CompactGrid := (79, 5, samplesP79, samplesQ79)
def tab79 : CompactTable := (compactCount79, compactPath79, compactLive79, compactPoolIDs79, compactBucket79)
def check79 (k : Nat) := compactNode grid79 tab79 compactDomains79 compactPerms79 k
def sliceSpecs79 : List SliceSpec := [(2, 0, 77, 0, 0, 5, 5)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains79 : ∀ d ∈ compactDomains79, Slice true (vars 79) (graphGoal 79) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(77, 5)]) (specs := sliceSpecs79)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    · exact bound77
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs79 : properPairs (graphGoal 79) (asRow samplesP79) (asRow samplesQ79) :=
  compactPairs (g := grid79) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos79 : ∀ p ∈ compactPerms79, autoOK (graphGoal 79) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c79k5p0 : chartBlock (check79 5) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev79k5 : chartBlock (check79 5) 0 1 = true :=
  c79k5p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded79 : Impossible true (graphGoal 79) 5 (vars 79).toFinset := by
  apply compactRoot (g := grid79) (t := tab79) (dom := compactDomains79) (perms := compactPerms79) pairs79 domains79 autos79
  · intro k hk
    change k ≤ 5 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev79k5
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound79 : Lower true (vars 79) (graphGoal 79) 6 :=
  plain_low (hints := 1635) (by decide +kernel) excluded79

def grid127 : CompactGrid := (127, 11, samplesP127, samplesQ127)
def tab127 : CompactTable := (compactCount127, compactPath127, compactLive127, compactPoolIDs127, compactBucket127)
def check127 (k : Nat) := compactNode grid127 tab127 compactDomains127 compactPerms127 k
def sliceSpecs127 : List SliceSpec := [(1, 0, 126, 0, 0, 10, 10), (2, 0, 125, 0, 0, 10, 10), (4, 0, 123, 0, 0, 10, 10), (8, 0, 119, 0, 0, 10, 10), (16, 0, 111, 0, 0, 9, 9), (32, 0, 95, 0, 0, 9, 9), (64, 0, 63, 0, 0, 8, 8), (34, 0, 93, 0, 0, 8, 8), (0, 2, 45, 80, 252641280, 7, 5), (0, 4, 27, 96, 267386880, 7, 5), (48, 0, 79, 0, 0, 6, 6), (16, 2, 45, 64, 251658240, 6, 5), (80, 2, 45, 0, 0, 5, 5), (96, 4, 27, 0, 0, 5, 5)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains127 : ∀ d ∈ compactDomains127, Slice true (vars 127) (graphGoal 127) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(126, 10), (125, 10), (123, 10), (119, 10), (111, 9), (95, 9), (63, 8), (93, 8), (45, 5), (27, 5), (79, 6)]) (specs := sliceSpecs127)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound126
    · exact bound125
    · exact bound123
    · exact bound119
    · exact bound111
    · exact bound95
    · exact bound63
    · exact bound93
    · exact bound45
    · exact bound27
    · exact bound79
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs127 : properPairs (graphGoal 127) (asRow samplesP127) (asRow samplesQ127) :=
  compactPairs (g := grid127) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos127 : ∀ p ∈ compactPerms127, autoOK (graphGoal 127) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c127k7p0 : chartBlock (check127 7) 0 8 = true := by
  iterate 1 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev127k7 : chartBlock (check127 7) 0 8 = true :=
  c127k7p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c127k8p0 : chartBlock (check127 8) 0 14 = true := by
  iterate 2 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev127k8 : chartBlock (check127 8) 0 14 = true :=
  c127k8p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c127k9p0 : chartBlock (check127 9) 0 11 = true := by
  iterate 2 (all_goals apply compactHalves)
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev127k9 : chartBlock (check127 9) 0 11 = true :=
  c127k9p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c127k10p0 : chartBlock (check127 10) 0 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev127k10 : chartBlock (check127 10) 0 3 = true :=
  c127k10p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c127k11p0 : chartBlock (check127 11) 0 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lev127k11 : chartBlock (check127 11) 0 1 = true :=
  c127k11p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded127 : Impossible true (graphGoal 127) 11 (vars 127).toFinset := by
  apply compactRoot (g := grid127) (t := tab127) (dom := compactDomains127) (perms := compactPerms127) pairs127 domains127 autos127
  · intro k hk
    change k ≤ 11 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev127k7
    · exact lev127k8
    · exact lev127k9
    · exact lev127k10
    · exact lev127k11
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound127 : Lower true (vars 127) (graphGoal 127) 12 :=
  plain_low (hints := 1347) (by decide +kernel) excluded127

end PEqualNP.Outside.L_meta_121572.SmallBody

namespace PEqualNP.Outside.L_meta_121572.SmallResult

open PEqualNP.Outside.L_meta_121572.SmallBody in

theorem noSavings : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _oneNot correct
  exact replaceShort (by simpa only [sevenInputs, show graph = graphGoal 127 by decide +kernel] using excluded127) gates o fit correct

end PEqualNP.Outside.L_meta_121572.SmallResult

namespace PEqualNP.Outside.L_meta_121572.TwinLift

open PEqualNP.CircuitLowerBounds

def stepG (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map (fun i => ws.getD i false))]

def rewire (r : Nat → Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map r⟩

theorem foldSim (r : Nat → Nat) (hf : ∀ i, i < 7 → r i < 9)
    (hi : ∀ i, 7 ≤ i → r i = i + 2) (gs : List Gate) (xs ys : List Bool)
    (hlen : ys.length = xs.length + 2) (hmin : 7 ≤ xs.length)
    (hxs : ∀ i, ys.getD (r i) false = xs.getD i false) :
    ∀ i, ((gs.map (rewire r)).foldl stepG ys).getD (r i) false =
      (gs.foldl stepG xs).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact hxs
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hg : (rewire r g).op.eval ((rewire r g).inputs.map (fun j => ys.getD j false)) =
        g.op.eval (g.inputs.map fun i => xs.getD i false) := by
      simp only [rewire, List.map_map, Function.comp_def, hxs]
    apply ih
    · simp [stepG, hlen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [stepG]; omega
    · intro i
      unfold stepG
      rw [hg]
      by_cases hx : i < xs.length
      · have hy : r i < ys.length := by
          by_cases he : i < 7
          · have := hf i he
            omega
          · rw [hi i (by omega)]
            omega
        rw [List.getD_append _ _ _ _ hy, List.getD_append _ _ _ _ hx, hxs]
      · have he := hi i (by omega)
        rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
        congr 1
        omega

def ren (i : Nat) : Nat := if i < 7 then ([0, 1, 2, 3, 4, 5, 8] : List ℕ).getD i 0 else i + 2

def merged (x : Fin 8 → Bool) : Fin 7 → Bool := ![x 0, x 1, x 2, x 3, x 4, x 5, x 6 || x 7]

def firstGate : Gate := ⟨.or, [6, 7]⟩

theorem renSmall (i : Nat) (hi : i < 7) : ren i < 9 := by
  interval_cases i <;> decide

theorem renBig (i : Nat) (hi : 7 ≤ i) : ren i = i + 2 := by simp [ren, Nat.not_lt.mpr hi]

theorem initMap (x : Fin 8 → Bool) (i : Nat) :
    (stepG (List.ofFn x) firstGate).getD (ren i) false = (List.ofFn (merged x)).getD i false := by
  by_cases h : i < 7
  · interval_cases i <;> simp [stepG, firstGate, GateOp.eval, ren, merged, List.ofFn_succ, List.getD]
  · have he : 7 ≤ i := by omega
    rw [renBig _ he, List.getD_eq_default _ _ (by simp [stepG]; omega),
      List.getD_eq_default _ _ (by simp; omega)]

theorem evalLift (gs : List Gate) (out : Nat) (x : Fin 8 → Bool) :
    Circuit.eval ⟨firstGate :: gs.map (rewire ren), ren out⟩ (List.ofFn x) =
      Circuit.eval ⟨gs, out⟩ (List.ofFn (merged x)) := by
  apply foldSim ren renSmall renBig gs (List.ofFn (merged x)) (stepG (List.ofFn x) firstGate)
  · simp [stepG]
  · simp
  · exact initMap x

theorem basisLift (gs : List Gate)
    (hs : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ firstGate :: gs.map (rewire ren), (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  rintro g (hg : g ∈ _)
  rcases List.mem_cons.1 hg with rfl | h
  · exact ⟨Or.inr rfl, by decide⟩
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.1 h
    simpa [rewire] using hs v hv

end PEqualNP.Outside.L_meta_121572.TwinLift

namespace PEqualNP.Outside.L_meta_121572.Elim
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def negOp : GateOp → Bool
  | .not => true
  | _ => false

def negGate (g : Gate) : Bool := negOp g.op

def oneNeg (gs : List Gate) : Prop :=
  ∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j

theorem negGate_iff (g : Gate) : negGate g = true ↔ g.op = .not := by
  rcases g with ⟨o,is⟩
  cases o <;> simp [negGate,negOp]

theorem pairwise_count (gs : List Gate) :
    gs.Pairwise (fun a b => negGate a = true → negGate b ≠ true) ↔ gs.countP negGate ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.pairwise_cons,ih,List.countP_cons]
    by_cases h : negGate g = true
    · simp only [h,true_implies,if_true]
      rw [← List.countP_eq_zero]
      omega
    · simp [h]

theorem oneNeg_count (gs : List Gate) : oneNeg gs ↔ gs.countP negGate ≤ 1 := by
  rw [← pairwise_count,List.pairwise_iff_get]
  constructor
  · intro h i j hij hi hj
    exact (ne_of_lt hij) (h i j ((negGate_iff _).1 hi) ((negGate_iff _).1 hj))
  · intro h i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h i j hlt ((negGate_iff _).2 hi) ((negGate_iff _).2 hj)
    · exact h j i hlt ((negGate_iff _).2 hj) ((negGate_iff _).2 hi)

theorem simplify_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

theorem simplify_neg (o : GateOp) (m : ℕ) (ins : List Stat) :
    (simplify o m ins).1.toList.countP negGate ≤ (if negOp o then 1 else 0) := by
  cases h : (simplify o m ins).1 with
  | none => simp
  | some g =>
    have hop := simplify_op o m ins g (by rw [h]; rfl)
    simp [List.countP_cons,negGate,hop]

theorem elim_neg (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    (elim n gs acc).2.countP negGate ≤ acc.2.countP negGate + gs.countP negGate := by
  induction gs generalizing acc with
  | nil => simp [elim]
  | cons g gs ih =>
    rw [elim_cons,List.countP_cons]
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep,List.countP_append,negGate]
    have hs := simplify_neg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    change (acc.2.countP negGate + (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList.countP negGate) + gs.countP negGate ≤
      acc.2.countP negGate + (gs.countP negGate + if negOp g.op then 1 else 0)
    omega

theorem norm_neg (gs : List Gate) : (gs.map normGate).countP negGate = gs.countP negGate := by
  have e : negGate ∘ normGate = negGate := by
    funext g
    rcases g with ⟨op,i⟩
    cases op <;> rfl
  rw [List.countP_map,e]

theorem gate_elim_one_not (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (C : Circuit) (ok : FanInTwo C) (one : oneNeg C.gates)
    (hev : ∀ x : Fin (n+1) → Bool, C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit, FanInTwo D ∧ oneNeg D.gates ∧ D.gates.length + 1 ≤ C.gates.length ∧
      ∀ y : Fin n → Bool, D.eval (List.ofFn y) = f (Fin.snoc y b) := by
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ C.gates.length := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    have hneg : acc.2.countP negGate ≤ C.gates.countP negGate := by
      have h := elim_neg n gs (initStats n b, [])
      simpa only [hacc,hgs,List.countP_nil,Nat.zero_add,norm_neg] using h
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), (oneNeg_count _).2 (hneg.trans ((oneNeg_count _).1 one)), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.L_meta_121572.Elim

namespace PEqualNP.Outside.L_meta_121572.Permute
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TwinLift

def reorder (y : Fin 8 → Bool) : Fin 8 → Bool := ![y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7]
def perm (i : ℕ) : ℕ := if i < 8 then ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).getD i 0 else i

theorem permSmall (i : ℕ) (h : i < 8) : perm i < 8 := by interval_cases i <;> decide

theorem permBig (i : ℕ) (h : 8 ≤ i) : perm i = i := by simp [perm, Nat.not_lt.mpr h]

theorem sim (gs : List Gate) (xs ys : List Bool) (hlen : ys.length = xs.length)
    (hmin : 8 ≤ xs.length) (hxs : ∀ i, ys.getD (perm i) false = xs.getD i false) :
    ∀ i, ((gs.map (rewire perm)).foldl stepG ys).getD (perm i) false =
      (gs.foldl stepG xs).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact hxs
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hg : (rewire perm g).op.eval ((rewire perm g).inputs.map (fun j => ys.getD j false)) =
        g.op.eval (g.inputs.map fun i => xs.getD i false) := by
      simp only [rewire, List.map_map, Function.comp_def, hxs]
    apply ih
    · simp [stepG, hlen]
    · simp [stepG]; omega
    · intro i
      unfold stepG
      rw [hg]
      by_cases hx : i < xs.length
      · have hy : perm i < ys.length := by
          by_cases he : i < 8
          · have := permSmall i he
            omega
          · rw [permBig i (by omega)]
            omega
        rw [List.getD_append _ _ _ _ hy, List.getD_append _ _ _ _ hx, hxs]
      · have he := permBig i (by omega)
        rw [he, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hlen]

def circuit (gs : List Gate) (o : ℕ) : Circuit := ⟨gs.map (rewire perm), perm o⟩

theorem eval (gs : List Gate) (o : ℕ) (y : Fin 8 → Bool) :
    (circuit gs o).eval (List.ofFn y) = Circuit.eval ⟨gs,o⟩ (List.ofFn (reorder y)) := by
  apply sim gs (List.ofFn (reorder y)) (List.ofFn y) (by simp) (by simp)
  intro i
  by_cases h : i < 8
  · interval_cases i <;> simp [perm, reorder, List.ofFn_succ, List.getD]
  · rw [permBig _ (by omega), List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]

theorem ok (gs : List Gate) (o : ℕ) (legal : FanInTwo ⟨gs,o⟩) :
    FanInTwo (circuit gs o) := by
  rintro g hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hg
  simpa [rewire] using legal v hv

theorem one (gs : List Gate) (o : ℕ) (h : Elim.oneNeg gs) :
    Elim.oneNeg (circuit gs o).gates := by
  apply (Elim.oneNeg_count _).2
  change (gs.map (rewire perm)).countP Elim.negGate ≤ 1
  rw [List.countP_map]
  exact (Elim.oneNeg_count _).1 h

end PEqualNP.Outside.L_meta_121572.Permute

namespace PEqualNP.Outside.L_meta_121572.Target

def edge {n : ℕ} (es : List ℕ) (x : Fin n → Bool) := decide (∃ i < es.length / 2,
    (List.ofFn x).getD (es.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2 * i + 1) 0) false = true)
def graph7 : (Fin 7 → Bool) → Bool := edge [0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6]
def graph8 : (Fin 8 → Bool) → Bool := edge [0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7]
def standard (x : Fin 8 → Bool) : Bool := graph8 (Permute.reorder x)

theorem dep : ∃ x : Fin 8 → Bool, standard (Function.update x (Fin.last 7) (!x (Fin.last 7))) ≠ standard x :=
  ⟨fun i => decide (i = 0), by decide +kernel⟩

theorem nonconst : ∃ y y' : Fin 7 → Bool,
    standard (Fin.snoc y false) ≠ standard (Fin.snoc y' false) :=
  ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 3), by decide +kernel⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem restrict_correct : ∀ x : Fin 7 → Bool, standard (Fin.snoc x false) = graph7 x := by
  intro x
  have eq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] := by funext i; fin_cases i <;> rfl
  suffices h : ∀ a b c d e u v : Bool, standard (Fin.snoc ![a,b,c,d,e,u,v] false) = graph7 ![a,b,c,d,e,u,v] by
    conv_lhs => rw [eq]
    conv_rhs => rw [eq]
    exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem lift_correct : ∀ x : Fin 8 → Bool, graph7 (TwinLift.merged x) = graph8 x := by
  intro x
  have eq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  suffices h : ∀ a b c d e u v w : Bool,
      graph7 (TwinLift.merged ![a,b,c,d,e,u,v,w]) = graph8 ![a,b,c,d,e,u,v,w] by
    conv_lhs => rw [eq]
    conv_rhs => rw [eq]
    exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  decide +kernel
end PEqualNP.Outside.L_meta_121572.Target

open PEqualNP.Outside.L_meta_121572 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_121572 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 3, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o legal one computes
  have valid : FanInTwo ⟨gs,o⟩ := by
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using op,len⟩
  obtain ⟨D, okD, oneD, saving, evalD⟩ := Elim.gate_elim_one_not 7 Target.standard false
    Target.dep Target.nonconst (Permute.circuit gs o) (Permute.ok gs o valid) (Permute.one gs o one)
    (fun y => (Permute.eval gs o y).trans (computes (Permute.reorder y)))
  have opsD : ∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨op,len⟩ := okD g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using op,len⟩
  obtain ⟨M, j, basis, short, good⟩ := SmallResult.noSavings D.gates D.output opsD oneD
    (fun x => (evalD x).trans (Target.restrict_correct x))
  refine ⟨TwinLift.firstGate :: M.map (TwinLift.rewire TwinLift.ren), TwinLift.ren j,
    TwinLift.basisLift _ basis, ?_, ?_⟩
  · simp only [Permute.circuit, List.length_map] at saving
    simp only [List.length_cons, List.length_map]
    omega
  · intro x
    exact (TwinLift.evalLift _ _ x).trans ((good (TwinLift.merged x)).trans (Target.lift_correct x))
